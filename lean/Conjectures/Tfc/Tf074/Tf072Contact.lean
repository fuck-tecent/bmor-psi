import Conjectures.Tfc.Tf074.Tf004Group1
import Conjectures.Tfc.Tf074.Tf039Group1
import Mathlib
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf072 by kamyururi (b85dd8cba), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf072.Contact
section
/- Contact radius, physical scaling, angular reduction and the frozen predicates. -/

section
namespace Scout072
open MeasureTheory Set
noncomputable section

abbrev X := EuclideanSpace ℝ (Fin 3)

def k (z : X) : ℝ := if z=0 then 0 else
  Real.Gamma (((3:ℝ)-1)/2) /
  (Real.pi^((3:ℝ)/2)*(2:ℝ)^(1:ℝ)*Real.Gamma ((1:ℝ)/2)) * ‖z‖^((1:ℝ)-3)

theorem kernel_constant :
    Real.Gamma (((3:ℝ)-1)/2) /
      (Real.pi^((3:ℝ)/2)*(2:ℝ)^(1:ℝ)*Real.Gamma ((1:ℝ)/2)) =
    1/(2*Real.pi^2) := by
  rw [show ((3:ℝ)-1)/2=1 by norm_num, Real.Gamma_one,
    Real.rpow_one, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  rw [mul_right_comm (Real.pi^((3:ℝ)/2)), ← Real.rpow_add Real.pi_pos,
    show (3:ℝ)/2 + 1/2 = 2 by norm_num, Real.rpow_two, mul_comm (Real.pi^2)]

theorem kernel_simplify (z : X) : k z = (1/(2*Real.pi^2)) * (‖z‖^2)⁻¹ := by
  unfold k
  rw [kernel_constant, show (1:ℝ)-3= -(2:ℝ) by norm_num,
    Real.rpow_neg (norm_nonneg z), Real.rpow_two]
  split_ifs with hz
  · simp [hz]
  · rfl

def K (t s : ℝ) := s/t*Real.log ((s+t)/|s-t|)
def w (t : ℝ) := (t-1)/t^3
def angular (t s u : ℝ) := s^2+t^2 - 2*s*t*u

lemma weight_pos {t : ℝ} (ht : 1 < t) : 0 < w t := by
  unfold w
  have : 0 < t := by linarith
  exact div_pos (sub_pos.mpr ht) (by positivity)

lemma angular_pos {s t u : ℝ} (ht : 0 < t) (hs : 0 < s) (hne : s ≠ t) (hu : u ≤ 1) :
    0 < angular t s u := by
  unfold angular
  have hsq : 0 < (s-t)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*s*t by positivity)]

theorem angular_integral {s t : ℝ} (ht : 0 < t) (hs : 0 < s) (hne : s ≠ t) :
    s^2 * (∫ u in (-1:ℝ)..1, (angular t s u)⁻¹) = K t s := by
  let prim := fun u : ℝ => Real.log (angular t s u) / (-(2*s*t))
  have hp (u : ℝ) (hu : u ∈ uIcc (-1:ℝ) 1) : 0 < angular t s u := by
    rw [uIcc_of_le (by norm_num)] at hu
    exact angular_pos ht hs hne hu.2
  have hd (u : ℝ) (hu : u ∈ uIcc (-1:ℝ) 1) :
      HasDerivAt prim (angular t s u)⁻¹ u := by
    have hlin : HasDerivAt (angular t s) (-(2*s*t)) u := by
      simpa only [angular, id_eq, mul_one] using!
        (((hasDerivAt_id u).const_mul (2*s*t)).const_sub (s^2+t^2))
    have hd' := (hlin.log (hp u hu).ne').div_const (-(2*s*t))
    have he : -(2*s*t)/angular t s u/(-(2*s*t)) = (angular t s u)⁻¹ := by
      have h0 := hp u hu
      field_simp
    rwa [he] at hd'
  have hi : IntervalIntegrable (fun u : ℝ => (angular t s u)⁻¹) volume (-1:ℝ) 1 := by
    exact (ContinuousOn.inv₀ (by unfold angular; fun_prop) (fun u hu => (hp u hu).ne')).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have h1 : angular t s 1 = (s-t)^2 := by unfold angular; ring
  have h2 : angular t s (-1) = (s+t)^2 := by unfold angular; ring
  dsimp only [prim,K]
  rw [h1,h2,Real.log_pow,Real.log_pow,Real.log_div (by positivity)
    (abs_ne_zero.mpr (sub_ne_zero.mpr hne)), Real.log_abs]
  push_cast
  field_simp
  ring

lemma K_scale {R t s : ℝ} (hR : 0 < R) : K (R*t) (R*s) = K t s := by
  unfold K
  rw [← mul_sub, ← mul_add, abs_mul, abs_of_pos hR,
      mul_div_mul_left _ _ hR.ne', mul_div_mul_left _ _ hR.ne']

theorem normalized_slice {R s t : ℝ} (hR : 0 < R) (ht : 0 < t) (hs : 0 < s)
    (hne : s ≠ t) :
    R * (2*Real.pi) * (1/(2*Real.pi^2)) *
      ((R*s)^2 * (∫ u in (-1:ℝ)..1, (angular (R*t) (R*s) u)⁻¹)) = R/Real.pi * K t s := by
  rw [angular_integral (mul_pos hR ht) (mul_pos hR hs)
    (fun he => hne (mul_left_cancel₀ hR.ne' he)), K_scale hR]
  have := Real.pi_pos
  field_simp

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

def Q (h g : ℝ → ℝ) (s : ℝ) := (h s)^2 + (h s)*(g s) + (g s)^2
def L (h : ℝ → ℝ) (t s : ℝ) := K t s - h t * K 1 s
def row (h g : ℝ → ℝ) (t s : ℝ) := |L h t s| * Q h g s * w s
def work (h g d : ℝ → ℝ) (t s : ℝ) := L h t s * Q h g s * d s
def rowBound (R : ℝ) (h g : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 1 < t → (R/Real.pi)/w t * (∫ s in Set.Ioi (1:ℝ), row h g t s) ≤ 1589/1600
def regularRow (h g : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 1 < t → IntegrableOn (row h g t) (Ioi (1:ℝ))
def weighted (d : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 < t → |d t| ≤ C*w t
def homogeneous (R : ℝ) (h g d : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 1 < t → d t = (R/Real.pi) * ∫ s in Ioi (1:ℝ), work h g d t s

lemma Q_pos (h g : ℝ → ℝ) (s : ℝ) : 0 ≤ Q h g s := by
  unfold Q
  nlinarith [sq_nonneg (h s + g s), sq_nonneg (h s), sq_nonneg (g s)]

lemma shrink_step {R C : ℝ} {h g d : ℝ → ℝ} (hR : 0 < R)
    (hr : regularRow h g) (hb : rowBound R h g) (he : homogeneous R h g d)
    (hC : 0 ≤ C) (hd : ∀ s : ℝ, 1 < s → |d s| ≤ C*w s)
    (t : ℝ) (ht : 1 < t) : |d t| ≤ (1589/1600*C) * w t := by
  have hw := weight_pos ht
  have hRp : 0 < R/Real.pi := div_pos hR Real.pi_pos
  have hc : ∀ᵐ s ∂(volume.restrict (Ioi (1:ℝ))), |work h g d t s| ≤ C * row h g t s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    unfold work row
    rw [abs_mul,abs_mul,abs_of_nonneg (Q_pos h g s)]
    exact (mul_le_mul_of_nonneg_left (hd s hs)
      (mul_nonneg (abs_nonneg _) (Q_pos h g s))).trans_eq (by ring)
  have hm : (∫ s in Ioi (1:ℝ), |work h g d t s|) ≤
      C * ∫ s in Ioi (1:ℝ), row h g t s := by
    by_cases hi : IntegrableOn (fun s => |work h g d t s|) (Ioi (1:ℝ))
    · rw [← integral_const_mul]
      exact integral_mono_ae hi ((hr t ht).const_mul C) hc
    · rw [integral_undef hi]
      exact mul_nonneg hC (setIntegral_nonneg measurableSet_Ioi (fun s hs =>
        mul_nonneg (mul_nonneg (abs_nonneg _) (Q_pos h g s)) (weight_pos hs).le))
  have h0 : R/Real.pi * (∫ s in Ioi (1:ℝ), row h g t s) ≤ 1589/1600 * w t := by
    have hbt := hb t ht
    rw [div_mul_eq_mul_div] at hbt
    exact (div_le_iff₀ hw).mp hbt
  rw [he t ht,abs_mul,abs_of_pos hRp]
  calc
    _ ≤ (R/Real.pi) * (C * ∫ s in Ioi (1:ℝ), row h g t s) :=
        mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hm) hRp.le
    _ = C * (R/Real.pi * ∫ s in Ioi (1:ℝ), row h g t s) := by ring
    _ ≤ C * (1589/1600*w t) := mul_le_mul_of_nonneg_left h0 hC
    _ = _ := by ring

theorem contraction {R : ℝ} {h g d : ℝ → ℝ} (hR : 0 < R)
    (hr : regularRow h g) (hb : rowBound R h g) (he : homogeneous R h g d)
    (hw : weighted d) : ∀ t : ℝ, 1 < t → d t = 0 := by
  obtain ⟨C,hC,hbound⟩ := hw
  have hb' (n : ℕ) : ∀ t : ℝ, 1 < t → |d t| ≤ ((1589/1600:ℝ)^n*C)*w t := by
    induction n with
    | zero => simpa using hbound
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact shrink_step hR hr hb he (by positivity) ih
  intro t ht
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1589/1600) (by norm_num : (1589:ℝ)/1600 < 1)
  have hs := ge_of_tendsto ((hz.mul_const C).mul_const (w t))
    (Eventually.of_forall (fun n => hb' n t ht))
  apply abs_nonpos_iff.mp
  simpa using hs

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

def core (t : ℝ) := ∫ s in Set.Ioc (0:ℝ) 1, K t s
def exterior (h : ℝ → ℝ) (t : ℝ) := ∫ s in Ioi (1:ℝ), K t s * (h s)^3
def model (R : ℝ) (h : ℝ → ℝ) : Prop :=
  h 1 = 1 ∧ ∀ t : ℝ, 1 ≤ t →
    IntegrableOn (fun s => K t s * (h s)^3) (Ioi (1:ℝ)) ∧
    h t = (R/Real.pi) * (core t + exterior h t)

lemma normalized_row {R : ℝ} {h : ℝ → ℝ} (hm : model R h)
    {t : ℝ} (ht : 1 ≤ t) :
    h t * (core 1 + exterior h 1) = core t + exterior h t := by
  have hu := (hm.2 1 le_rfl).2
  rw [hm.1] at hu
  calc
    _ = (core t + exterior h t) * ((R/Real.pi) * (core 1 + exterior h 1)) := by
      rw [(hm.2 t ht).2]
      ring
    _ = _ := by rw [← hu,mul_one]

lemma eliminate_radii {R S : ℝ} {h g : ℝ → ℝ}
    (hh : model R h) (hg : model S g) {t : ℝ} (ht : 1 ≤ t) :
    h t - g t = (S/Real.pi) * ((exterior h t - exterior g t) -
      h t * (exterior h 1 - exterior g 1)) := by
  have h1 := normalized_row hh ht
  have h2 := (hg.2 1 le_rfl).2
  rw [hg.1] at h2
  rw [(hg.2 t ht).2]
  linear_combination h t * h2 + (S/Real.pi) * h1

lemma work_integral {R S : ℝ} {h g : ℝ → ℝ}
    (hh : model R h) (hg : model S g) {t : ℝ} (ht : 1 ≤ t) :
    (∫ s in Ioi (1:ℝ), work h g (fun u => h u - g u) t s) =
      (exterior h t - exterior g t) - h t * (exterior h 1 - exterior g 1) := by
  have hi (u : ℝ) (hu : 1 ≤ u) : IntegrableOn
      (fun s => K u s * (h s)^3 - K u s * (g s)^3) (Ioi (1:ℝ)) :=
    ((hh.2 u hu).1).sub (hg.2 u hu).1
  unfold exterior
  rw [← integral_sub (hh.2 t ht).1 (hg.2 t ht).1,
      ← integral_sub (hh.2 1 le_rfl).1 (hg.2 1 le_rfl).1,
      ← integral_const_mul, ← integral_sub (hi t ht) ((hi 1 le_rfl).const_mul (h t))]
  apply integral_congr_ae
  refine Eventually.of_forall (fun s => ?_)
  unfold work L Q
  ring

theorem pair_equation {R S : ℝ} {h g : ℝ → ℝ}
    (hh : model R h) (hg : model S g) :
    homogeneous S h g (fun s => h s - g s) := by
  intro t ht
  rw [work_integral hh hg ht.le]
  exact eliminate_radii hh hg ht.le

theorem pair_equal {R S : ℝ} {h g : ℝ → ℝ} (hS : 0 < S)
    (hh : model R h) (hg : model S g) (hr : regularRow h g)
    (hb : rowBound S h g) (hw : weighted (fun t => h t-g t)) :
    R = S ∧ ∀ t : ℝ, 1 ≤ t → h t = g t := by
  have he (s : ℝ) (hs : 1 < s) : h s = g s :=
    sub_eq_zero.mp (contraction hS hr hb (pair_equation hh hg) hw s hs)
  have hI : exterior h 1 = exterior g 1 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    simp only [he s hs]
  have h1 := (hh.2 1 le_rfl).2
  have h2 := (hg.2 1 le_rfl).2
  rw [hh.1,hI] at h1
  rw [hg.1] at h2
  have hne : core 1 + exterior g 1 ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h2
    exact one_ne_zero h2
  have heq := mul_right_cancel₀ hne (h1.symm.trans h2)
  refine ⟨(div_left_inj₀ Real.pi_pos.ne').mp heq,?_⟩
  intro t ht
  rcases ht.eq_or_lt with h|h
  · subst t
    exact hh.1.trans hg.1.symm
  · exact he t h

theorem diagonal_zero {R : ℝ} {h d : ℝ → ℝ} (hR : 0 < R)
    (hr : regularRow h h) (hb : rowBound R h h) (hw : weighted d)
    (he : ∀ t : ℝ, 1 < t →
      d t = (R/Real.pi) * ∫ s in Ioi (1:ℝ), (K t s-h t*K 1 s)*(3*(h s)^2)*d s) :
    ∀ t : ℝ, 1 < t → d t = 0 := by
  refine contraction hR hr hb ?_ hw
  intro t ht
  rw [he t ht]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall (fun s => ?_)
  unfold work L Q
  ring

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

def pot (u : X → ℝ) (x : X) := ∫ y : X, k (x-y) * |u y|^((3:ℝ)/2)
def clipped (u : X → ℝ) := ∀ᵐ x ∂volume, u x = min ((pot u x)^2) 1
def contact (u : X → ℝ) (R : ℝ) := 0 < R ∧ ∀ x : X,
  (‖x‖=R ↔ pot u x=1) ∧ (‖x‖<R ↔ 1<pot u x) ∧ (R<‖x‖ ↔ pot u x<1)
def ray (u : X → ℝ) (R : ℝ) (e : X) (t : ℝ) := pot u ((R*t) • e)

lemma contact_one {u : X → ℝ} {R : ℝ} {e : X}
    (hc : contact u R) (he : ‖e‖ = 1) : ray u R e 1 = 1 := by
  unfold ray
  apply ((hc.2 _).1).mp
  rw [mul_one,norm_smul, Real.norm_of_nonneg hc.1.le, he, mul_one]

lemma clip_inner {u : X → ℝ} {R : ℝ} (hc : contact u R) {x : X} (hx : ‖x‖ ≤ R) :
    min ((pot u x)^2) 1 = 1 := by
  have hu : 1 ≤ pot u x := by
    rcases hx.eq_or_lt with h|h
    · exact ((hc.2 x).1.mp h).ge
    · exact ((hc.2 x).2.1.mp h).le
  exact min_eq_right (by nlinarith)

lemma exterior_point {u v : X → ℝ} {R : ℝ} (hR : 0 < R)
    (heq : ∀ e : X, ‖e‖=1 → ∀ t : ℝ, 1 ≤ t → ray u R e t = ray v R e t)
    {x : X} (hx : R < ‖x‖) : pot u x = pot v x := by
  have hx' := hR.trans hx
  have he : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx'.ne']
  have ht : 1 ≤ ‖x‖/R := (one_le_div hR).mpr hx.le
  have h := heq _ he _ ht
  unfold ray at h
  rwa [mul_div_cancel₀ _ hR.ne',smul_inv_smul₀ hx'.ne'] at h

theorem aeq_of_rays {u v : X → ℝ} {R : ℝ}
    (hu : clipped u) (hv : clipped v) (hc : contact u R) (hc' : contact v R)
    (heq : ∀ e : X, ‖e‖=1 → ∀ t : ℝ, 1 ≤ t → ray u R e t = ray v R e t) :
    u =ᵐ[volume] v := by
  filter_upwards [hu,hv] with x hx hy
  rw [hx,hy]
  rcases le_or_gt ‖x‖ R with hi|ho
  · rw [clip_inner hc hi,clip_inner hc' hi]
  · rw [exterior_point hc.1 heq ho]

def phaseInput (u v : X → ℝ) (R S : ℝ) (e : X) : Prop :=
  let h := ray u R e
  let g := ray v S e
  model R h ∧ model S g ∧ regularRow h g ∧ weighted (fun t => h t - g t) ∧ rowBound S h g

lemma unit_exists : ∃ e : X, ‖e‖ = 1 := by
  refine ⟨EuclideanSpace.single 0 1,?_⟩
  simp

theorem physical_pair {u v : X → ℝ} {R S : ℝ}
    (hu : clipped u) (hv : clipped v) (hc : contact u R) (hc' : contact v S)
    (h : ∀ e : X, ‖e‖=1 → phaseInput u v R S e) : R = S ∧ u =ᵐ[volume] v := by
  have heq (e : X) (he : ‖e‖=1) :
      R=S ∧ ∀ t : ℝ, 1 ≤ t → ray u R e t = ray v S e t := by
    obtain ⟨hm,hg,hr,hw,hb⟩ := h e he
    exact pair_equal hc'.1 hm hg hr hb hw
  obtain ⟨e,he⟩ := unit_exists
  have hRS := (heq e he).1
  subst S
  exact ⟨rfl,aeq_of_rays hu hv hc hc' (fun e he => (heq e he).2)⟩

theorem contact_unique {u : X → ℝ} {R S : ℝ}
    (hr : contact u R) (hs : contact u S) : R=S := by
  obtain ⟨e,he⟩ := unit_exists
  have h := (hs.2 _).1.mpr (contact_one hr he)
  rwa [mul_one,norm_smul,Real.norm_of_nonneg hr.1.le,he,mul_one] at h

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

lemma K_near {t : ℝ} (ht : 1 ≤ t) :
    IntegrableOn (fun s => K t s * w s) (Ioc (1:ℝ) (2*t)) := by
  have h1 : 1 ≤ 2*t := by linarith
  have hp : IntervalIntegrable (fun s : ℝ => Real.log (s+t)) volume 1 (2*t) := by
    simpa using (intervalIntegral.intervalIntegrable_log'
      (a:=1+t) (b:=2*t+t)).comp_add_right t
  have hm : IntervalIntegrable (fun s : ℝ => Real.log (s-t)) volume 1 (2*t) := by
    simpa using (intervalIntegral.intervalIntegrable_log'
      (a:=1-t) (b:=2*t-t)).comp_sub_right t
  have hw : ContinuousOn w (uIcc (1:ℝ) (2*t)) := by
    rw [uIcc_of_le h1]
    unfold w
    refine ContinuousOn.div (f:=fun s : ℝ => s-1) (g:=fun s : ℝ => s^3) ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro s hs
      exact pow_ne_zero _ (show s ≠ 0 by linarith [hs.1])
  have hi : IntervalIntegrable
      (fun s : ℝ => (s/t)*(Real.log (s+t)-Real.log (s-t))*w s) volume 1 (2*t) :=
    ((hp.sub hm).continuousOn_mul (g:=fun s => s/t) (by fun_prop)).mul_continuousOn hw
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).mp hi
  apply Integrable.congr hi'
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne t)] with s hs hn
  have hst : 0 < s+t := by linarith [hs.1]
  simp only [K, Real.log_div hst.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr hn)), Real.log_abs]

lemma K_tail_bound {t s : ℝ} (ht : 1 ≤ t) (hs : 2*t < s) : |K t s| ≤ 4 := by
  have htp : 0 < t := by linarith
  have hsp : 0 < s := by linarith
  have hd : 0 < s-t := by linarith
  have hq : 1 ≤ (s+t)/(s-t) := (one_le_div hd).mpr (by linarith)
  unfold K
  rw [abs_of_pos hd,abs_of_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hq))]
  refine (mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by positivity : 0 < (s+t)/(s-t))) (by positivity : 0 ≤ s/t)).trans ?_
  field_simp
  nlinarith

lemma w_le {s : ℝ} (hs : 1 < s) : w s ≤ (s^2)⁻¹ := by
  have hp : 0 < s := by linarith
  unfold w
  field_simp
  linarith

lemma K_tail {t : ℝ} (ht : 1 ≤ t) :
    IntegrableOn (fun s => K t s * w s) (Ioi (2*t)) := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    (by linarith : (0:ℝ) < 2*t)
  apply (hi.const_mul (4:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold K w
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 1 < s := by linarith [mem_Ioi.mp hs]
    have hp : 0 < s := by linarith
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos hs'), Real.rpow_neg hp.le,Real.rpow_two]
    exact mul_le_mul (K_tail_bound ht hs) (w_le hs') (weight_pos hs').le (by norm_num)

theorem K_weighted_integrable {t : ℝ} (ht : 1 ≤ t) :
    IntegrableOn (fun s => K t s * w s) (Ioi (1:ℝ)) := by
  have h := (K_near ht).union (K_tail ht)
  rwa [Ioc_union_Ioi_eq_Ioi (by linarith : (1:ℝ) ≤ 2*t)] at h

lemma bounded_Q {h g : ℝ → ℝ} {s : ℝ} (hh : |h s| ≤ 1) (hg : |g s| ≤ 1) :
    Q h g s ≤ 3 := by
  have ha : h s ^ 2 ≤ 1 := by simpa using (sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2)
  have hb : g s ^ 2 ≤ 1 := by simpa using (sq_le_sq' (abs_le.mp hg).1 (abs_le.mp hg).2)
  unfold Q
  nlinarith [sq_nonneg (h s - g s)]

theorem automatic_regular {h g : ℝ → ℝ} (hm : Measurable h) (gm : Measurable g)
    (hb : ∀ s, 1 < s → |h s| ≤ 1) (gb : ∀ s, 1 < s → |g s| ≤ 1) :
    regularRow h g := by
  intro t ht
  have hi : IntegrableOn (fun s => K t s*w s - h t*(K 1 s*w s)) (Ioi (1:ℝ)) :=
    (K_weighted_integrable ht.le).sub ((K_weighted_integrable le_rfl).const_mul _)
  apply (hi.abs.const_mul (3:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold row Q L K w
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hq := bounded_Q (h:=h) (g:=g) (s:=s) (hb s hs) (gb s hs)
    have hw := weight_pos hs
    have he : K t s*w s - h t*(K 1 s*w s) = L h t s*w s := by unfold L; ring
    simp only [row,Real.norm_eq_abs,he,abs_mul,abs_abs,abs_of_nonneg (Q_pos h g s),abs_of_pos hw]
    nlinarith only [mul_le_mul_of_nonneg_left hq
      (mul_nonneg (abs_nonneg (L h t s)) hw.le)]

theorem weighted_pot_nonneg (u : X → ℝ) (x : X) : 0 ≤ pot u x := by
  apply integral_nonneg
  intro y
  change 0 ≤ k (x-y) * |u y|^((3:ℝ)/2)
  rw [kernel_simplify]
  positivity

theorem ray_bounded {u : X → ℝ} {R : ℝ} {e : X} (hc : contact u R)
    (he : ‖e‖=1) (s : ℝ) (hs : 1 < s) : |ray u R e s| ≤ 1 := by
  have hR := hc.1
  have hs' : 0 < s := by linarith
  unfold ray
  rw [abs_of_nonneg (weighted_pot_nonneg _ _)]
  apply le_of_lt
  apply (hc.2 _).2.2.mp
  rw [norm_smul, Real.norm_of_nonneg (by positivity), he,mul_one]
  exact lt_mul_of_one_lt_right hR hs

theorem ray_regular {u v : X → ℝ} {R S : ℝ} {e : X}
    (hc : contact u R) (hc' : contact v S) (he : ‖e‖=1)
    (hu : Continuous (pot u)) (hv : Continuous (pot v)) :
    regularRow (ray u R e) (ray v S e) :=
  automatic_regular (hu.measurable.comp (by fun_prop))
    (hv.measurable.comp (by fun_prop)) (ray_bounded hc he) (ray_bounded hc' he)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

def LipAtOne (h : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 1 < t → t ≤ 2 → |h t - 1| ≤ A*(t-1)
def SlowTail (h : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 2 ≤ t → |h t| ≤ B/t^2

theorem lip_of_derivative {h : ℝ → ℝ} (hder : DifferentiableAt ℝ h 1)
    (hone : h 1 = 1) (hb : ∀ t : ℝ, 1 < t → |h t| ≤ 1) : LipAtOne h := by
  obtain ⟨c,hc,hc'⟩ := hder.hasDerivAt.isBigO_sub.exists_pos
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp hc'.bound
  refine ⟨max c (2/ε),le_trans hc.le (le_max_left _ _),fun t ht _ => ?_⟩
  have ht' : 0 < t-1 := sub_pos.mpr ht
  by_cases hlt : t-1 < ε
  · have hs := hε' (y:=t) (by rwa [Real.dist_eq, abs_of_pos ht'])
    simp only [Real.norm_eq_abs,hone,abs_of_pos ht'] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht'.le)
  · have htε : ε ≤ t-1 := le_of_not_gt hlt
    calc
      _ ≤ |h t| + |(1:ℝ)| := abs_sub _ _
      _ ≤ 2 := by norm_num; linarith [hb t ht]
      _ = (2/ε)*ε := (div_mul_cancel₀ _ hε.ne').symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) htε hε.le (le_trans hc.le (le_max_left _ _))

lemma w_near {t : ℝ} (ht : 1 < t) (hu : t ≤ 2) : t-1 ≤ 8 * w t := by
  have ht' : 0 < t := by linarith
  have h3 : t^3 ≤ 8 := by exact (pow_le_pow_left₀ ht'.le hu 3).trans_eq (by norm_num)
  unfold w
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h3 (sub_pos.mpr ht).le]

lemma w_far {t : ℝ} (ht : 2 ≤ t) : (t^2)⁻¹ ≤ 2 * w t := by
  have ht' : 0 < t := by linarith
  unfold w
  field_simp
  linarith

theorem weighted_pair {h g : ℝ → ℝ} (hc : LipAtOne h) (gc : LipAtOne g)
    (hf : SlowTail h) (gf : SlowTail g) : weighted (fun t => h t - g t) := by
  obtain ⟨A,hA,hA'⟩ := hc
  obtain ⟨B,hB,hB'⟩ := gc
  obtain ⟨C,hC,hC'⟩ := hf
  obtain ⟨D,hD,hD'⟩ := gf
  let M := max ((A+B)*8) ((C+D)*2)
  refine ⟨M,by unfold M; positivity,fun t ht => ?_⟩
  have hw := weight_pos ht
  rcases le_total t 2 with hu|hu
  · calc
      _ ≤ |h t-1|+|1-g t| := abs_sub_le _ _ _
      _ ≤ A*(t-1)+B*(t-1) := add_le_add (hA' t ht hu) (by rw [abs_sub_comm]; exact hB' t ht hu)
      _ = (A+B)*(t-1) := by ring
      _ ≤ (A+B)*(8*w t) := mul_le_mul_of_nonneg_left (w_near ht hu) (add_nonneg hA hB)
      _ = (A+B)*8*w t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le
  · calc
      _ ≤ |h t|+|g t| := abs_sub _ _
      _ ≤ C/t^2+D/t^2 := add_le_add (hC' t hu) (hD' t hu)
      _ = (C+D)*(t^2)⁻¹ := by ring
      _ ≤ (C+D)*(2*w t) := mul_le_mul_of_nonneg_left (w_far hu) (add_nonneg hC hD)
      _ = (C+D)*2*w t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le

def PhysicalData (u : X → ℝ) (R : ℝ) : Prop :=
  Continuous (pot u) ∧ ∀ e : X, ‖e‖=1 →
    model R (ray u R e) ∧ LipAtOne (ray u R e) ∧ SlowTail (ray u R e)

theorem pair_from_physical {u v : X → ℝ} {R S : ℝ}
    (hu : clipped u) (hv : clipped v) (hc : contact u R) (hc' : contact v S)
    (du : PhysicalData u R) (dv : PhysicalData v S)
    (hb : ∀ e : X, ‖e‖=1 → rowBound S (ray u R e) (ray v S e)) :
    R = S ∧ u =ᵐ[volume] v := by
  apply physical_pair hu hv hc hc'
  intro e he
  obtain ⟨hm,hl,hf⟩ := du.2 e he
  obtain ⟨gm,gl,gf⟩ := dv.2 e he
  exact ⟨hm,gm,ray_regular hc hc' he du.1 dv.1,weighted_pair hl gl hf gf,hb e he⟩

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000 SolutionRegularity
open scoped ENNReal Topology
noncomputable section

def A (u : X → ℝ) := ∫ x, |u x|^2
def D (u : X → ℝ) := ∫ x, pot u x * |u x|^((3:ℝ)/2)
def feasible (u : X → ℝ) :=
  MemLp u 2 volume ∧ (∀ᵐ x ∂volume, |u x| ≤ 1) ∧
    ¬(u =ᵐ[volume] (fun _ => 0)) ∧ 3*A u/2-(3+1)*D u/(2*(3/2))=0
def capMin (u : X → ℝ) :=
  feasible u ∧ ∀ w, feasible w →
    A u/2-D u/(2*(3/2)) ≤ A w/2-D w/(2*(3/2))
def centered (u : X → ℝ) :=
  ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ (∀ᵐ x ∂volume, u x=f ‖x‖)
def cap (u : X → ℝ) :=
  capMin u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧ centered u ∧ clipped u

lemma pot_nonneg (u : X → ℝ) (x : X) : 0 ≤ pot u x := by
  apply integral_nonneg
  intro y
  exact mul_nonneg (rieszKernel_nonneg (N := 3) (alpha := 1) (by norm_num)
    (by norm_num) (x-y)) (Real.rpow_nonneg (abs_nonneg _) _)

lemma cap_memLp_top {u : X → ℝ} (h : cap u) : MemLp u ∞ (lebesgue 3) := by
  apply memLp_top_of_bound h.1.1.1.aestronglyMeasurable 1
  simpa only [Real.norm_eq_abs] using h.1.1.2.1

lemma cap_sq {u : X → ℝ} (h : cap u) : Integrable (absPow 2 u) (lebesgue 3) := by
  change Integrable (fun x => |u x| ^ (2:ℝ)) volume
  simpa only [Real.rpow_two, sq_abs] using h.1.1.1.integrable_sq

lemma cap_lower_gain {u : X → ℝ} (h : cap u) {s a tn tf : ℝ}
    (hs : 3/2 < s) (ha : 0 < a) (has : a < s)
    (hn : 1 < tn) (hf : 1 < tf)
    (hbn : 1/(s/a) + 1/s + 1/tn = 2)
    (hbf : 1/(s/a) + 1/(s/(3/2)) + 1/tf = 2)
    (hnn : 2 * tn < 3) (hff : 3 < 2 * tf)
    (hi : Integrable (absPow s u) (lebesgue 3)) :
    Integrable (absPow (a+1/2) u) (lebesgue 3) := by
  have hmeas : AEStronglyMeasurable u (lebesgue 3) := h.1.1.1.aestronglyMeasurable
  have hs0 : 0 < s := by linarith
  have hsa : 1 < s/a := (lt_div_iff₀ ha).mpr (by linarith)
  have hsp : 1 < s/(3/2) := (lt_div_iff₀ (by norm_num : (0:ℝ) < 3/2)).mpr (by linarith)
  have hu := absPow_memLp (a := a) hmeas (zero_lt_one.trans hsa)
    (by rw [mul_div_cancel₀ s ha.ne']; exact hi)
  have hnρ := absPow_memLp (a := 3/2) hmeas hs0
    (higher_power_integrable (cap_memLp_top h) hs0 (by linarith) hi)
  have hfρ := absPow_memLp (a := 3/2) hmeas (zero_lt_one.trans hsp)
    (by rw [mul_div_cancel₀ s (by norm_num : (3:ℝ)/2 ≠ 0)]; exact hi)
  have hin := trilinear_integrable hsa (by linarith : 1 < s) hn hbn hu hnρ
    (rieszNearKernel_memLp (N := 3) (alpha := 1) (by decide) (by norm_num) (by norm_num)
      (zero_lt_one.trans hn) (by norm_num; exact hnn))
  have hif := trilinear_integrable hsa hsp hf hbf hu hfρ
    (rieszFarKernel_memLp (N := 3) (alpha := 1) (by decide) (by norm_num) (by norm_num)
      (zero_lt_one.trans hf) (by norm_num; exact hff))
  have htest : Integrable (fun x => absPow a u x * pot u x) (lebesgue 3) := by
    refine tested_potential_integrable (K := rieszKernel 3 1) (rho := absPow (3/2) u)
      (f := absPow a u) ?_
    apply (hin.add hif).congr
    refine Eventually.of_forall fun z => ?_
    simp only [Pi.add_apply, rieszKernel_eq_near_add_far 3 1]
    ring
  have hm : AEStronglyMeasurable (absPow (a+1/2) u) (lebesgue 3) := by
    change AEStronglyMeasurable (fun x => |u x| ^ (a+1/2)) (lebesgue 3)
    simpa only [Real.norm_eq_abs] using
      (hmeas.norm.aemeasurable.pow_const (a+1/2)).aestronglyMeasurable
  apply htest.mono' hm
  filter_upwards [h.2.1,h.2.2.2] with x hx heq
  have hle : |u x|^(1/2:ℝ) ≤ pot u x := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (pot_nonneg u x), abs_of_nonneg hx]
    exact heq.le.trans (min_le_left _ _)
  simp only [absPow,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [Real.rpow_add_of_nonneg (abs_nonneg _) ha.le (by norm_num : (0:ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (abs_nonneg _) _)

theorem cap_density {u : X → ℝ} (h : cap u) :
    Integrable (absPow (3/2) u) (lebesgue 3) := by
  have h₁ : Integrable (absPow (7/4) u) (lebesgue 3) := by
    rw [show (7:ℝ)/4 = 5/4+1/2 by norm_num]
    exact cap_lower_gain (s := 2) (tn := 8/7) (tf := 8/5) h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (cap_sq h)
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num]
  exact cap_lower_gain (s := 7/4) (tn := 7/6) (tf := 7/4) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁

lemma density_bound {u : X → ℝ} (h : cap u) (x : X) :
    ∃ R > 0, ∃ b ≥ 0, ∀ᵐ y ∂lebesgue 3, y ∈ Metric.ball x R →
      ‖absPow (3/2) u y‖ ≤ b := by
  refine ⟨1,zero_lt_one,1,zero_le_one,?_⟩
  filter_upwards [h.1.1.2.1] with y hy _
  rw [absPow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_one (abs_nonneg _) hy (by norm_num)

theorem pot_int {u : X → ℝ} (h : cap u) (x : X) :
    Integrable (fun y => k (x-y) * |u y|^((3:ℝ)/2)) volume :=
  PotentialRegularity.densityPotential_row_integrable (N := 3) (alpha := 1)
    (by decide) (by norm_num) (by norm_num) (cap_density h) (density_bound h x)

theorem pot_cont {u : X → ℝ} (h : cap u) : Continuous (pot u) :=
  continuous_iff_continuousAt.mpr fun x =>
    PotentialRegularity.densityPotential_continuousAt (N := 3) (alpha := 1)
      (by decide) (by norm_num) (by norm_num) (cap_density h) (density_bound h x)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000 HalfspacePolarization PolarizationOrbit
open scoped ENNReal Topology InnerProductSpace
noncomputable section

theorem cap_weak_radial {u : X → ℝ} (h : cap u) :
    Nonempty (RadialBoundary.WeakRadialWitness u) := by
  obtain ⟨f,hf,he⟩ := h.2.2.1
  refine ⟨fun r => max 0 (f r), ?_, (fun r _ => le_max_left _ _), ?_⟩
  · intro x hx y hy hxy
    exact max_le_max le_rfl (hf (mem_Ici.mpr (mem_Ioi.mp hx).le) (mem_Ici.mpr (mem_Ioi.mp hy).le) hxy)
  · filter_upwards [he,h.2.1] with x hx hn
    exact hx.trans (max_eq_right (hx ▸ hn)).symm

theorem pot_decay {u : X → ℝ} (h : cap u) :
    Tendsto (pot u) (cocompact X) (𝓝 0) := by
  obtain ⟨f⟩ := cap_weak_radial h
  exact PotentialRegularity.densityPotential_tendsto_zero (N := 3) (alpha := 1)
    (by decide) (by norm_num) (by norm_num) (cap_density h)
    (RadialBoundary.WeakRadialWitness.density_tail_small (by decide) f (by norm_num) (cap_density h))

lemma density_pos {u : X → ℝ} (h : cap u) :
    0 < ∫ x, absPow (3/2) u x ∂lebesgue 3 := by
  have hn : 0 ≤ᵐ[lebesgue 3] absPow (3/2) u :=
    Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun hz => h.1.1.2.2.1 ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn (cap_density h)).mp hz.symm] with x hx
  by_contra hne
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) (3/2)).ne' hx

lemma density_symm {u : X → ℝ} (h : cap u) (n : X) :
    absPow (3/2) u =ᵐ[lebesgue 3] absPow (3/2) u ∘ reflection n 0 := by
  obtain ⟨f,_,hf⟩ := h.2.2.1
  have hnorm (z : X) : ‖reflection n 0 z‖ = ‖z‖ := by
    simpa only [reflection,zero_smul,sub_zero,map_zero,add_zero] using reflection_sub_norm n 0 z 0
  filter_upwards [hf,(reflection_measurePreserving n 0).quasiMeasurePreserving.ae hf] with z hz hr
  simp only [Function.comp_apply,absPow,hz,hr,hnorm]

lemma density_order {u : X → ℝ} (h : cap u) {n : X} (hn : ‖n‖=1)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ z ∂lebesgue 3, z ∈ side n t →
      absPow (3/2) u z ≤ absPow (3/2) u (reflection n t z) := by
  obtain ⟨f,ha,hf⟩ := h.2.2.1
  have hr := (reflection_measurePreserving n t).quasiMeasurePreserving
  filter_upwards [hf,hr.ae hf,h.2.1,hr.ae h.2.1] with z hz hzr hp hpr hs
  have hgap := cross_distance_sq_gap hn t (0:X) z
  simp only [zero_sub,norm_neg,inner_zero_right] at hgap
  have hnorm : ‖reflection n t z‖ ≤ ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hpos : 0 < 4*t*(⟪n,z⟫_ℝ-t) :=
      mul_pos (mul_pos (by norm_num) ht) (sub_pos.mpr hs)
    nlinarith
  simp only [absPow,abs_of_nonneg hp,abs_of_nonneg hpr]
  apply Real.rpow_le_rpow hp _ (by norm_num)
  rw [hz,hzr]
  exact ha (norm_nonneg _) (norm_nonneg _) hnorm

theorem pot_radial {u : X → ℝ} (h : cap u) (x y : X) (he : ‖x‖=‖y‖) :
    pot u x = pot u y := by
  by_cases hxy : x = y
  · rw [hxy]
  obtain ⟨n,_,hs⟩ := BallRadial.exists_reflection_of_same_center_norm (a := 0)
    hxy (by simpa using he)
  rw [inner_zero_right] at hs
  let f : X → ℝ := fun z => rieszKernel 3 1 (y-z) * absPow (3/2) u z
  change (∫ z, rieszKernel 3 1 (x-z) * absPow (3/2) u z ∂lebesgue 3) =
    ∫ z, f z ∂lebesgue 3
  rw [← (reflection_measurePreserving n 0).integral_comp (reflection_measurableEmbedding n 0) f]
  apply integral_congr_ae
  filter_upwards [density_symm h n] with z hz
  dsimp only [f,Function.comp_apply] at *
  rw [← hs,kernel_reflection_both,hz]

theorem pot_strict {u : X → ℝ} (h : cap u) {e : X} (he : ‖e‖=1) :
    StrictAntiOn (fun r : ℝ => pot u (r • e)) (Ici 0) := by
  intro a ha b _ hab
  let t : ℝ := (a+b)/2
  have ht : 0 < t := by
    have ha0 : 0 ≤ a := ha
    dsimp [t]
    linarith
  have hside : b • e ∈ side e t := by
    change t < ⟪e,b • e⟫_ℝ
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    dsimp [t]
    linarith
  have hr : reflection e t (b • e) = a • e := by
    rw [reflection_apply he,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    dsimp [t]
    module
  have hp : Parameters.IsAdmissible ⟨3,1,3/2,3⟩ := by norm_num [Parameters.IsAdmissible]
  have hl := P2Mass.riesz_potential_reflection_strict (params := ⟨3,1,3/2,3⟩)
    hp (cap_density h) (density_pos h) he ht hside (density_symm h e) (density_order h he ht)
    (pot_int h _) (pot_int h _)
  rw [hr] at hl
  exact hl

theorem pot_lt {u : X → ℝ} (h : cap u) {x y : X} (hxy : ‖x‖ < ‖y‖) :
    pot u y < pot u x := by
  obtain ⟨e,he⟩ := unit_exists
  have hnorm (z : X) : ‖‖z‖ • e‖ = ‖z‖ := by
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),he,mul_one]
  rw [← pot_radial h _ _ (hnorm y), ← pot_radial h _ _ (hnorm x)]
  exact pot_strict h he (norm_nonneg _) (norm_nonneg _) hxy

theorem pot_pos {u : X → ℝ} (h : cap u) (x : X) : 0 < pot u x := by
  obtain ⟨e,he⟩ := unit_exists
  have hr : ‖x‖ < ‖(‖x‖+1) • e‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),he,mul_one]
    linarith
  exact (pot_nonneg u _).trans_lt (pot_lt h hr)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000
open scoped ENNReal Topology
noncomputable section

theorem pot_le_origin {u : X → ℝ} (h : cap u) (x : X) :
    pot u x ≤ pot u 0 := by
  by_cases hx : x = 0
  · rw [hx]
  exact (pot_lt h (by rw [norm_zero]; exact norm_pos_iff.mpr hx)).le

lemma cap_A_int {u : X → ℝ} (h : cap u) : Integrable (fun x => |u x|^2) volume := by
  simpa only [sq_abs] using h.1.1.1.integrable_sq

theorem cap_A_pos {u : X → ℝ} (h : cap u) : 0 < A u := by
  have hn : 0 ≤ᵐ[volume] (fun x => |u x|^2) :=
    Eventually.of_forall fun x => sq_nonneg _
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun hz => h.1.1.2.2.1 ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn (cap_A_int h)).mp hz.symm] with x hx
  by_contra hne
  exact (pow_pos (abs_pos.mpr hne) 2).ne' hx

theorem cap_D_eq {u : X → ℝ} (h : cap u) : D u = 9/8 * A u := by
  linarith [h.1.1.2.2.2]

lemma cap_D_int {u : X → ℝ} (h : cap u) :
    Integrable (fun x => pot u x * |u x|^((3:ℝ)/2)) volume := by
  have hi : Integrable (fun x => |u x|^((3:ℝ)/2)) volume := cap_density h
  apply (hi.const_mul (pot u 0)).mono'
    ((pot_cont h).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  refine Eventually.of_forall fun x => ?_
  have hn := Real.rpow_nonneg (abs_nonneg (u x)) ((3:ℝ)/2)
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pot_nonneg _ _) hn)]
  exact mul_le_mul_of_nonneg_right (pot_le_origin h x) hn

lemma clipped_identity {v z : ℝ} (hv : 0 ≤ v) (hz : z = min (v^2) 1) :
    v * |z|^((3:ℝ)/2) = |z|^2 + max (v-1) 0 := by
  rw [hz]
  rcases le_or_gt v 1 with h|h
  · rw [min_eq_left (by nlinarith : v^2 ≤ 1),max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sq_nonneg _)]
    have hpow : (v^2)^((3:ℝ)/2) = v^3 := by
      rw [← Real.rpow_two,← Real.rpow_mul hv,
        show (2:ℝ)*(3/2) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    rw [hpow]
    ring
  · rw [min_eq_right (by nlinarith : 1 ≤ v^2),max_eq_left (sub_nonneg.mpr h.le),
      abs_one,Real.one_rpow]
    ring

lemma cap_pressure {u : X → ℝ} (h : cap u) :
    Integrable (fun x => max (pot u x - 1) 0) volume ∧
    (∫ x, max (pot u x - 1) 0) = A u/8 := by
  have he : (fun x => pot u x * |u x|^((3:ℝ)/2) - |u x|^2) =ᵐ[volume]
      (fun x => max (pot u x - 1) 0) := by
    filter_upwards [h.2.2.2] with x hx
    rw [clipped_identity (pot_nonneg u x) hx,add_sub_cancel_left]
  refine ⟨((cap_D_int h).sub (cap_A_int h)).congr he,?_⟩
  rw [← integral_congr_ae he,integral_sub (cap_D_int h) (cap_A_int h)]
  change D u - A u = A u / 8
  rw [cap_D_eq h]
  ring

theorem origin_gt {u : X → ℝ} (h : cap u) : 1 < pot u 0 := by
  by_contra! hc
  have hz (x : X) : max (pot u x - 1) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr ((pot_le_origin h x).trans hc))
  have hp := (cap_pressure h).2
  simp only [hz,integral_zero] at hp
  linarith [cap_A_pos h]

theorem cap_contact {u : X → ℝ} (h : cap u) : ∃ R, contact u R := by
  obtain ⟨e,he⟩ := unit_exists
  have htail : ∀ᶠ x in cocompact X, pot u x < 1 :=
    (pot_decay h).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨x,hx⟩ := htail.exists
  let f := fun r : ℝ => pot u (r • e)
  have hf : Continuous f := (pot_cont h).comp (continuous_id.smul continuous_const)
  have hb : f ‖x‖ < 1 := by
    have hr : ‖‖x‖ • e‖ = ‖x‖ := by
      rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),he,mul_one]
    exact (pot_radial h _ _ hr).trans_lt hx
  have ha : 1 < f 0 := by simpa only [f,zero_smul] using origin_gt h
  obtain ⟨R,hR,h1⟩ := intermediate_value_Icc' (norm_nonneg x) hf.continuousOn
    (show 1 ∈ Icc (f ‖x‖) (f 0) from ⟨hb.le,ha.le⟩)
  have hr : 0 < R := lt_of_le_of_ne hR.1 (fun h0 => by rw [h0,h1] at ha; exact lt_irrefl _ ha)
  have hnorm : ‖R • e‖ = R := by rw [norm_smul,Real.norm_of_nonneg hr.le,he,mul_one]
  refine ⟨R,hr,fun y => ?_⟩
  have h₀ (hy : ‖y‖ = R) : pot u y = 1 :=
    (pot_radial h y _ (hy.trans hnorm.symm)).trans h1
  have h₁ (hy : ‖y‖ < R) : 1 < pot u y := by
    rw [← h1]
    exact pot_lt h (hy.trans_eq hnorm.symm)
  have h₂ (hy : R < ‖y‖) : pot u y < 1 := by
    rw [← h1]
    exact pot_lt h (hnorm.trans_lt hy)
  rcases lt_trichotomy ‖y‖ R with hy|hy|hy
  · exact ⟨iff_of_false hy.ne (h₁ hy).ne',iff_of_true hy (h₁ hy),
      iff_of_false hy.not_gt (h₁ hy).not_gt⟩
  · exact ⟨iff_of_true hy (h₀ hy),iff_of_false hy.not_lt (h₀ hy).not_gt,
      iff_of_false hy.not_gt (h₀ hy).not_lt⟩
  · exact ⟨iff_of_false hy.ne' (h₂ hy).ne,iff_of_false hy.not_gt (h₂ hy).not_gt,
      iff_of_true hy (h₂ hy)⟩

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000
open scoped ENNReal
noncomputable section

def cden (u : X → ℝ) (x : X) := (min (pot u x) 1)^3
def mass (u : X → ℝ) := ∫ x, cden u x
def nearK : X → ℝ := (Metric.ball 0 1).indicator k
def unitHalf := (volume : Measure X).real (Metric.ball 0 (1/2))
def ck : ℝ := 1/(2*Real.pi^2)

lemma ck_pos : 0 < ck := by unfold ck; positivity

lemma cden_nonneg (u : X → ℝ) (x : X) : 0 ≤ cden u x :=
  pow_nonneg (le_min (pot_nonneg _ _) zero_le_one) _

lemma cden_le_one (u : X → ℝ) (x : X) : cden u x ≤ 1 := by
  simpa [cden] using pow_le_pow_left₀ (le_min (pot_nonneg u x) zero_le_one)
    (min_le_right (pot u x) 1) 3

lemma cden_eq {u : X → ℝ} (h : cap u) :
    cden u =ᵐ[volume] fun x => |u x|^((3:ℝ)/2) := by
  filter_upwards [h.2.2.2] with x hx
  have hh : min ((pot u x)^2) 1 = (min (pot u x) 1)^2 := by
    rcases le_total (pot u x) 1 with ha|ha
    · rw [min_eq_left ha,min_eq_left]
      nlinarith [pot_nonneg u x]
    · rw [min_eq_right ha,min_eq_right] <;> nlinarith
  rw [hx,hh,abs_of_nonneg (sq_nonneg _),← Real.rpow_two,← Real.rpow_mul
    (le_min (pot_nonneg u x) zero_le_one),show (2:ℝ)*(3/2) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  rfl

lemma cden_int {u : X → ℝ} (h : cap u) : Integrable (cden u) volume :=
  (cap_density h).congr (cden_eq h).symm

lemma mass_nonneg (u : X → ℝ) : 0 ≤ mass u := integral_nonneg (cden_nonneg u)

lemma cden_pot_int {u : X → ℝ} (h : cap u) (x : X) :
    Integrable (fun y => k (x-y) * cden u y) volume := by
  apply (pot_int h x).congr
  filter_upwards [cden_eq h] with y hy
  rw [hy]

lemma cden_pot_eq {u : X → ℝ} (h : cap u) (x : X) :
    pot u x = ∫ y, k (x-y) * cden u y := by
  apply integral_congr_ae
  filter_upwards [cden_eq h] with y hy
  rw [hy]

lemma nearK_int : Integrable nearK volume := by
  have hi := rieszNearKernel_memLp (N:=3) (alpha:=1) (t:=1)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [ENNReal.ofReal_one,memLp_one_iff_integrable] at hi
  exact hi

lemma nearK_nonneg (x : X) : 0 ≤ nearK x := by
  apply indicator_nonneg
  intro y _
  rw [kernel_simplify]
  positivity

lemma unitHalf_pos : 0 < unitHalf := by
  apply ENNReal.toReal_pos
  · exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).ne'
  · exact measure_ball_lt_top.ne

lemma cden_le_mono {u : X → ℝ} (h : cap u) {x y : X} (hxy : ‖x‖ < ‖y‖) :
    cden u y ≤ cden u x := by
  exact pow_le_pow_left₀ (le_min (pot_nonneg u y) zero_le_one)
    (min_le_min_right 1 (pot_lt h hxy).le) _

lemma cden_scaled_mass {u : X → ℝ} {r : ℝ} (hr : 0 < r) :
    (∫ z : X, r^3 * cden u (r • z)) = mass u := by
  rw [integral_const_mul,Measure.integral_comp_smul volume (cden u) r]
  simp only [X,finrank_euclideanSpace_fin,smul_eq_mul,abs_of_pos (by positivity : 0 < (r^3)⁻¹),mass]
  field_simp

lemma cden_scaled_bound {u : X → ℝ} (h : cap u) {r : ℝ} (hr : 0 < r)
    {z : X} (hz : 1/2 ≤ ‖z‖) : r^3 * cden u (r • z) ≤ mass u/unitHalf := by
  have hi := ((cden_int h).comp_smul hr.ne').const_mul (r^3)
  rw [le_div_iff₀ unitHalf_pos, mul_comm]
  calc
    _ = ∫ _x in Metric.ball (0 : X) (1/2), r^3 * cden u (r • z) := by
      rw [setIntegral_const,smul_eq_mul]; rfl
    _ ≤ ∫ x in Metric.ball (0 : X) (1/2), r^3 * cden u (r • x) := by
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        hi.integrableOn measurableSet_ball (fun x hx => ?_)
      refine mul_le_mul_of_nonneg_left (cden_le_mono h ?_) (by positivity)
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hr.le]
      simp only [Metric.mem_ball,dist_zero_right] at hx
      exact mul_lt_mul_of_pos_left (hx.trans_le hz) hr
    _ ≤ ∫ x : X, r^3 * cden u (r • x) :=
      setIntegral_le_integral hi (Eventually.of_forall fun x =>
        mul_nonneg (by positivity) (cden_nonneg _ _))
    _ = mass u := cden_scaled_mass hr

lemma k_scale {r : ℝ} (hr : 0 < r) (x : X) : k (r • x) = k x/r^2 := by
  rw [kernel_simplify,kernel_simplify,norm_smul,Real.norm_of_nonneg hr.le,mul_pow,
    mul_inv_rev,div_eq_mul_inv]
  ring

lemma k_nonneg (x : X) : 0 ≤ k x := by rw [kernel_simplify]; positivity

lemma k_far_bound {x : X} {r : ℝ} (hr : 0 < r) (hx : r ≤ ‖x‖) : k x ≤ ck/r^2 := by
  rw [kernel_simplify,div_eq_mul_inv ck]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hr 2) (pow_le_pow_left₀ hr.le hx 2)) ck_pos.le

lemma cden_scaled_pot {u : X → ℝ} (h : cap u) {r : ℝ} (hr : 0 < r) (e : X) :
    r^2 * pot u (r • e) = ∫ z, k (e-z) * (r^3 * cden u (r • z)) := by
  have hp := Measure.integral_comp_smul volume
    (fun y : X => k (r • e - y)*cden u y) r
  simp only [X,finrank_euclideanSpace_fin,smul_eq_mul,abs_of_pos (by positivity : 0 < (r^3)⁻¹)] at hp
  calc
    _ = r^5 * ((r^3)⁻¹ * pot u (r • e)) := by field_simp
    _ = r^5 * (∫ z, k (r • e - r • z)*cden u (r • z)) := by
      rw [cden_pot_eq h,hp]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      dsimp only
      rw [← smul_sub,k_scale hr]
      field_simp

lemma cden_scaled_pot_int {u : X → ℝ} (h : cap u) {r : ℝ} (hr : 0 < r) (e : X) :
    Integrable (fun z => k (e-z) * (r^3 * cden u (r • z))) volume := by
  apply (((cden_pot_int h (r • e)).comp_smul hr.ne').const_mul (r^5)).congr
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [← smul_sub,k_scale hr]
  field_simp

def nearMass := ∫ x, nearK x
lemma nearMass_nonneg : 0 ≤ nearMass := integral_nonneg nearK_nonneg
def tailBound (u : X → ℝ) := (mass u/unitHalf)*nearMass + (ck/(1/2)^2) * mass u

theorem pot_quadratic_bound {u : X → ℝ} (h : cap u)
    {r : ℝ} (hr : 0 < r) {e : X} (he : ‖e‖=1) :
    r^2 * pot u (r • e) ≤ tailBound u := by
  have hi := ((cden_int h).comp_smul hr.ne').const_mul (r^3)
  have h₁ := (nearK_int.comp_sub_left e).const_mul (mass u/unitHalf)
  have h₂ := hi.const_mul (ck/(1/2)^2)
  have hm := mass_nonneg u
  have hv := unitHalf_pos
  have hk := ck_pos
  rw [cden_scaled_pot h hr]
  calc
    _ ≤ ∫ z, (mass u/unitHalf)*nearK (e-z) + (ck/(1/2)^2)*(r^3*cden u (r • z)) := by
      apply integral_mono_ae (cden_scaled_pot_int h hr e) (h₁.add h₂)
      refine Eventually.of_forall fun z => ?_
      dsimp only [Pi.add_apply]
      have hd := cden_nonneg u (r • z)
      rcases lt_or_ge ‖e-z‖ (1/2) with hn|hf
      · have hz : 1/2 ≤ ‖z‖ := by linarith [norm_sub_norm_le e z]
        have hn' : nearK (e-z) = k (e-z) := indicator_of_mem
          (by rw [Metric.mem_ball,dist_zero_right]; linarith) _
        rw [hn',mul_comm (k (e-z))]
        exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_right (cden_scaled_bound h hr hz) (k_nonneg _))
          (by positivity)
      · exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (nearK_nonneg _))
          (mul_le_mul_of_nonneg_right (k_far_bound (by norm_num : (0:ℝ) < 1/2) hf) (by positivity))
    _ = tailBound u := by
      rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_sub_left_eq_self,
        cden_scaled_mass hr]
      rfl

theorem cap_slow_tail {u : X → ℝ} (h : cap u) {R : ℝ}
    (hc : contact u R) {e : X} (he : ‖e‖=1) : SlowTail (ray u R e) := by
  have hR := hc.1
  have hb : 0 ≤ tailBound u := le_trans
    (mul_nonneg (sq_nonneg _) (pot_nonneg _ _)) (pot_quadratic_bound h hR he)
  refine ⟨tailBound u/R^2,by positivity,fun t ht => ?_⟩
  have ht' : 0 < t := by linarith
  unfold ray
  rw [abs_of_nonneg (pot_nonneg _ _),div_div,le_div_iff₀ (by positivity),
    mul_comm,← mul_pow]
  exact pot_quadratic_bound h (by positivity) he

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

def shortK (a : ℝ) (x : X) := (a^2)⁻¹ * nearK (a⁻¹ • x)

lemma shortK_int {a : ℝ} (ha : 0 < a) : Integrable (shortK a) volume :=
  (nearK_int.comp_smul (inv_ne_zero ha.ne')).const_mul _

lemma shortK_nonneg (a : ℝ) (x : X) : 0 ≤ shortK a x :=
  mul_nonneg (by positivity) (nearK_nonneg _)

lemma shortK_eq {a : ℝ} (ha : 0 < a) {x : X} (hx : ‖x‖ < a) : shortK a x = k x := by
  have hmem : a⁻¹ • x ∈ Metric.ball (0 : X) 1 := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_lt_iff₀ ha).mpr (by simpa)
  unfold shortK nearK
  rw [indicator_of_mem hmem,k_scale (inv_pos.mpr ha)]
  field_simp

lemma shortK_mass {a : ℝ} (ha : 0 < a) : (∫ x, shortK a x) = a*nearMass := by
  unfold shortK nearMass
  rw [integral_const_mul,Measure.integral_comp_smul volume nearK a⁻¹]
  simp only [X,finrank_euclideanSpace_fin,smul_eq_mul,
    abs_of_pos (by positivity : 0 < ((a⁻¹)^3)⁻¹)]
  field_simp

def dropD (u : X → ℝ) (t : ℝ) (x : X) := cden u x - cden u (t • x)

lemma pot_smul_le {u : X → ℝ} (h : cap u) {t : ℝ} (ht : 1 < t) (x : X) :
    pot u (t • x) ≤ pot u x := by
  by_cases hx : x=0
  · simp [hx]
  have ht' : 0 < t := by linarith
  apply le_of_lt
  apply pot_lt h
  rw [norm_smul,Real.norm_of_nonneg ht'.le]
  exact lt_mul_of_one_lt_left (norm_pos_iff.mpr hx) ht

lemma dropD_nonneg {u : X → ℝ} (h : cap u) {t : ℝ} (ht : 1 < t) (x : X) :
    0 ≤ dropD u t x := by
  unfold dropD cden
  exact sub_nonneg.mpr <| pow_le_pow_left₀ (le_min (pot_nonneg _ _) zero_le_one)
    (min_le_min_right 1 (pot_smul_le h ht x)) _

lemma dropD_le_one (u : X → ℝ) (t : ℝ) (x : X) :
    dropD u t x ≤ 1 := (sub_le_self _ (cden_nonneg _ _)).trans (cden_le_one _ _)

lemma cube_drop_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ x) :
    (min x 1)^3 - (min y 1)^3 ≤ 3*(x-y) := by
  let a := min x 1
  let b := min y 1
  have ha : 0 ≤ a := le_min hx zero_le_one
  have hb : 0 ≤ b := le_min hy zero_le_one
  have ha' : a ≤ 1 := min_le_right _ _
  have hb' : b ≤ 1 := min_le_right _ _
  have hab : b ≤ a := min_le_min_right 1 h
  have hdiff : a - b ≤ x - y := by
    unfold a b
    rcases le_total x 1 with hu | hu
    · rw [min_eq_left hu,min_eq_left (h.trans hu)]
    · rw [min_eq_right hu]
      rcases le_total y 1 with hv | hv
      · rw [min_eq_left hv]; linarith
      · rw [min_eq_right hv]; linarith
  have hq : a^2 + a*b + b^2 ≤ 3 := by nlinarith
  calc
    _ = (a^2+a*b+b^2)*(a-b) := by unfold a b; ring
    _ ≤ 3*(a-b) := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hab)
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (by norm_num)

lemma dropD_le_pot {u : X → ℝ} (h : cap u) {t : ℝ} (ht : 1 < t) (x : X) :
    dropD u t x ≤ 3*(pot u x - pot u (t • x)) :=
  cube_drop_le (pot_nonneg _ _) (pot_nonneg _ _) (pot_smul_le h ht x)

lemma dropD_int {u : X → ℝ} (h : cap u) {t : ℝ} (ht : 0 < t) :
    Integrable (dropD u t) volume := (cden_int h).sub ((cden_int h).comp_smul ht.ne')

lemma dropD_mass {u : X → ℝ} (h : cap u) {t : ℝ} (ht : 1 < t) :
    (∫ x, dropD u t x) ≤ 3*mass u*(t-1) := by
  have ht' : 0 < t := by linarith
  unfold dropD
  rw [integral_sub (cden_int h) ((cden_int h).comp_smul ht'.ne'),
    Measure.integral_comp_smul volume (cden u) t]
  simp only [X,finrank_euclideanSpace_fin,smul_eq_mul,
    abs_of_pos (by positivity : 0 < (t^3)⁻¹)]
  have hh : 1 - (t^3)⁻¹ ≤ 3*(t-1) := by
    field_simp
    have hp : 0 ≤ (t-1)^2 * (3*t^2+2*t+1) := by positivity
    linarith
  calc
    _ = (1 - (t^3)⁻¹) * mass u := by unfold mass; ring
    _ ≤ 3*(t-1)*mass u := mul_le_mul_of_nonneg_right hh (mass_nonneg _)
    _ = _ := by ring

lemma scaled_pot_int {u : X → ℝ} (h : cap u) {t : ℝ} (ht : 0 < t) (x : X) :
    Integrable (fun y => k (x-y) * cden u (t • y)) volume := by
  refine ((cden_scaled_pot_int h ht x).const_mul ((t^3)⁻¹)).congr ?_
  refine Eventually.of_forall fun y => ?_
  dsimp only
  field_simp

lemma scaled_pot_eq {u : X → ℝ} (h : cap u) {t : ℝ} (ht : 0 < t) (x : X) :
    (∫ y, k (x-y)*cden u (t • y)) = pot u (t • x)/t := by
  have hh := cden_scaled_pot h ht x
  simp_rw [← mul_left_comm (t^3) (k _) (cden u _)] at hh
  rw [integral_const_mul] at hh
  field_simp
  apply mul_left_cancel₀ (by positivity : (t^2) ≠ 0)
  linear_combination -hh

lemma dropD_pot_int {u : X → ℝ} (h : cap u) {t : ℝ} (ht : 0 < t) (x : X) :
    Integrable (fun y => k (x-y) * dropD u t y) volume := by
  simp only [dropD,mul_sub]
  exact (cden_pot_int h x).sub (scaled_pot_int h ht x)

lemma pot_drop_le_integral {u : X → ℝ} (h : cap u) {t : ℝ} (ht : 1 < t) (x : X) :
    pot u x - pot u (t • x) ≤ ∫ y, k (x-y)*dropD u t y := by
  have ht' : 0 < t := by linarith
  simp only [dropD,mul_sub]
  rw [integral_sub (cden_pot_int h x) (scaled_pot_int h ht' x),
    ← cden_pot_eq h,scaled_pot_eq h ht']
  exact sub_le_sub_left (div_le_self (pot_nonneg _ _) ht.le) _

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

lemma short_split_bound {u : X → ℝ} (h : cap u) {t : ℝ} (ht : 1 < t)
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hb : ∀ z, dropD u t z ≤ B) (x : X) :
    pot u x - pot u (t • x) ≤ B*(a*nearMass) + (ck/a^2)*(3*mass u*(t-1)) := by
  have ht' : 0 < t := by linarith
  have h₁ := ((shortK_int ha).comp_sub_left x).const_mul B
  have h₂ := (dropD_int h ht').const_mul (ck/a^2)
  have hkc := ck_pos
  apply (pot_drop_le_integral h ht x).trans
  calc
    _ ≤ ∫ y, B*shortK a (x-y) + (ck/a^2)*dropD u t y := by
      apply integral_mono_ae (dropD_pot_int h ht' x) (h₁.add h₂)
      refine Eventually.of_forall fun z => ?_
      dsimp only [Pi.add_apply]
      have hd := dropD_nonneg h ht z
      rcases lt_or_ge ‖x-z‖ a with hn|hf
      · rw [shortK_eq ha hn,mul_comm (k (x-z))]
        exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_right (hb z) (k_nonneg _)) (by positivity)
      · exact le_add_of_nonneg_of_le (mul_nonneg hB (shortK_nonneg _ _))
          (mul_le_mul_of_nonneg_right (k_far_bound ha hf) hd)
    _ ≤ _ := by
      rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,
        integral_sub_left_eq_self,shortK_mass ha]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (dropD_mass h ht) (by positivity))

lemma small_scale : ∃ a : ℝ, 0 < a ∧ a*nearMass ≤ 1/6 := by
  have hn := nearMass_nonneg
  refine ⟨1/(6*(nearMass+1)),by positivity,?_⟩
  field_simp
  linarith

theorem cap_dilation_lipschitz {u : X → ℝ} (h : cap u) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : ℝ), 1 < t → ∀ x : X,
      pot u x - pot u (t • x) ≤ A*(t-1) := by
  obtain ⟨a,ha,ha'⟩ := small_scale
  have hkc := ck_pos
  have hm := mass_nonneg u
  refine ⟨6*(ck/a^2)*mass u,by positivity,?_⟩
  intro t ht
  let B := sSup (Set.range (dropD u t))
  have hbdd : BddAbove (Set.range (dropD u t)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,rfl⟩
    exact dropD_le_one _ _ _
  have hb (x : X) : dropD u t x ≤ B := le_csSup hbdd (mem_range_self x)
  have hB : 0 ≤ B := (dropD_nonneg h ht 0).trans (hb 0)
  let E := (ck/a^2)*(3*mass u*(t-1))
  have hrow (x : X) : pot u x - pot u (t • x) ≤ B/6 + E := by
    apply (short_split_bound h ht ha hB hb x).trans
    exact add_le_add (by linarith only [mul_le_mul_of_nonneg_left ha' hB]) le_rfl
  have hB' : B ≤ 3*(B/6 + E) := by
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨x,rfl⟩
    exact (dropD_le_pot h ht x).trans (mul_le_mul_of_nonneg_left (hrow x) (by norm_num))
  intro x
  apply (hrow x).trans
  unfold E at hB' ⊢
  linarith only [hB']

theorem cap_lip_at_one {u : X → ℝ} (h : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) : LipAtOne (ray u R e) := by
  obtain ⟨A,hA,hA'⟩ := cap_dilation_lipschitz h
  refine ⟨A,hA,fun t ht _ => ?_⟩
  have h1 := contact_one hc he
  unfold ray at h1 ⊢
  rw [mul_one] at h1
  have hp := hA' t ht (R • e)
  rw [h1,smul_smul,mul_comm t R] at hp
  rw [abs_sub_comm,abs_of_nonneg]
  · exact hp
  · have hle := pot_smul_le h ht (R • e)
    rw [h1,smul_smul,mul_comm t R] at hle
    exact sub_nonneg.mpr hle

theorem cap_physical_data {u : X → ℝ} (h : cap u) {R : ℝ} (hc : contact u R)
    (hm : ∀ e : X, ‖e‖=1 → model R (ray u R e)) : PhysicalData u R :=
  ⟨pot_cont h,fun e he => ⟨hm e he,cap_lip_at_one h hc he,cap_slow_tail h hc he⟩⟩

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section

abbrev Y := EuclideanSpace ℝ (Fin 2)

def decompose : X ≃ᵐ (ℝ × Y) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

lemma decompose_mp : MeasurePreserving decompose volume (volume.prod volume) := by
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin 2))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

lemma decompose_norm (x : X) : ‖x‖ = Real.sqrt ((decompose x).1^2 + ‖(decompose x).2‖^2) := by
  have he : ‖x‖^2 = (decompose x).1^2 + ‖(decompose x).2‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    change ‖x 0‖^2 + ∑ i : Fin 2, ‖x i.succ‖^2 =
      (x 0)^2 + ∑ i : Fin 2, ‖x ((0:Fin 3).succAbove i)‖^2
    rw [Real.norm_eq_abs,sq_abs,Fin.succAbove_zero]
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

def hyp (z r : ℝ) := Real.sqrt (z^2 + r^2)

lemma hyp_deriv (z : ℝ) : ∀ r ∈ Ioi (0:ℝ),
    HasDerivWithinAt (hyp z) (r / hyp z r) (Ioi 0) r := by
  intro r hr
  have hr' : 0 < r := hr
  have hd : HasDerivAt (fun t : ℝ => z^2+t^2) (2*r) r := by
    simpa using ((hasDerivAt_pow 2 r).const_add (z^2))
  have hx := hd.sqrt (by positivity)
  rw [show 2*r/(2*Real.sqrt (z^2+r^2))=r/hyp z r by
    unfold hyp
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]] at hx
  exact hx.hasDerivWithinAt

lemma hyp_inj (z : ℝ) : InjOn (hyp z) (Ioi 0) := by
  intro a ha b hb he
  have hsq := congrArg (fun t : ℝ => t^2) he
  simp only [hyp, Real.sq_sqrt (by positivity : 0 ≤ z^2+a^2),
    Real.sq_sqrt (by positivity : 0 ≤ z^2+b^2),add_right_inj] at hsq
  exact (sq_eq_sq₀ (le_of_lt (mem_Ioi.mp ha)) (le_of_lt (mem_Ioi.mp hb))).mp hsq

lemma hyp_image (z : ℝ) : hyp z '' Ioi 0 = Ioi |z| := by
  ext s
  constructor
  · rintro ⟨r,hr,rfl⟩
    have hr' : 0 < r := hr
    change |z| < Real.sqrt (z^2+r^2)
    apply (Real.lt_sqrt (abs_nonneg _)).mpr
    rw [sq_abs]
    exact lt_add_of_pos_right _ (by positivity)
  intro hs
  have hs' : |z| < s := hs
  have hs0 := (abs_nonneg z).trans_lt hs'
  have hp : 0 < s^2-z^2 := by
    rw [← sq_abs z]
    exact sub_pos.mpr (pow_lt_pow_left₀ hs' (abs_nonneg _) (by decide))
  refine ⟨Real.sqrt (s^2-z^2), Real.sqrt_pos.mpr hp, ?_⟩
  rw [hyp,Real.sq_sqrt hp.le,add_sub_cancel,Real.sqrt_sq hs0.le]

lemma hyp_change (z : ℝ) (f : ℝ → ℝ) :
    (IntegrableOn (fun s => s*f s) (Ioi |z|) ↔
      IntegrableOn (fun r => r*f (hyp z r)) (Ioi 0)) ∧
    (∫ s in Ioi |z|, s*f s) = ∫ r in Ioi (0:ℝ), r*f (hyp z r) := by
  have he : (fun r => |r/hyp z r| • (hyp z r * f (hyp z r))) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun r => r * f (hyp z r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    have hp : 0 < hyp z r := by unfold hyp; positivity
    rw [smul_eq_mul,abs_of_pos (div_pos hr' hp),← mul_assoc,div_mul_cancel₀ _ hp.ne']
  rw [← hyp_image z,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (hyp_deriv z) (hyp_inj z),integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (hyp_deriv z) (hyp_inj z)]
  exact ⟨integrable_congr he,integral_congr_ae he⟩

lemma plane_int_iff (z : ℝ) (f : ℝ → ℝ) :
    Integrable (fun y : Y => f (hyp z ‖y‖)) volume ↔
      IntegrableOn (fun s => s * f s) (Ioi |z|) := by
  rw [(hyp_change z f).1,integrable_fun_norm_addHaar (volume : Measure Y)
    (f := fun r => f (hyp z r))]
  simp [Y,finrank_euclideanSpace]

lemma plane_eq (z : ℝ) (f : ℝ → ℝ) :
    (∫ y : Y, f (hyp z ‖y‖)) = (2*Real.pi) * ∫ s in Ioi |z|, s * f s := by
  rw [(hyp_change z f).2,integral_fun_norm_addHaar (volume : Measure Y)
    (fun r => f (hyp z r))]
  have hv : (volume : Measure Y).real (Metric.ball 0 1) = Real.pi := by
    rw [Measure.real,EuclideanSpace.volume_ball_fin_two,ENNReal.ofReal_one,one_pow,
      one_mul,ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [hv]
  simp [Y,finrank_euclideanSpace,smul_eq_mul,nsmul_eq_mul,mul_assoc]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section

def cart (F : ℝ → ℝ → ℝ) (p : ℝ × Y) : ℝ := F (hyp p.1 ‖p.2‖) p.1
def shell (F : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if |p.1| < p.2 then (2*Real.pi)*(p.2*F p.2 p.1) else 0

lemma cart_comp (F : ℝ → ℝ → ℝ) : cart F ∘ decompose = (fun x => F ‖x‖ (x 0)) := by
  funext x
  rw [decompose_norm x]
  rfl

lemma shell_at_z (F : ℝ → ℝ → ℝ) (z : ℝ) :
    (fun s => shell F (z,s)) =
    (Ioi |z|).indicator (fun s => (2*Real.pi)*(s*F s z)) := by
  funext s
  simp only [shell,indicator,mem_Ioi]

lemma shell_at_s (F : ℝ → ℝ → ℝ) (s : ℝ) :
    (fun z => shell F (z,s)) =
    (Ioo (-s) s).indicator (fun z => (2*Real.pi)*(s*F s z)) := by
  funext z
  simp only [shell,indicator,mem_Ioo,abs_lt]

lemma shell_norm (F : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    ‖shell F p‖ = shell (fun s z => ‖F s z‖) p := by
  unfold shell
  split_ifs with h
  · have hs := (abs_nonneg _).trans_lt h
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi),norm_mul p.2,
      Real.norm_of_nonneg hs.le]
  · exact norm_zero

lemma shell_z_eq (F : ℝ → ℝ → ℝ) (z : ℝ) :
    (∫ s, shell F (z,s)) = ∫ y, cart F (z,y) := by
  rw [shell_at_z,integral_indicator measurableSet_Ioi,integral_const_mul]
  exact (plane_eq z (fun s => F s z)).symm

lemma shell_s_eq (F : ℝ → ℝ → ℝ) (s : ℝ) :
    (∫ z, shell F (z,s)) =
      (2*Real.pi) * (s * ∫ z in Ioo (-s) s, F s z) := by
  rw [shell_at_s,integral_indicator measurableSet_Ioo,integral_const_mul,integral_const_mul]

lemma shell_int {F : ℝ → ℝ → ℝ} (hm : Measurable (fun p : ℝ × ℝ => F p.1 p.2))
    (hi : Integrable (cart F) (volume.prod volume)) :
    Integrable (shell F) (volume.prod volume) := by
  have hmeas : Measurable (shell F) := by
    exact Measurable.ite (measurableSet_lt measurable_fst.abs measurable_snd)
      (measurable_const.mul (measurable_snd.mul (hm.comp measurable_swap))) measurable_const
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [hi.prod_right_ae] with z hz
    rw [shell_at_z,integrable_indicator_iff measurableSet_Ioi]
    exact ((plane_int_iff z (fun s => F s z)).mp hz).const_mul (2*Real.pi)
  · apply hi.integral_norm_prod_left.congr
    refine Eventually.of_forall fun z => ?_
    simp_rw [shell_norm]
    exact (shell_z_eq (fun s z => ‖F s z‖) z).symm

def axial (F : ℝ → ℝ → ℝ) (s : ℝ) := s * ∫ z in Ioo (-s) s, F s z

lemma axial_integral (F : ℝ → ℝ → ℝ) :
    (∫ s, axial F s) = ∫ s in Ioi (0:ℝ), axial F s := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  by_cases hs : 0 < s
  · rw [indicator_of_mem (mem_Ioi.mpr hs)]
  · rw [indicator_of_notMem (notMem_Ioi.mpr (not_lt.mp hs)),axial,
      Ioo_eq_empty_of_le (by linarith : s ≤ -s),setIntegral_empty,mul_zero]

theorem cylinder {F : ℝ → ℝ → ℝ} (hm : Measurable (fun p : ℝ × ℝ => F p.1 p.2))
    (hi : Integrable (fun y : X => F ‖y‖ (y 0)) volume) :
    IntegrableOn (axial F) (Ioi 0) ∧
    (∫ y : X, F ‖y‖ (y 0)) = 2*Real.pi * ∫ s in Ioi (0:ℝ), axial F s := by
  have hc : Integrable (cart F) (volume.prod volume) :=
    (decompose_mp.integrable_comp_emb decompose.measurableEmbedding).mp
      (by rw [cart_comp]; exact hi)
  have hs := shell_int hm hc
  constructor
  · apply Integrable.integrableOn
    apply (hs.integral_prod_right.const_mul (2*Real.pi)⁻¹).congr
    refine Eventually.of_forall fun s => ?_
    dsimp only
    rw [shell_s_eq,inv_mul_cancel_left₀ (by positivity : 2*Real.pi ≠ 0)]
    rfl
  · calc
      _ = ∫ x, cart F (decompose x) := by
        exact congrArg (fun f : X → ℝ => ∫ x, f x) (cart_comp F).symm
      _ = ∫ p, cart F p ∂volume.prod volume :=
        decompose_mp.integral_comp decompose.measurableEmbedding _
      _ = ∫ p, shell F p ∂volume.prod volume := by
        rw [integral_prod _ hc,integral_prod _ hs]
        simp_rw [shell_z_eq]
      _ = 2*Real.pi * ∫ s in Ioi (0:ℝ), axial F s := by
        rw [integral_prod_symm _ hs,← axial_integral,← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall (shell_s_eq F))

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
noncomputable section

def pole : X := EuclideanSpace.single 0 1
lemma pole_norm : ‖pole‖ = 1 := by simp [pole]
def kernelSlice (t : ℝ) (g : ℝ → ℝ) (s z : ℝ) :=
  (1/(2*Real.pi^2)) * (s^2+t^2-2*t*z)⁻¹ * g s

lemma axial_distance (t : ℝ) (y : X) :
    ‖t • pole-y‖^2 = ‖y‖^2+t^2-2*t*y 0 := by
  rw [norm_sub_sq_real,norm_smul,pole_norm,mul_one,Real.norm_eq_abs,sq_abs,
    real_inner_smul_left,pole,EuclideanSpace.inner_single_left,map_one,one_mul]
  ring

lemma kernelSlice_eval (t : ℝ) (g : ℝ → ℝ) (y : X) :
    kernelSlice t g ‖y‖ (y 0) = k (t • pole-y) * g ‖y‖ := by
  rw [kernelSlice,kernel_simplify,axial_distance]

lemma scaled_interval {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    (∫ z in Ioo (-s) s, f z) = s * ∫ u in (-1:ℝ)..1, f (s*u) := by
  rw [intervalIntegral.integral_comp_mul_left f hs.ne',mul_neg_one,mul_one,
    smul_eq_mul,mul_inv_cancel_left₀ hs.ne',intervalIntegral.integral_of_le
      (by linarith : -s ≤ s),integral_Ioc_eq_integral_Ioo]

lemma axial_slice {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hne : s ≠ t)
    (g : ℝ → ℝ) :
    axial (kernelSlice t g) s = (1/(2*Real.pi^2)) * (K t s * g s) := by
  have he : (fun u => kernelSlice t g s (s*u)) =
      (fun u => (1/(2*Real.pi^2))*(angular t s u)⁻¹*g s) := by
    funext u
    unfold kernelSlice angular
    rw [show 2*t*(s*u) = 2*s*t*u by ring]
  rw [axial,scaled_interval hs,he,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul,← angular_integral ht hs hne]
  ring

theorem polar_slice {g : ℝ → ℝ} (hm : Measurable g) {t : ℝ} (ht : 0 < t)
    (hi : Integrable (fun y : X => k (t • pole-y) * g ‖y‖) volume) :
    IntegrableOn (fun s => K t s * g s) (Ioi 0) ∧
    (∫ y : X, k (t • pole-y) * g ‖y‖) =
      1/Real.pi * ∫ s in Ioi (0:ℝ), K t s * g s := by
  have hm' : Measurable (fun p : ℝ × ℝ => kernelSlice t g p.1 p.2) := by
    unfold kernelSlice
    fun_prop
  have hi' : Integrable (fun y : X => kernelSlice t g ‖y‖ (y 0)) volume := by
    simpa only [kernelSlice_eval] using hi
  obtain ⟨ha,hb⟩ := cylinder hm' hi'
  have hne : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), s ≠ t :=
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne t)
  have he : axial (kernelSlice t g) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun s => (1/(2*Real.pi^2)) * (K t s * g s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,hne] with s hs hst
    exact axial_slice ht hs hst g
  constructor
  · apply (ha.const_mul (2*Real.pi^2)).congr
    filter_upwards [he] with s hs
    rw [hs]
    have hp := Real.pi_pos
    field_simp
  · simp_rw [kernelSlice_eval] at hb
    rw [hb,integral_congr_ae he,integral_const_mul]
    have hp := Real.pi_pos
    field_simp

theorem normalized_polar {g : ℝ → ℝ} (hm : Measurable g)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hi : Integrable (fun y : X => k ((R*t) • pole-y) * g ‖y‖) volume) :
    IntegrableOn (fun s => K t s * g (R*s)) (Ioi 0) ∧
    (∫ y : X, k ((R*t) • pole-y) * g ‖y‖) =
      R/Real.pi * ∫ s in Ioi (0:ℝ), K t s * g (R*s) := by
  obtain ⟨ha,hb⟩ := polar_slice hm (mul_pos hR ht) hi
  have hi' := (integrableOn_Ioi_comp_mul_left_iff
    (fun s => K (R*t) s * g s) 0 hR).mpr (by rw [mul_zero]; exact ha)
  have he := integral_comp_mul_left_Ioi (fun s => K (R*t) s * g s) 0 hR
  simp only [K_scale hR,mul_zero,smul_eq_mul] at hi' he
  refine ⟨hi',?_⟩
  rw [hb,he]
  field_simp

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section

def rayDensity (u : X → ℝ) (e : X) (s : ℝ) :=
  |min ((pot u (s • e))^2) 1|^((3:ℝ)/2)

lemma rayDensity_meas {u : X → ℝ} (h : cap u) (e : X) :
    Measurable (rayDensity u e) := by
  have hc : Continuous (pot u) := pot_cont h
  unfold rayDensity
  fun_prop

lemma rayDensity_ae {u : X → ℝ} (h : cap u) {e : X} (he : ‖e‖ = 1) :
    (fun y => rayDensity u e ‖y‖) =ᵐ[volume] (fun y => |u y|^((3:ℝ)/2)) := by
  filter_upwards [h.2.2.2] with y hy
  have hn : ‖‖y‖ • e‖ = ‖y‖ := by
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),he,mul_one]
  rw [rayDensity,pot_radial h _ _ hn,hy]

lemma rayDensity_core {u : X → ℝ} {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    rayDensity u e (R*s) = 1 := by
  have hn : ‖(R*s) • e‖ ≤ R := by
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hc.1.le hs.1.le),he,mul_one]
    exact mul_le_of_le_one_right hc.1.le hs.2
  rw [rayDensity,clip_inner hc hn,abs_one,Real.one_rpow]

lemma rayDensity_ext {u : X → ℝ} {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {s : ℝ} (hs : 1 < s) :
    rayDensity u e (R*s) = (ray u R e s)^3 := by
  have hn : R < ‖(R*s) • e‖ := by
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hc.1.le (zero_lt_one.trans hs).le),
      he,mul_one]
    exact lt_mul_of_one_lt_right hc.1 hs
  have hp := (hc.2 _).2.2.mp hn
  have hz := pot_nonneg u ((R*s) • e)
  rw [rayDensity,ray,min_eq_left (by nlinarith : pot u ((R*s) • e)^2 ≤ 1),
    abs_of_nonneg (sq_nonneg _),← Real.rpow_two,← Real.rpow_mul hz,
    show (2:ℝ)*(3/2) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]

theorem ray_integral {u : X → ℝ} (h : cap u)
    {e : X} (he : ‖e‖=1) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    IntegrableOn (fun s => K t s * rayDensity u e (R*s)) (Ioi 0) ∧
    ray u R e t = R/Real.pi * ∫ s in Ioi (0:ℝ), K t s * rayDensity u e (R*s) := by
  have hx : ‖(R*t) • e‖ = ‖(R*t) • pole‖ := by
    rw [norm_smul,norm_smul,he,pole_norm]
  let x := (R*t) • pole
  have heq : (fun y => k (x-y) * |u y|^((3:ℝ)/2)) =ᵐ[volume]
      (fun y => k (x-y) * rayDensity u e ‖y‖) := by
    filter_upwards [rayDensity_ae h he] with y hy
    rw [hy]
  obtain ⟨hi,hI⟩ := normalized_polar (rayDensity_meas h e) hR ht ((pot_int h x).congr heq)
  refine ⟨hi,?_⟩
  rw [ray,pot_radial h _ _ hx]
  exact (integral_congr_ae heq).trans hI

theorem cap_model {u : X → ℝ} (h : cap u)
    {R : ℝ} (hc : contact u R) {e : X} (he : ‖e‖=1) :
    model R (ray u R e) := by
  refine ⟨contact_one hc he,?_⟩
  intro t ht
  obtain ⟨hi,hI⟩ := ray_integral h he hc.1 (zero_lt_one.trans_le ht)
  let F := fun s => K t s * rayDensity u e (R*s)
  have hu : IntegrableOn F (Ioc 0 1) := hi.mono_set Ioc_subset_Ioi_self
  have hv : IntegrableOn F (Ioi 1) := hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have hu' : EqOn F (K t) (Ioc 0 1) := by
    intro s hs
    dsimp only [F]
    rw [rayDensity_core hc he hs,mul_one]
  have hv' : EqOn F (fun s => K t s * (ray u R e s)^3) (Ioi 1) := by
    intro s hs
    dsimp only [F]
    rw [rayDensity_ext hc he hs]
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr (fun _ ha hb => (not_lt_of_ge ha.2) hb)
  refine ⟨(integrableOn_congr_fun hv' measurableSet_Ioi).mp hv,?_⟩
  rw [hI,← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one),
    setIntegral_union hd measurableSet_Ioi hu hv,
    setIntegral_congr_fun measurableSet_Ioc hu',setIntegral_congr_fun measurableSet_Ioi hv']
  rfl

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

def RawTF072 : Prop := by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground;
    let N : ℕ := 3; let α : ℝ := 1; let p : ℝ := 3/2; let X := EuclideanSpace ℝ (Fin N);
    let k := fun z : X => if z=0 then 0 else Real.Gamma (((N : ℝ)-α)/2) /
      (Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2)) * ‖z‖^(α-(N : ℝ));
    let pot := fun (u : X → ℝ) (x : X) => ∫ y : X, k (x-y)*|u y|^p;
    let A := fun (u : X → ℝ) => ∫ x : X, |u x|^2;
    let D := fun (u : X → ℝ) => ∫ x : X, pot u x*|u x|^p;
    let feasible := fun (u : X → ℝ) => MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, |u x| ≤ 1) ∧
      ¬(u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ (N : ℝ)*A u/2-((N : ℝ)+α)*D u/(2*p)=0;
    let capMin := fun (u : X → ℝ) => feasible u ∧ ∀ w, feasible w →
      A u/2-D u/(2*p) ≤ A w/2-D w/(2*p);
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let tend := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a);
    let strong := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x-b x) (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0);
    let cap := fun (u : X → ℝ) =>
      capMin u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧ centered u ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x=min ((pot u x)^2) 1);
    let contact := fun (u : X → ℝ) (R : ℝ) => 0 < R ∧ ∀ x : X,
      (‖x‖=R ↔ pot u x=1) ∧ (‖x‖<R ↔ 1<pot u x) ∧ (R<‖x‖ ↔ pot u x<1);
    let radial := fun (W : X → ℝ) => ∀ x y : X, ‖x‖=‖y‖ → W x=W y;
    let w := fun (r : ℝ) => (r-1)/r^3;
    let K := fun t s : ℝ => s/t*Real.log ((s+t)/|s-t|);
    (∀ u, cap u → (∃ R, contact u R) ∧ ∀ W, radial W → Continuous W →
      (∃ b : ℝ, ∀ x, |W x| ≤ b) →
      (∀ x, W x=∫ y : X, k (x-y)*(if pot u y<1 then 3*(pot u y)^2 else 0)*W y) → W=0) ∧
    (∀ u v, cap u → cap v → (u =ᵐ[MeasureTheory.volume] v) ∧
      ∀ (R₁ R₂ : ℝ) (e : X), contact u R₁ → contact v R₂ → ‖e‖=1 →
      let h₁ := fun t : ℝ => pot u ((R₁*t) • e); let h₂ := fun t : ℝ => pot v ((R₂*t) • e);
      ∀ t : ℝ, 1 < t → (R₂/Real.pi)/w t * (∫ s in Set.Ioi (1 : ℝ),
        |K t s-h₁ t*K 1 s| * ((h₁ s)^2+h₁ s*h₂ s+(h₂ s)^2)*w s) ≤ 1589/1600) ∧
    (∃ Q : ℝ, ∀ q : ℝ, 9/4 < q → Q ≤ q → ∀ u v, target 3 1 (3/2) q u → target 3 1 (3/2) q v →
      ∃ z : X, ∀ᵐ x ∂MeasureTheory.volume, u x=v (x-z))
def Ground072 := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground
def FiniteQ : Prop :=
  (∃ Q : ℝ, ∀ q : ℝ, 9/4 < q → Q ≤ q → ∀ u v, Ground072 3 1 (3/2) q u → Ground072 3 1 (3/2) q v →
      ∃ z : X, ∀ᵐ x ∂MeasureTheory.volume, u x=v (x-z))

def RowGoal : Prop :=
  ∀ u v, cap u → cap v →
    ∀ (R S : ℝ) (e : X), contact u R → contact v S → ‖e‖=1 →
      rowBound S (ray u R e) (ray v S e)
def JacobiGoal : Prop :=
  ∀ u, cap u → ∀ W : X → ℝ, (∀ x y, ‖x‖=‖y‖ → W x=W y) → Continuous W →
    (∃ b : ℝ, ∀ x, |W x| ≤ b) →
    (∀ x, W x=∫ y : X, k (x-y)*(if pot u y<1 then 3*(pot u y)^2 else 0)*W y) → W=0

theorem physical_from_cap {u : X → ℝ} (h : cap u) {R : ℝ} (hc : contact u R) :
    PhysicalData u R := cap_physical_data h hc (fun _ he => cap_model h hc he)

theorem pair_from_row (hb : RowGoal) {u v : X → ℝ} (hu : cap u) (hv : cap v) :
    u =ᵐ[volume] v := by
  obtain ⟨R,hr⟩ := cap_contact hu
  obtain ⟨S,hs⟩ := cap_contact hv
  exact (pair_from_physical hu.2.2.2 hv.2.2.2 hr hs (physical_from_cap hu hr)
    (physical_from_cap hv hs) (fun e he => hb _ _ hu hv R S e hr hs he)).2

set_option maxHeartbeats 800000 in
theorem raw_iff_row_jacobi_finite : RawTF072 ↔ RowGoal ∧ JacobiGoal ∧ FiniteQ := by
  constructor
  · rintro ⟨hj,hb,hq⟩
    exact ⟨fun u v hu hv => (hb u v hu hv).2, fun u hu => (hj u hu).2, hq⟩
  · rintro ⟨hb,hj,hq⟩
    exact ⟨fun u hu => ⟨cap_contact hu, hj u hu⟩,
      fun u v hu hv => ⟨pair_from_row hb hu hv, hb u v hu hv⟩, hq⟩

end
end Scout072
end
end

end TF075Prior
