import Conjectures.Tfc.Tf074.Tf072KernelGeometry
import Mathlib
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf072 by kamyururi (b85dd8cba), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf072.Pressure
section
/- Variational comparison, radius bounds and the exterior tail. -/

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

def sliceK (t s z : ℝ) := 2*s^2/(s^2-t^2*z^2)

lemma slice_den_pos {s t z : ℝ} (ht : 0 < t) (hs : t < s)
    (hz : z ∈ Icc (0:ℝ) 1) : 0 < s^2-t^2*z^2 := by
  have hz' := pow_le_pow_left₀ hz.1 hz.2 2
  rw [one_pow] at hz'
  nlinarith only [mul_le_mul_of_nonneg_left hz' (sq_nonneg t),pow_lt_pow_left₀ hs ht.le
    (by decide : (2:ℕ) ≠ 0)]

lemma sliceK_cont {s t : ℝ} (ht : 0 < t) (hs : t < s) :
    ContinuousOn (sliceK t s) (Icc (0:ℝ) 1) := by
  unfold sliceK
  refine ContinuousOn.div (f:=fun _ => 2*s^2) (g:=fun z : ℝ => s^2-t^2*z^2)
    continuousOn_const (by fun_prop) ?_
  exact fun _ hz => (slice_den_pos ht hs hz).ne'

lemma sliceK_int {s t : ℝ} (ht : 0 < t) (hs : t < s) :
    IntegrableOn (sliceK t s) (Ioc (0:ℝ) 1) :=
  (sliceK_cont ht hs).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem K_as_slice {s t : ℝ} (ht : 0 < t) (hs : t < s) :
    (∫ z in Ioc (0:ℝ) 1, sliceK t s z) = K t s := by
  let F := fun z : ℝ => (s/t)*(Real.log (s+t*z)-Real.log (s-t*z))
  have hd (z : ℝ) (hz : z ∈ uIcc (0:ℝ) 1) : HasDerivAt F (sliceK t s z) z := by
    rw [uIcc_of_le zero_le_one] at hz
    have hp := ht.trans hs
    have h₁ : 0 < s+t*z := by nlinarith [hz.1]
    have h₂ : 0 < s-t*z := by nlinarith [hz.2]
    have h₃ := slice_den_pos ht hs hz
    have hlin := (hasDerivAt_id' z).const_mul t
    have hlog₁ := (hlin.const_add s).log h₁.ne'
    have hlog₂ := (hlin.const_sub s).log h₂.ne'
    have hder := (hlog₁.sub hlog₂).const_mul (s/t)
    convert hder using 1
    unfold sliceK
    field_simp
    ring
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (sliceK_int ht hs)),
    K_logdiff ht (ht.trans hs).le hs.ne']
  simp only [F,mul_one,mul_zero,add_zero,sub_zero,sub_self]

lemma sliceK_convex {s t z : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hs : 1 < s)
    (hz : z ∈ Icc (0:ℝ) 1) :
    (1-t^2)*(sliceK 1 s z-2) ≤ sliceK 1 s z - sliceK t s z := by
  have h₁ := slice_den_pos zero_lt_one hs hz
  have h₂ := slice_den_pos ht (ht'.trans_lt hs) hz
  have h₃ : 0 ≤ 1-t^2 := by nlinarith
  have he : (sliceK 1 s z - sliceK t s z) - (1-t^2)*(sliceK 1 s z-2) =
      2*t^2*z^4*(1-t^2)/((s^2-1^2*z^2)*(s^2-t^2*z^2)) := by
    unfold sliceK
    simp only [one_pow,one_mul] at h₁ ⊢
    have h₂' : 0 < s^2-z^2*t^2 := by rw [mul_comm (z^2)]; exact h₂
    field_simp [h₁.ne',h₂.ne',h₂'.ne']
    ring_nf
  apply sub_nonneg.mp
  rw [he]
  exact div_nonneg (by positivity) (mul_pos h₁ h₂).le

theorem K_core_convex {s t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hs : 1 < s) :
    (1-t^2)*(K 1 s-2) ≤ K 1 s - K t s := by
  have h₁ := sliceK_int zero_lt_one hs
  have h₂ := sliceK_int ht (ht'.trans_lt hs)
  have h₃ : IntegrableOn (fun _ : ℝ => (2:ℝ)) (Ioc 0 1) := integrableOn_const (by simp)
  have hle := setIntegral_mono_on ((h₁.sub h₃).const_mul (1-t^2)) (h₁.sub h₂)
    measurableSet_Ioc (fun z hz => sliceK_convex ht ht' hs ⟨hz.1.le,hz.2⟩)
  simp only [Pi.sub_apply,integral_const_mul,integral_sub h₁ h₃,integral_sub h₁ h₂,
    K_as_slice zero_lt_one hs,K_as_slice ht (ht'.trans_lt hs)] at hle
  norm_num [setIntegral_const] at hle
  exact hle

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

def extCube (f : ℝ → ℝ) := ∫ s in Ioi (1:ℝ), (f s)^3
def extFourth (f : ℝ → ℝ) := ∫ s in Ioi (1:ℝ), s^2*(f s)^4

lemma K1_lb {s : ℝ} (hs : 1 < s) : 2 ≤ K 1 s := by
  have hp := zero_lt_one.trans hs
  rw [K,abs_of_pos (sub_pos.mpr hs),div_one]
  calc
    _ = s*(2*1/s) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_ratio_bound zero_le_one hs).1 hp.le

lemma extCube_int {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    IntegrableOn (fun s => (ray u R e s)^3) (Ioi (1:ℝ)) := by
  apply (model_all hu hc he zero_lt_one).1.mono'
  · exact ((ray_contD hu R e).pow 3).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hp : 0 ≤ (ray u R e s)^3 := pow_nonneg (pot_nonneg _ _) _
    rw [Real.norm_eq_abs,abs_of_nonneg hp]
    exact le_mul_of_one_le_left hp (by linarith [K1_lb hs])

lemma extCube_nonneg (u : X → ℝ) (R : ℝ) (e : X) : 0 ≤ extCube (ray u R e) :=
  setIntegral_nonneg measurableSet_Ioi (fun _ _ => pow_nonneg (pot_nonneg _ _) _)

lemma extFourth_nonneg (f : ℝ → ℝ) : 0 ≤ extFourth f :=
  setIntegral_nonneg measurableSet_Ioi (fun _ _ => by positivity)

lemma exterior_core_diff {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (1-t^2)*(exterior (ray u R e) 1-2*extCube (ray u R e)) ≤
    exterior (ray u R e) 1 - exterior (ray u R e) t := by
  have h₁ := (model_all hu hc he zero_lt_one).1
  have h₂ := (model_all hu hc he ht).1
  have h₃ := (extCube_int hu hc he).const_mul (2:ℝ)
  unfold exterior extCube
  rw [← integral_const_mul (2:ℝ),← integral_sub h₁ h₃,
    ← integral_const_mul (1-t^2),← integral_sub h₁ h₂]
  apply setIntegral_mono_on ((h₁.sub h₃).const_mul _) (h₁.sub h₂) measurableSet_Ioi
  intro s hs
  dsimp only [Pi.sub_apply]
  rw [← sub_mul,← sub_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (K_core_convex ht ht' hs) (pow_nonneg (pot_nonneg _ _) _)

lemma pressure_corrected {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ray u R e t-1 ≤ R/Real.pi * (ballK t 1-1) -
      (1-t^2)*(1-R/Real.pi-2*(R/Real.pi)*extCube (ray u R e)) := by
  have hd := mul_le_mul_of_nonneg_left (exterior_core_diff hu hc he ht ht')
    (div_pos hc.1 Real.pi_pos).le
  have heq := contact_eq hu hc he
  have heq' := congrArg (fun z => t^2*z) heq
  linarith only [hd,heq,heq',(model_all hu hc he ht).2]

lemma pressure_quad :
    (∫ t in Ioc (0:ℝ) 1, t^2*(1-t^2)) = 2/15 := by
  have hi (n : ℕ) : IntegrableOn (fun t : ℝ => t^n) (Ioc (0:ℝ) 1) :=
    (show Continuous (fun t : ℝ => t^n) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hh (t : ℝ) : t^2*(1-t^2) = t^2-t^4 := by ring
  simp_rw [hh]
  rw [integral_sub (hi 2) (hi 4),square_mass zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  norm_num

lemma pressure_mass_id {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    radialLoad (ray u R e)/24 =
      ∫ t in Ioc (0:ℝ) 1, t^2*pressureRay (ray u R e) t := by
  obtain ⟨hi,hp⟩ := pressure_ray_mass hu hc.1 he
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb
  have hz : (∫ t in Ioi (1:ℝ), t^2*pressureRay (ray u R e) t) = 0 := by
    rw [setIntegral_congr_fun (g:=fun _ => (0:ℝ)) measurableSet_Ioi,integral_zero]
    intro s hs
    simp only [pressureRay,max_eq_right (sub_nonpos.mpr (ray_belowD hc he hs).le),mul_zero]
  rw [load_eq hu hc he,← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one),
    setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Ioi_subset_Ioi zero_le_one)),hz,add_zero] at hp
  apply mul_left_cancel₀ (shellFactor_pos hc.1).ne'
  linarith only [hp]

theorem pressure_constraint {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    21+15*extFourth (ray u R e) ≤ 36*(R/Real.pi)+32*(R/Real.pi)*extCube (ray u R e) := by
  let F := ray u R e
  let a := R/Real.pi
  let D := 1-a-2*a*extCube F
  have h₁ := pressure_kernel_int.const_mul a
  have hi : IntegrableOn (fun t : ℝ => t^2*(1-t^2)) (Ioc 0 1) :=
    (show Continuous (fun t : ℝ => t^2*(1-t^2)) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₂ := hi.mul_const D
  have hb : radialLoad F/24 ≤ a*(1/6) - (2/15)*D := by
    rw [show radialLoad F/24 = _ from pressure_mass_id hu hc he,
      ← pressure_kernel_mass,← pressure_quad,← integral_const_mul a,
      ← integral_mul_const D,← integral_sub h₁ h₂]
    apply setIntegral_mono_on ((pressure_ray_mass hu hc.1 he).1.mono_set Ioc_subset_Ioi_self)
      (h₁.sub h₂) measurableSet_Ioc
    intro t ht
    rw [pressureRay,max_eq_left (sub_nonneg.mpr (core_pressure_nonneg hc he ht.1 ht.2))]
    apply le_trans (mul_le_mul_of_nonneg_left (pressure_corrected hu hc he ht.1 ht.2)
      (sq_nonneg t))
    dsimp only [Pi.sub_apply,D,a,F]
    exact le_of_eq (by ring)
  unfold radialLoad at hb
  dsimp only [F,a,D] at hb
  unfold extFourth
  linarith only [hb]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

lemma young_pressure_scalar (a z : ℝ) :
    32*a*z^3 ≤ 15*z^4+5*(8*a/5)^4 := by
  let b := 8*a/5
  have hq : 0 ≤ 3*z^2+2*z*b+b^2 := by nlinarith [sq_nonneg (z+b),sq_nonneg z]
  have hr := mul_nonneg (sq_nonneg (z-b)) hq
  dsimp only [b] at hr
  linarith only [hr]

lemma young_pressure_point (a y : ℝ) {s : ℝ} (hs : 0 < s) :
    32*a*y^3 ≤ 15*(s^2*y^4) + 5*(8*a/5)^4*s^(-6:ℝ) := by
  rw [Real.rpow_neg hs.le,show (6:ℝ) = ↑(6:ℕ) by norm_num,Real.rpow_natCast]
  apply le_of_mul_le_mul_right _ (pow_pos hs 6)
  rw [add_mul,mul_assoc (5*(8*a/5)^4),inv_mul_cancel₀ (by positivity)]
  linarith only [young_pressure_scalar a (s^2*y)]

lemma tail_neg6 : (∫ s in Ioi (1:ℝ), s^(-6:ℝ)) = 1/5 := by
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-6:ℝ) < -1) zero_lt_one]
  norm_num

theorem extCube_young {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) (a : ℝ) :
    32*a*extCube (ray u R e) ≤ 15*extFourth (ray u R e) + (8*a/5)^4 := by
  have h₁ := (extCube_int hu hc he).const_mul (32*a)
  have h₂ := (exterior_energy hu hc he).1.const_mul (15:ℝ)
  have h₃ := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-6:ℝ) < -1)
    zero_lt_one).const_mul (5*(8*a/5)^4)
  have hb := setIntegral_mono_on h₁ (h₂.add h₃) measurableSet_Ioi
    (fun s hs => young_pressure_point a _ (zero_lt_one.trans hs))
  simp only [Pi.add_apply,integral_add h₂ h₃,integral_const_mul,tail_neg6] at hb
  unfold extCube extFourth
  linarith only [hb]

theorem radius_quartic {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R) :
    21 ≤ 36*(R/Real.pi)+(8*(R/Real.pi)/5)^4 := by
  obtain ⟨e,he⟩ := unit_exists
  linarith only [pressure_constraint hu hc he,extCube_young hu hc he (R/Real.pi)]

theorem radius_lower_strong {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R) :
    353/625 < R/Real.pi := by
  by_contra! hle
  have hp := div_pos hc.1 Real.pi_pos
  have hq : 8*(R/Real.pi)/5 ≤ 8*(353/625)/5 := by linarith
  have h₄ := pow_le_pow_left₀ (by positivity) hq 4
  linarith only [hle,h₄,radius_quartic hu hc]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

def hardPow (n : ℕ) (s : ℝ) : ℝ := if s ≤ 1 then 1 else (s^n)⁻¹
abbrev hump := hardPow 6

lemma hardPow_core (n : ℕ) {s : ℝ} (hs : s ≤ 1) : hardPow n s = 1 := ite_eq_left hs
lemma hardPow_outer (n : ℕ) {s : ℝ} (hs : 1 < s) : hardPow n s = (s^n)⁻¹ := ite_eq_right (not_le.mpr hs)

lemma hardPow_nonneg (n : ℕ) (s : ℝ) : 0 ≤ hardPow n s := by
  rcases le_or_gt s 1 with h|h
  · rw [hardPow_core _ h]; exact zero_le_one
  · have hp := zero_lt_one.trans h
    rw [hardPow_outer _ h]
    positivity

lemma hardPow_le_one (n : ℕ) (s : ℝ) : hardPow n s ≤ 1 := by
  rcases le_or_gt s 1 with h|h
  · exact (hardPow_core _ h).le
  · rw [hardPow_outer _ h,inv_le_one₀ (pow_pos (zero_lt_one.trans h) _)]
    exact one_le_pow₀ h.le

lemma hardPow_meas (n : ℕ) : Measurable (hardPow n) := by
  unfold hardPow
  exact Measurable.ite measurableSet_Iic measurable_const (measurable_id.pow_const n).inv

lemma invPow_tail (n : ℕ) (hn : 1 < n) {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun s : ℝ => (s^n)⁻¹) (Ioi m) ∧
      (∫ s in Ioi m, (s^n)⁻¹) = (m^(n-1))⁻¹/((n:ℝ)-1) := by
  have he : -(n:ℝ) < -1 := neg_lt_neg (by exact_mod_cast hn)
  have hfun : EqOn (fun s : ℝ => s^(-(n:ℝ))) (fun s => (s^n)⁻¹) (Ioi m) := by
    intro s hs
    simp only [Real.rpow_neg (hm.trans hs).le,Real.rpow_natCast]
  refine ⟨(integrableOn_congr_fun hfun measurableSet_Ioi).mp
    (integrableOn_Ioi_rpow_of_lt he hm),?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hfun,integral_Ioi_rpow_of_lt he hm,
    show -(n:ℝ)+1 = -((n-1:ℕ):ℝ) by
      rw [Nat.cast_sub hn.le,Nat.cast_one]; ring,
    Real.rpow_neg hm.le,Real.rpow_natCast,Nat.cast_sub hn.le,Nat.cast_one,neg_div_neg_eq]

lemma hardPow_moment (n : ℕ) (hn : 1 < n) :
    IntegrableOn (fun s => s^2 * hardPow (n+2) s) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), s^2 * hardPow (n+2) s) = 1/3 + 1/((n:ℝ)-1) := by
  have h₁ : EqOn (fun s : ℝ => s^2 * hardPow (n+2) s) (fun s => s^2) (Ioc 0 1) := by
    intro s hs
    simp only [hardPow_core _ hs.2,mul_one]
  have h₂ : EqOn (fun s : ℝ => s^2 * hardPow (n+2) s) (fun s => (s^n)⁻¹) (Ioi 1) := by
    intro s hs
    have hp := zero_lt_one.trans (mem_Ioi.mp hs)
    dsimp only
    rw [hardPow_outer _ hs,pow_add]
    field_simp
  have hi : IntegrableOn (fun s : ℝ => s^2) (Ioc 0 1) :=
    (show Continuous (fun s : ℝ => s^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hu := (integrableOn_congr_fun h₁ measurableSet_Ioc).mpr hi
  have hv := (integrableOn_congr_fun h₂ measurableSet_Ioi).mpr (invPow_tail n hn zero_lt_one).1
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one),
    setIntegral_union hd measurableSet_Ioi hu hv,setIntegral_congr_fun measurableSet_Ioc h₁,
    setIntegral_congr_fun measurableSet_Ioi h₂,square_mass zero_le_one,
    (invPow_tail n hn zero_lt_one).2]
  exact ⟨hu.union hv,by simp⟩

lemma hump_moment {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) :
    IntegrableOn (fun t => t^3 * hump t * hump (t*z)) (Ioi (0:ℝ)) ∧
      (∫ t in Ioi (0:ℝ), t^3 * hump t * hump (t*z)) = 3/4-3*z^2/8 := by
  have hp := hz.1
  have hu : 1 ≤ z⁻¹ := one_le_inv₀ hp |>.mpr hz.2
  have h₁ : EqOn (fun t : ℝ => t^3 * hump t * hump (t*z)) (fun t => t^3) (Ioc 0 1) := by
    intro t ht
    have hm := (mul_le_of_le_one_right ht.1.le hz.2).trans ht.2
    simp only [hump,hardPow_core _ ht.2,hardPow_core _ hm,mul_one]
  have h₂ : EqOn (fun t : ℝ => t^3 * hump t * hump (t*z)) (fun t => (t^3)⁻¹)
      (Ioc 1 (z⁻¹)) := by
    intro t ht
    have ht' := zero_lt_one.trans ht.1
    have hm : t*z ≤ 1 := (mul_le_mul_of_nonneg_right ht.2 hp.le).trans_eq (inv_mul_cancel₀ hp.ne')
    dsimp only [hump]
    rw [hardPow_outer _ ht.1,hardPow_core _ hm]
    field_simp
  have h₃ : EqOn (fun t : ℝ => t^3 * hump t * hump (t*z))
      (fun t => (z^6)⁻¹ * (t^9)⁻¹) (Ioi (z⁻¹)) := by
    intro t ht
    have h1 := hu.trans_lt (mem_Ioi.mp ht)
    have ht' := zero_lt_one.trans h1
    have hm : 1 < t*z := (inv_lt_iff_one_lt_mul₀ hp).mp ht
    dsimp only [hump]
    rw [hardPow_outer _ h1,hardPow_outer _ hm,mul_pow]
    field_simp
  have hi : IntegrableOn (fun t : ℝ => t^3) (Ioc 0 1) :=
    (show Continuous (fun t : ℝ => t^3) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hk := invPow_tail 3 (by decide) zero_lt_one
  have hm := invPow_tail 3 (by decide) (inv_pos.mpr hp)
  have hj := invPow_tail 9 (by decide) (inv_pos.mpr hp)
  have ha := (integrableOn_congr_fun h₁ measurableSet_Ioc).mpr hi
  have hb := (integrableOn_congr_fun h₂ measurableSet_Ioc).mpr (hk.1.mono_set Ioc_subset_Ioi_self)
  have hc := (integrableOn_congr_fun h₃ measurableSet_Ioi).mpr (hj.1.const_mul _)
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  have hd' : Disjoint (Ioc 1 (z⁻¹)) (Ioi (z⁻¹)) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  have he := hb.union hc
  rw [Ioc_union_Ioi_eq_Ioi hu] at he
  have h3 := hk.2
  rw [← Ioc_union_Ioi_eq_Ioi hu,setIntegral_union hd' measurableSet_Ioi
    (hk.1.mono_set Ioc_subset_Ioi_self) hm.1,hm.2] at h3
  have hv := ha.union he
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hv
  refine ⟨hv,?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one),
    setIntegral_union hd measurableSet_Ioi ha he,← Ioc_union_Ioi_eq_Ioi hu,
    setIntegral_union hd' measurableSet_Ioi hb hc,setIntegral_congr_fun measurableSet_Ioc h₁,
    setIntegral_congr_fun measurableSet_Ioc h₂,setIntegral_congr_fun measurableSet_Ioi h₃,
    integral_const_mul,hj.2,← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  norm_num at h3 ⊢
  rw [show (z^6)⁻¹ * (z^8/8) = z^2/8 by field_simp]
  linarith only [h3]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

def ratioContrib (p : ℝ × ℝ) :=
  K 1 p.2 * (p.1^3 * hump p.1 * hump (p.1*p.2))

def apex (s : ℝ) := K 1 s * (3/4-3*s^2/8)

lemma apex_point {s : ℝ} (hs : 0 < s) :
    apex s = (3/8)*K 1 s + (3/4)*(s^2*(ballK s 1-1)) := by
  rw [apex,pressure_kernel hs]
  by_cases h : s=1
  · subst s; norm_num [db,K]
  rw [K_logdiff zero_lt_one hs.le h,← Real.log_neg_eq_log (s-1),neg_sub,add_comm s 1,db]
  ring

lemma apex_integral :
    IntegrableOn apex (Ioc 0 1) ∧ (∫ s in Ioc (0:ℝ) 1, apex s) = 1/2 := by
  have h₁ := (K_Ioc_int zero_lt_one (le_refl (0:ℝ)) zero_le_one).const_mul (3/8:ℝ)
  have h₂ := pressure_kernel_int.const_mul (3/4:ℝ)
  have heq : EqOn apex (fun s => (3/8)*K 1 s + (3/4)*(s^2*(ballK s 1-1)))
      (Ioc 0 1) := fun s hs => apex_point hs.1
  refine ⟨(integrableOn_congr_fun heq measurableSet_Ioc).mpr (h₁.add h₂),?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc heq,integral_add h₁ h₂,integral_const_mul,
    integral_const_mul,K_ball_set zero_lt_one le_rfl zero_le_one,
    ballK_diag,ballK_zero,pressure_kernel_mass]
  norm_num

lemma ratioContrib_inner {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    IntegrableOn (fun t => ratioContrib (t,s)) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), ratioContrib (t,s)) = apex s := by
  refine ⟨(hump_moment hs).1.const_mul (K 1 s),?_⟩
  simp only [ratioContrib,integral_const_mul,(hump_moment hs).2,apex]

lemma ratioContrib_nonneg {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    0 ≤ ratioContrib (t,s) := mul_nonneg (K_nonneg072 zero_lt_one hs.le)
      (mul_nonneg (mul_nonneg (pow_nonneg ht.le _) (hardPow_nonneg _ _)) (hardPow_nonneg _ _))

abbrev upperM := (volume : Measure ℝ).restrict (Ioi 0)
abbrev unitM := (volume : Measure ℝ).restrict (Ioc 0 1)

lemma ratioContrib_integrable : Integrable ratioContrib (upperM.prod unitM) := by
  have hM : Measurable hump := hardPow_meas 6
  have hm : Measurable ratioContrib := by
    unfold ratioContrib K
    fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (ratioContrib_inner hs).1
  · apply apex_integral.1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [← (ratioContrib_inner hs).2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (Real.norm_of_nonneg (ratioContrib_nonneg hs.1 ht)).symm

lemma ratioContrib_integral :
    (∫ p, ratioContrib p ∂upperM.prod unitM) = 1/2 := by
  rw [integral_prod_symm _ ratioContrib_integrable,← apex_integral.2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (ratioContrib_inner hs).2

def pairEnergy (p : ℝ × ℝ) := p.1^2 * hump p.1 * (K p.1 p.2 * hump p.2)
def triangular (p : ℝ × ℝ) :=
  (Iic p.1).indicator (fun s => pairEnergy (p.1,s)) p.2

lemma pairEnergy_symm (s t : ℝ) : pairEnergy (s,t) = pairEnergy (t,s) := by
  simp only [pairEnergy,K,add_comm t s,abs_sub_comm t s]
  by_cases hs : s=0
  · simp [hs]
  by_cases ht : t=0
  · simp [ht]
  field_simp

lemma pairEnergy_split :
    pairEnergy = triangular + triangular ∘ Prod.swap := by
  funext p
  obtain ⟨x,y⟩ := p
  simp only [Pi.add_apply,Function.comp_apply,Prod.swap_prod_mk,triangular]
  rcases lt_trichotomy x y with h|h|h
  · rw [indicator_of_notMem (show y ∉ Iic x from not_le_of_gt h),
      indicator_of_mem (show x ∈ Iic y from h.le),zero_add,pairEnergy_symm]
  · subst y
    simp [pairEnergy,K]
  · rw [indicator_of_mem (show y ∈ Iic x from h.le),
      indicator_of_notMem (show x ∉ Iic y from not_le_of_gt h),add_zero]

lemma triangular_transform {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioi (0:ℝ), triangular (t,s)) = ∫ z in Ioc (0:ℝ) 1, ratioContrib (t,z) := by
  change (∫ s in Ioi (0:ℝ), (Iic t).indicator (fun s => pairEnergy (t,s)) s) = _
  rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le ht.le,← intervalIntegral.integral_of_le zero_le_one]
  have he := intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
    (fun s => pairEnergy (t,s)) ht.ne'
  rw [mul_zero,mul_one,smul_eq_mul] at he
  have hh (z : ℝ) : ratioContrib (t,z) = t*pairEnergy (t,t*z) := by
    simp only [ratioContrib,pairEnergy]
    rw [K_scale072 ht,mul_div_cancel_left₀ z ht.ne']
    ring
  simp_rw [hh]
  rw [intervalIntegral.integral_const_mul,he,mul_inv_cancel_left₀ ht.ne']

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

lemma pairEnergy_nonneg {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    0 ≤ pairEnergy (t,s) :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (hardPow_nonneg _ _))
    (mul_nonneg (K_nonneg072 ht hs.le) (hardPow_nonneg _ _))

lemma pairEnergy_meas : Measurable pairEnergy := by
  have hM : Measurable hump := hardPow_meas 6
  unfold pairEnergy K
  fun_prop

lemma triangular_meas : Measurable triangular := by
  have he : triangular = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator pairEnergy := by
    ext p
    simp only [triangular,indicator,mem_Iic,mem_ofPred_eq,Prod.mk.eta]
  rw [he]
  exact pairEnergy_meas.indicator (measurableSet_le measurable_snd measurable_fst)

lemma triangular_nonneg {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    0 ≤ triangular (t,s) := by
  by_cases h : s ≤ t
  · simpa only [triangular,indicator_of_mem (show s ∈ Iic t from h)] using
      pairEnergy_nonneg ht hs
  · simp [triangular,h]

lemma triangular_row_int {t : ℝ} (ht : 0 < t) :
    Integrable (fun s => triangular (t,s)) upperM := by
  change Integrable ((Iic t).indicator (fun s => pairEnergy (t,s)))
    (volume.restrict (Ioi (0:ℝ)))
  rw [integrable_indicator_iff measurableSet_Iic,IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic]
  apply ((K_Ioc_int ht le_rfl ht.le).const_mul (t^2 * hump t)).mono'
    ((pairEnergy_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  dsimp only [Function.comp_apply,id_eq]
  rw [Real.norm_eq_abs,abs_of_nonneg (pairEnergy_nonneg ht hs.1)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (K_nonneg072 ht hs.1.le) (hardPow_le_one _ _))
    (mul_nonneg (sq_nonneg _) (hardPow_nonneg _ _))

lemma triangular_integrable : Integrable triangular (upperM.prod upperM) := by
  apply (integrable_prod_iff triangular_meas.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact triangular_row_int ht
  · apply ratioContrib_integrable.integral_prod_left.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← triangular_transform ht]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (Real.norm_of_nonneg (triangular_nonneg ht hs)).symm

lemma triangular_integral : (∫ p, triangular p ∂upperM.prod upperM) = 1/2 := by
  rw [integral_prod _ triangular_integrable,← ratioContrib_integral,
    integral_prod _ ratioContrib_integrable]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact triangular_transform ht

lemma pairEnergy_integrable : Integrable pairEnergy (upperM.prod upperM) := by
  rw [pairEnergy_split]
  exact triangular_integrable.add triangular_integrable.swap

lemma pairEnergy_total : (∫ p, pairEnergy p ∂upperM.prod upperM) = 1 := by
  simp only [pairEnergy_split,Pi.add_apply]
  rw [integral_add triangular_integrable triangular_integrable.swap]
  simp only [Function.comp_apply,integral_prod_swap,triangular_integral]
  norm_num

theorem hump_pair_integral :
    (∫ t in Ioi (0:ℝ), t^2*hump t*(∫ s in Ioi (0:ℝ), K t s * hump s)) = 1 := by
  rw [← pairEnergy_total,integral_prod _ pairEnergy_integrable]
  simp only [pairEnergy,integral_const_mul,upperM]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000 HalfspacePolarization PolarizationOrbit
noncomputable section

def humpTrial (R : ℝ) (x : X) := hardPow 4 (‖x‖/R)

lemma hump_power {n m : ℕ} (x : ℝ) : (hardPow n x)^m = hardPow (n*m) x := by
  rcases le_or_gt x 1 with h|h
  · rw [hardPow_core _ h,hardPow_core _ h,one_pow]
  · rw [hardPow_outer _ h,hardPow_outer _ h,inv_pow,pow_mul]

lemma humpTrial_sq (R : ℝ) (x : X) : (humpTrial R x)^2 = hardPow 8 (‖x‖/R) := by
  rw [humpTrial,hump_power]

lemma humpTrial_density (R : ℝ) (x : X) :
    |humpTrial R x| ^ ((3:ℝ)/2) = hump (‖x‖/R) := by
  have h4 : humpTrial R x = (hardPow 2 (‖x‖/R))^2 := (hump_power (n:=2) (m:=2) (‖x‖/R)).symm
  rw [h4,abs_of_nonneg (sq_nonneg _),← Real.rpow_two,
    ← Real.rpow_mul (hardPow_nonneg _ _),show (2:ℝ)*(3/2) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast,hump_power]

lemma humpTrial_scale {R : ℝ} (hR : 0 < R) (n : ℕ) (x : X) :
    hardPow n (‖R • x‖/R) = hardPow n ‖x‖ := by
  rw [norm_smul,Real.norm_of_nonneg hR.le,mul_div_cancel_left₀ _ hR.ne']

lemma hardPow_space {R : ℝ} (hR : 0 < R) (n : ℕ) (hn : 1 < n) :
    Integrable (fun x : X => hardPow (n+2) (‖x‖/R)) volume := by
  rw [← integrable_comp_smul_iff _ _ hR.ne']
  simp_rw [humpTrial_scale hR]
  rw [integrable_fun_norm_addHaar volume]
  simpa only [X,finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul] using!
    (hardPow_moment n hn).1

lemma humpTrial_lp {R : ℝ} (hR : 0 < R) : MemLp (humpTrial R) 2 volume := by
  have hm : Measurable (humpTrial R) := (hardPow_meas 4).comp (by fun_prop)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simp_rw [humpTrial_sq]
  exact hardPow_space hR 6 (by decide)

lemma humpTrial_mass {R : ℝ} (hR : 0 < R) : A (humpTrial R) = shellFactor R * (8/15) := by
  unfold A
  simp_rw [sq_abs,humpTrial_sq]
  rw [(scale_radial_int hR (F:=hardPow 8) (hardPow_space hR 6 (by decide))
    (humpTrial_scale hR 8)).2]
  have hv := (hardPow_moment 6 (by decide)).2
  norm_num at hv
  rw [hv]

lemma humpTrial_row_int {R : ℝ} (hR : 0 < R) (x : X) :
    Integrable (fun y => k (x-y) * hump (‖y‖/R)) volume := by
  have hk : Measurable k := rieszKernel_measurable 3 1
  have hm : Measurable hump := hardPow_meas 6
  have hi : Integrable (fun y : X => hump (‖y‖/R)) volume := hardPow_space hR 4 (by decide)
  apply ((nearK_int.comp_sub_left x).add (hi.const_mul ck)).mono'
    ((by fun_prop : Measurable (fun y => k (x-y) * hump (‖y‖/R))).aestronglyMeasurable)
  refine Eventually.of_forall fun y => ?_
  have hn : 0 ≤ hump (‖y‖/R) := hardPow_nonneg _ _
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (k_nonneg _) hn)]
  rcases lt_or_ge ‖x-y‖ 1 with hl|hl
  · rw [nearK,indicator_of_mem (show x-y ∈ Metric.ball 0 1 by simpa [Metric.mem_ball] using hl)]
    exact le_add_of_le_of_nonneg
      (mul_le_of_le_one_right (k_nonneg _) (hardPow_le_one _ _)) (mul_nonneg ck_pos.le hn)
  · have hle := k_far_bound zero_lt_one hl
    rw [one_pow,div_one] at hle
    exact le_add_of_nonneg_of_le (nearK_nonneg _) (mul_le_mul_of_nonneg_right hle hn)

lemma humpTrial_radial (R : ℝ) (x y : X) (he : ‖x‖ = ‖y‖) :
    pot (humpTrial R) x = pot (humpTrial R) y := by
  by_cases hxy : x=y
  · exact congrArg _ hxy
  obtain ⟨n,_,hs⟩ := BallRadial.exists_reflection_of_same_center_norm (a := 0)
    hxy (by simpa using he)
  rw [inner_zero_right] at hs
  have hnorm (z : X) : ‖reflection n 0 z‖ = ‖z‖ := by
    simpa only [reflection,zero_smul,sub_zero,map_zero,add_zero] using reflection_sub_norm n 0 z 0
  let f : X → ℝ := fun z => k (y-z) * |humpTrial R z|^((3:ℝ)/2)
  change (∫ z, k (x-z) * |humpTrial R z|^((3:ℝ)/2) ∂lebesgue 3) = ∫ z, f z ∂lebesgue 3
  rw [← (reflection_measurePreserving n 0).integral_comp (reflection_measurableEmbedding n 0) f]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only [f]
  rw [← hs,kernel_simplify,kernel_simplify,reflection_sub_norm,humpTrial_density,
    humpTrial_density,hnorm]

lemma humpTrial_field {R : ℝ} (hR : 0 < R) {x : X} (hx : x ≠ 0) :
    pot (humpTrial R) (R • x) =
      R/Real.pi * ∫ s in Ioi (0:ℝ), K ‖x‖ s * hump s := by
  have hs : Measurable (fun r : ℝ => hump (r/R)) := (hardPow_meas 6).comp (by fun_prop)
  have ht := norm_pos_iff.mpr hx
  have hnorm : ‖R • x‖ = ‖(R*‖x‖) • pole‖ := by
    rw [norm_smul,norm_smul,norm_mul,pole_norm,Real.norm_of_nonneg ht.le,mul_one]
  obtain ⟨_,hh⟩ := normalized_polar hs hR ht (humpTrial_row_int hR _)
  rw [humpTrial_radial R _ _ hnorm]
  unfold pot
  simp_rw [humpTrial_density]
  simpa only [mul_div_cancel_left₀ _ hR.ne'] using hh

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

theorem humpTrial_energy {R : ℝ} (hR : 0 < R) :
    D (humpTrial R) = shellFactor R * (R/Real.pi) := by
  let F := fun t : ℝ => (R/Real.pi * ∫ s in Ioi (0:ℝ), K t s * hump s) * hump t
  let f := fun x : X => pot (humpTrial R) x * hump (‖x‖/R)
  have he : (fun x : X => f (R • x)) =ᵐ[volume] (fun x => F ‖x‖) := by
    filter_upwards [(volume : Measure X).ae_ne 0] with x hx
    dsimp only [f,F]
    rw [humpTrial_field hR hx]
    exact congrArg (fun u => _ * u) (humpTrial_scale hR 6 x)
  have hi : (∫ t in Ioi (0:ℝ), t^2 * F t) = R/Real.pi := by
    have he' (t : ℝ) : t^2*F t =
        R/Real.pi * (t^2*hump t*(∫ s in Ioi (0:ℝ), K t s * hump s)) := by
      unfold F
      ring
    simp_rw [he']
    rw [integral_const_mul,hump_pair_integral,mul_one]
  have hp := Measure.integral_comp_smul volume f R
  rw [integral_congr_ae he,integral_fun_norm_addHaar volume F] at hp
  simp only [X,finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat,abs_of_pos (by positivity : 0 < (R^3)⁻¹),hi] at hp
  have hp' := congrArg (fun z => R^3*z) hp
  rw [mul_inv_cancel_left₀ (by positivity)] at hp'
  unfold D
  simp_rw [humpTrial_density]
  change (∫ x, f x) = _
  unfold shellFactor
  linarith only [hp']

def humpR : ℝ := 3*Real.pi/5
lemma humpR_pos : 0 < humpR := by unfold humpR; positivity
lemma humpR_ratio : humpR/Real.pi = 3/5 := by
  have h := Real.pi_pos
  unfold humpR
  field_simp

theorem humpTrial_feasible : feasible (humpTrial humpR) := by
  refine ⟨humpTrial_lp humpR_pos,?_,?_,?_⟩
  · refine Eventually.of_forall fun x => ?_
    unfold humpTrial
    rw [abs_of_nonneg (hardPow_nonneg _ _)]
    exact hardPow_le_one _ _
  · intro he
    have hz : A (humpTrial humpR) = 0 := by
      unfold A
      rw [integral_congr_ae (g:=fun _ => (0:ℝ)) _,integral_zero]
      filter_upwards [he] with x hx
      simp only [hx,abs_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    rw [humpTrial_mass humpR_pos] at hz
    linarith [shellFactor_pos humpR_pos]
  · rw [humpTrial_mass humpR_pos,humpTrial_energy humpR_pos,humpR_ratio]
    ring

theorem cap_hump_comparison {u : X → ℝ} (hu : cap u) :
    A u ≤ shellFactor humpR * (8/15) := by
  have h := hu.1.2 _ humpTrial_feasible
  rw [cap_D_eq hu,humpTrial_mass humpR_pos,humpTrial_energy humpR_pos,humpR_ratio] at h
  linarith only [h]

theorem load_scaled_strong {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    radialLoad (ray u R e) * (R/Real.pi)^3 ≤ 216/625 := by
  have hs := cap_hump_comparison hu
  rw [load_eq hu hc he] at hs
  have hp := Real.pi_pos
  have hv : 0 < 3 * (volume : Measure X).real (Metric.ball 0 1) := by
    simpa [shellFactor] using shellFactor_pos (R:=1) zero_lt_one
  have hb : radialLoad (ray u R e) * R^3 ≤ (8/5)*humpR^3 := by
    apply le_of_mul_le_mul_left _ hv
    unfold shellFactor at hs
    linarith only [hs]
  rw [div_pow,← mul_div_assoc]
  apply (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ Real.pi^3)).trans_eq
  rw [mul_div_assoc,← div_pow,humpR_ratio]
  norm_num

theorem load_strong {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    radialLoad (ray u R e) ≤ 48/25 := by
  have h₁ := pow_le_pow_left₀ (by norm_num) (radius_lower_strong hu hc).le 3
  have h₂ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans (load_ge_one (ray u R e)))
  linarith only [h₂,load_scaled_strong hu hc he]

theorem ext_strong {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    extFourth (ray u R e) ≤ 23/75 := by
  have h := load_strong hu hc he
  unfold radialLoad at h
  unfold extFourth
  linarith only [h]

theorem radius_upper_hump {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R) :
    R/Real.pi < 351/500 := by
  obtain ⟨e,he⟩ := unit_exists
  have hp := div_pos hc.1 Real.pi_pos
  have h₃ := (le_mul_of_one_le_left (pow_nonneg hp.le 3)
    (load_ge_one (ray u R e))).trans (load_scaled_strong hu hc he)
  by_contra! hg
  linarith only [h₃,pow_le_pow_left₀ (by norm_num) hg 3]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def dualZ (s : ℝ) := 1-2/(s+1)
def dualP (x : ℝ) := 2*x*((Real.log x)^4 - 4*(Real.log x)^3 +
  12*(Real.log x)^2 - 24*Real.log x + 24)
def dualH (s : ℝ) := dualP (dualZ s)
def dualCost (s : ℝ) := 4/(s+1)^2 * (Real.log (dualZ s))^4

lemma dualZ_eq {s : ℝ} (hs : 1 < s) : dualZ s = (s-1)/(s+1) := by
  have hp := zero_lt_one.trans hs
  unfold dualZ
  field_simp
  ring

lemma dualZ_pos {s : ℝ} (hs : 1 < s) : 0 < dualZ s := by
  have hp := zero_lt_one.trans hs
  rw [dualZ_eq hs]
  exact div_pos (sub_pos.mpr hs) (by positivity)

lemma dualZ_le {s : ℝ} (hs : 1 < s) : dualZ s ≤ 1 := by
  have hp := zero_lt_one.trans hs
  exact sub_le_self _ (by positivity : 0 ≤ 2/(s+1))

lemma dualH_nonneg {s : ℝ} (hs : 1 < s) : 0 ≤ dualH s := by
  have hx := dualZ_pos hs
  have hn := Real.log_nonpos hx.le (dualZ_le hs)
  unfold dualH dualP
  apply mul_nonneg (by positivity)
  have hc : (Real.log (dualZ s))^3 ≤ 0 := by
    rw [pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn
  linarith only [hc,hn,sq_nonneg (Real.log (dualZ s)),show 0 ≤ (Real.log (dualZ s))^4 by positivity]

lemma dualCost_nonneg (s : ℝ) : 0 ≤ dualCost s := by unfold dualCost; positivity

lemma dualP_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt dualP (2*(Real.log x)^4) x := by
  have hl := Real.hasDerivAt_log hx.ne'
  have h₁ := (hl.pow 4).sub ((hl.pow 3).const_mul 4)
  have h₂ := (h₁.add ((hl.pow 2).const_mul 12)).sub (hl.const_mul 24)
  have hd := ((hasDerivAt_id' x).const_mul 2).mul (h₂.add_const 24)
  convert hd using 1
  · rfl
  · norm_num [Pi.add_apply,Pi.sub_apply]
    field_simp
    ring

lemma dualZ_deriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt dualZ (2/(s+1)^2) s := by
  have hp := zero_lt_one.trans hs
  have hd := (((hasDerivAt_const s (2:ℝ)).div ((hasDerivAt_id' s).add_const 1)
    (by positivity)).const_sub 1)
  convert hd using 1
  · rfl
  · ring

lemma dualH_deriv {s : ℝ} (hs : 1 < s) : HasDerivAt dualH (dualCost s) s := by
  convert (dualP_deriv (dualZ_pos hs)).comp s (dualZ_deriv hs) using 1
  · rfl
  · unfold dualCost
    ring

lemma dualH_limit : Tendsto dualH atTop (𝓝 48) := by
  have h : Tendsto dualZ atTop (𝓝 1) := by
    have hi : Tendsto (fun s : ℝ => 2/(s+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
    simpa only [sub_zero] using! hi.const_sub (1:ℝ)
  have hp := (dualP_deriv (x:=1) zero_lt_one).continuousAt.tendsto.comp h
  have h1 : dualP 1 = 48 := by norm_num [dualP]
  rw [h1] at hp
  exact hp

lemma dualCost_tail {b : ℝ} (hb : 1 < b) :
    IntegrableOn dualCost (Ioi b) ∧ (∫ s in Ioi b, dualCost s) ≤ 48 := by
  have hd : ∀ s ∈ Ici b, HasDerivAt dualH (dualCost s) s :=
    fun _ hs => dualH_deriv (hb.trans_le hs)
  have hp : ∀ s ∈ Ioi b, 0 ≤ dualCost s := fun _ _ => dualCost_nonneg _
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp dualH_limit,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp dualH_limit]
  exact sub_le_self _ (dualH_nonneg hb)

lemma dualCost_point {s : ℝ} (hs : 1 < s) :
    (K 1 s)^4/(s^6) ≤ dualCost s := by
  have hp := zero_lt_one.trans hs
  have he : K 1 s = s*(-Real.log (dualZ s)) := by
    rw [K,div_one,abs_of_pos (sub_pos.mpr hs),dualZ_eq hs,
       ← Real.log_inv,inv_div]
  rw [he,mul_pow,Even.neg_pow (by norm_num : Even 4),dualCost]
  calc
    _ = 1/s^2 * (Real.log (dualZ s))^4 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by field_simp; nlinarith)
      (by positivity)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

def clipB : ℝ := 41/39
lemma clipB_lt : 1 < clipB := by norm_num [clipB]

lemma log40_bounds : 461/125 ≤ Real.log 40 ∧ Real.log 40 ≤ 3689/1000 := by
  rw [show (40:ℝ) = 2^3*5 by norm_num,Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  norm_num
  constructor
  · linarith only [Real.log_two_gt_d9,Real.log_five_gt_d9]
  · linarith only [Real.log_two_lt_d9,Real.log_five_lt_d9]

lemma dualH_b_lb : 33 ≤ dualH clipB := by
  have he : dualZ clipB = (40:ℝ)⁻¹ := by norm_num [dualZ,clipB]
  rw [dualH,dualP,he,Real.log_inv]
  have h₀ := log40_bounds.1
  have h₂ := pow_le_pow_left₀ (by norm_num) h₀ 2
  have h₃ := pow_le_pow_left₀ (by norm_num) h₀ 3
  have h₄ := pow_le_pow_left₀ (by norm_num) h₀ 4
  linarith only [h₀,h₂,h₃,h₄]

lemma dualCost_b_tail : (∫ s in Ioi clipB, dualCost s) ≤ 15 := by
  have hd : ∀ s ∈ Ici clipB, HasDerivAt dualH (dualCost s) s :=
    fun _ hs => dualH_deriv (clipB_lt.trans_le hs)
  have hp : ∀ s ∈ Ioi clipB, 0 ≤ dualCost s := fun _ _ => dualCost_nonneg _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp dualH_limit]
  linarith only [dualH_b_lb]

lemma clipB_K_lb {s : ℝ} (hs : s ∈ Ioc 1 clipB) : 7/2*s^2 ≤ K 1 s := by
  have hp := zero_lt_one.trans hs.1
  have h₁ := K1_anti hs.1 clipB_lt hs.2
  have h₂ : K 1 clipB = 41/39*Real.log 40 := by
    rw [K,abs_of_pos (sub_pos.mpr clipB_lt)]
    norm_num [clipB]
  rw [h₂] at h₁
  have hsq := pow_le_pow_left₀ hp.le hs.2 2
  unfold clipB at hsq
  linarith only [h₁,hsq,log40_bounds.1]

lemma clipB_local_cost : ballK 1 clipB - 1 - (21/8)*((clipB^3-1)/3) ≤ 13/125 := by
  rw [ballK_log zero_lt_one (zero_lt_one.trans clipB_lt).le,
    abs_of_pos (sub_pos.mpr clipB_lt),show (clipB+1)/(clipB-1) = 40 by norm_num [clipB]]
  unfold clipB
  linarith only [log40_bounds.2]

lemma local_dual_point {s : ℝ} (hs : s ∈ Ioc 1 clipB) {y : ℝ} (hy : y ≤ 1) :
    K 1 s*y^3 ≤ (21/8)*(s^2*y^4) + (K 1 s - (21/8)*s^2) := by
  have hq : 0 ≤ 3*y^2+2*y+1 := by nlinarith [sq_nonneg (y+1),sq_nonneg y]
  have hq' : 0 ≤ y^2+y+1 := by nlinarith [sq_nonneg (y+1),sq_nonneg y]
  have h₁ : 0 ≤ 1-y^3 := by linarith only [mul_nonneg (sub_nonneg.mpr hy) hq']
  have h₂ := mul_nonneg (mul_nonneg (sq_nonneg (1-y)) hq) (sq_nonneg s)
  have h₃ := mul_le_mul_of_nonneg_right (clipB_K_lb hs) h₁
  linarith only [h₂,h₃]

lemma tail_dual_point {s : ℝ} (hs : 1 < s) (y : ℝ) :
    K 1 s*y^3 ≤ (21/8)*(s^2*y^4) + (2/343)*dualCost s := by
  have hp := zero_lt_one.trans hs
  have h₁ := young_pressure_point (5*K 1 s/28) y hp
  rw [Real.rpow_neg hp.le,show (6:ℝ)=↑(6:ℕ) by norm_num,Real.rpow_natCast] at h₁
  have h₂ := dualCost_point hs
  rw [div_eq_mul_inv] at h₂
  linarith only [h₁,h₂]

lemma clipB_local_int :
    IntegrableOn (fun s => K 1 s - (21/8)*s^2) (Ioc 1 clipB) ∧
    (∫ s in Ioc 1 clipB, K 1 s - (21/8)*s^2) ≤ 13/125 := by
  have h₁ := K_Ioc_int zero_lt_one zero_le_one clipB_lt.le
  have hi : IntegrableOn (fun s : ℝ => s^2) (Ioc 1 clipB) :=
    (show Continuous (fun s : ℝ => s^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₂ := hi.const_mul (21/8:ℝ)
  refine ⟨h₁.sub h₂,?_⟩
  rw [integral_sub h₁ h₂,K_ball_set zero_lt_one zero_le_one clipB_lt.le,
    ballK_diag,integral_const_mul,square_mass clipB_lt.le,one_pow]
  exact clipB_local_cost

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

theorem clipped_exterior_bound {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    exterior (ray u R e) 1 ≤ (21/8)*extFourth (ray u R e) + 24/125 := by
  let f := ray u R e
  let g := fun s => K 1 s * (f s)^3
  let d := fun s => (21/8)*(s^2*(f s)^4)
  have hg : IntegrableOn g (Ioi 1) := (model_all hu hc he zero_lt_one).1
  have hi : IntegrableOn d (Ioi 1) := (exterior_energy hu hc he).1.const_mul _
  have hg₁ := hg.mono_set (show Ioc 1 clipB ⊆ Ioi 1 from Ioc_subset_Ioi_self)
  have hg₂ := hg.mono_set (Ioi_subset_Ioi clipB_lt.le)
  have hi₁ := hi.mono_set (show Ioc 1 clipB ⊆ Ioi 1 from Ioc_subset_Ioi_self)
  have hi₂ := hi.mono_set (Ioi_subset_Ioi clipB_lt.le)
  have h₁ : (∫ s in Ioc 1 clipB, g s) ≤ (∫ s in Ioc 1 clipB, d s) + 13/125 := by
    have hb := setIntegral_mono_on hg₁ (hi₁.add clipB_local_int.1) measurableSet_Ioc
      (fun s hs => local_dual_point hs ((ray_shape hu hc he).1 s hs.1.le).2)
    simp only [Pi.add_apply,integral_add hi₁ clipB_local_int.1] at hb
    exact hb.trans (add_le_add le_rfl clipB_local_int.2)
  have h₂ : (∫ s in Ioi clipB, g s) ≤ (∫ s in Ioi clipB, d s) + (2/343)*15 := by
    have hj := (dualCost_tail clipB_lt).1.const_mul (2/343:ℝ)
    have hb := setIntegral_mono_on hg₂ (hi₂.add hj) measurableSet_Ioi
      (fun s hs => tail_dual_point (clipB_lt.trans hs) _)
    simp only [Pi.add_apply,integral_add hi₂ hj,integral_const_mul] at hb
    exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left dualCost_b_tail (by norm_num)))
  have hd : Disjoint (Ioc (1:ℝ) clipB) (Ioi clipB) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb
  unfold exterior extFourth
  rw [← integral_const_mul]
  change (∫ s in Ioi 1, g s) ≤ (∫ s in Ioi 1, d s) + 24/125
  rw [← Ioc_union_Ioi_eq_Ioi clipB_lt.le,setIntegral_union hd measurableSet_Ioi hg₁ hg₂,
     setIntegral_union hd measurableSet_Ioi hi₁ hi₂]
  linarith only [h₁,h₂]

lemma radius_master {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R) :
    (R/Real.pi)^2 ≤ (317/1000)*(R/Real.pi)^3 + 189/625 := by
  obtain ⟨e,he⟩ := unit_exists
  have ha := div_pos hc.1 Real.pi_pos
  have heq := congrArg (fun z => (R/Real.pi)^2*z) (contact_eq hu hc he)
  have h₁ := mul_le_mul_of_nonneg_left (clipped_exterior_bound hu hc he) (pow_nonneg ha.le 3)
  have h₂ := load_scaled_strong hu hc he
  unfold radialLoad at h₂
  unfold extFourth at h₁
  linarith only [heq,h₁,h₂]

lemma radius_isolate {a : ℝ} (ha : a < 351/500)
    (hb : a^2 ≤ (317/1000)*a^3 + 189/625) :
    a < 613/1000 := by
  by_contra! h
  have hp : 0 < a := by linarith
  have hq : 0 ≤ (a+613/1000) - (317/1000)*(a^2+a*(613/1000)+(613/1000)^2) := by
    nlinarith only [ha,h,pow_le_pow_left₀ hp.le ha.le 2]
  have h₁ := mul_nonneg (sub_nonneg.mpr h) hq
  linarith only [h₁,hb]

theorem radius_upper_strong {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R) :
    R/Real.pi < 613/1000 :=
  radius_isolate (radius_upper_hump hu hc) (radius_master hu hc)

theorem cap_radius_interval {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R) :
    353/625 < R/Real.pi ∧ R/Real.pi < 613/1000 :=
  ⟨radius_lower_strong hu hc,radius_upper_strong hu hc⟩

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def remoteF (t s : ℝ) :=
  (s^2+t^2)/(2*t^2*s^4)*(ballK t s-s) - 1/(6*s^3) - 1/(2*t^2*s)

lemma remoteF_cont {t : ℝ} (ht : 0 < t) :
    ContinuousOn (remoteF t) (Ioi (0:ℝ)) := by
  intro s hs
  have hs' := mem_Ioi.mp hs
  have h₁ := ballK_cont t
  apply ContinuousAt.continuousWithinAt
  unfold remoteF
  fun_prop (disch:=positivity)

lemma remoteF_deriv {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hn : s ≠ t) :
    HasDerivAt (remoteF t) (t^2*K t s*(s^6)⁻¹) s := by
  have id := hasDerivAt_id' s
  have h₁ := ((id.pow 2).add_const (t^2)).div ((id.pow 4).const_mul (2*t^2)) (by simp only [Pi.pow_apply]; positivity)
  have h₂ := (ballK_deriv ht hs.le hn).sub id
  have h₃ := (hasDerivAt_const s (1:ℝ)).div ((id.pow 3).const_mul 6) (by simp only [Pi.pow_apply]; positivity)
  have h₄ := (hasDerivAt_const s (1:ℝ)).div (id.const_mul (2*t^2)) (by positivity)
  convert (((h₁.mul h₂).sub h₃).sub h₄) using 1
  · rfl
  · norm_num [Pi.sub_apply,Pi.div_apply]
    rw [ballK_log ht hs.le,K]
    field_simp
    ring

lemma remoteF_eq {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    remoteF t s = ((s^2+t^2)*(s^2-t^2))/(4*t^3*s^4)*Real.log ((s+t)/|s-t|) -
      1/(6*s^3)-1/(2*t^2*s) := by
  rw [remoteF,ballK_log ht hs.le]
  ring

lemma remoteF_tail_bounds {t s : ℝ} (ht : 0 < t) (hs : t < s) :
    -(1/(6*s^3)+1/(2*t^2*s)) ≤ remoteF t s ∧
      remoteF t s ≤ 1/(3*s^3) := by
  have hp := ht.trans hs
  have hd : 0 < s^2-t^2 := by nlinarith
  have hl := log_ratio_bound ht.le hs
  have hc : 0 ≤ (s^2+t^2)*(s^2-t^2)/(4*t^3*s^4) := by positivity
  rw [remoteF_eq ht hp,abs_of_pos (sub_pos.mpr hs)]
  constructor
  · have hx := mul_nonneg hc (le_trans (by positivity) hl.1)
    linarith only [hx]
  · have hx := mul_le_mul_of_nonneg_left hl.2 hc
    have he : (s^2+t^2)*(s^2-t^2)/(4*t^3*s^4)*(2*s*t/(s^2-t^2)) =
        1/(2*s^3)+1/(2*t^2*s) := by field_simp; ring
    rw [he] at hx
    field_simp at hx ⊢
    linarith only [hx]

lemma remoteF_limit {t : ℝ} (ht : 0 < t) : Tendsto (remoteF t) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun s : ℝ => 1/(6*s^3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).const_mul_atTop
      (by norm_num))
  have h₂ : Tendsto (fun s : ℝ => 1/(2*t^2*s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
  have h₃ : Tendsto (fun s : ℝ => 1/(3*s^3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).const_mul_atTop
      (by norm_num))
  have h₄ : Tendsto (fun s : ℝ => -(1/(6*s^3)+1/(2*t^2*s))) atTop (𝓝 0) := by
    simpa using (h₁.add h₂).neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₄ h₃
    ((eventually_gt_atTop t).mono fun _ hs => (remoteF_tail_bounds ht hs).1)
    ((eventually_gt_atTop t).mono fun _ hs => (remoteF_tail_bounds ht hs).2)

lemma remoteF_left_bound {t b : ℝ} (hb : 0 < b) (ht : b < t) :
    -remoteF t b ≤ 2/(3*b^3) + 1/(b*t^2) := by
  have hp := hb.trans ht
  have hd : 0 < t^2-b^2 := by nlinarith
  have hl := (log_ratio_bound hb.le ht).2
  have hc : 0 ≤ (b^2+t^2)*(t^2-b^2)/(4*t^3*b^4) := by positivity
  rw [remoteF_eq hp hb,abs_of_neg (sub_neg.mpr ht),neg_sub b t,add_comm b t]
  have hs := mul_le_mul_of_nonneg_left hl hc
  have he : (b^2+t^2)*(t^2-b^2)/(4*t^3*b^4)*(2*t*b/(t^2-b^2)) =
      1/(2*b^3)+1/(2*b*t^2) := by field_simp; ring
  rw [he] at hs
  field_simp at hs ⊢
  linarith only [hs]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def remoteKernel (t s : ℝ) := t^2*K t s*(s^6)⁻¹

lemma remoteKernel_nonneg {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    0 ≤ remoteKernel t s := mul_nonneg (mul_nonneg (sq_nonneg _)
      (K_nonneg072 ht hs.le)) (by positivity)

lemma remoteKernel_tail {t : ℝ} (ht : 0 < t) :
    IntegrableOn (remoteKernel t) (Ioi t) ∧
      (∫ s in Ioi t, remoteKernel t s) = -remoteF t t := by
  have hc : ContinuousWithinAt (remoteF t) (Ici t) t :=
    (remoteF_cont ht t ht).mono (Ici_subset_Ioi.mpr ht)
  have hd : ∀ s ∈ Ioi t, HasDerivAt (remoteF t) (remoteKernel t s) s :=
    fun _ hs => remoteF_deriv ht (ht.trans hs) (mem_Ioi.mp hs).ne'
  have hn : ∀ s ∈ Ioi t, 0 ≤ remoteKernel t s :=
    fun _ hs => remoteKernel_nonneg ht (ht.trans hs)
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn (remoteF_limit ht),
    (integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn (remoteF_limit ht)).trans (zero_sub _)⟩

lemma remoteKernel_inner {b t : ℝ} (hb : 0 < b) (ht : b < t) :
    IntegrableOn (remoteKernel t) (Ioc b t) ∧
      (∫ s in Ioc b t, remoteKernel t s) = remoteF t t - remoteF t b := by
  have hp := hb.trans ht
  have hi : IntervalIntegrable (remoteKernel t) volume b t := by
    have ha := (K_interval hp hb.le ht.le).const_mul (t^2)
    have hc : ContinuousOn (fun s : ℝ => (s^6)⁻¹) (uIcc b t) := by
      rw [uIcc_of_le ht.le]
      exact (continuous_id.pow 6).continuousOn.inv₀ (fun _ hs =>
        pow_ne_zero _ (hb.trans_le hs.1).ne')
    exact ha.mul_continuousOn hc
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hi,?_⟩
  rw [← intervalIntegral.integral_of_le ht.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
    ((remoteF_cont hp).mono (fun _ hs => hb.trans_le hs.1))
    (fun _ hs => remoteF_deriv hp (hb.trans hs.1) hs.2.ne) hi

theorem remoteKernel_integral {b t : ℝ} (hb : 0 < b) (ht : b < t) :
    IntegrableOn (remoteKernel t) (Ioi b) ∧
      (∫ s in Ioi b, remoteKernel t s) = -remoteF t b := by
  obtain ⟨hi,hi'⟩ := remoteKernel_inner hb ht
  obtain ⟨hj,hj'⟩ := remoteKernel_tail (hb.trans ht)
  have hd : Disjoint (Ioc b t) (Ioi t) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  rw [← Ioc_union_Ioi_eq_Ioi ht.le,setIntegral_union hd measurableSet_Ioi hi hj,hi',hj']
  exact ⟨hi.union hj,by ring⟩

def remoteFee (T b : ℝ) := 2/(3*b^3) + 1/(b*T^2)

theorem remoteKernel_bound {b T t : ℝ} (hb : 0 < b) (hT : b < T) (ht : T ≤ t) :
    (∫ s in Ioi b, remoteKernel t s) ≤ remoteFee T b := by
  have hbt := hT.trans_le ht
  have hp := hb.trans hT
  rw [(remoteKernel_integral hb hbt).2,remoteFee]
  exact (remoteF_left_bound hb hbt).trans (add_le_add le_rfl
    (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ht 2) hb.le)))

def farRatio (T b : ℝ) := 2*T^2/(T^2-b^2)

lemma farRatio_ge {b T : ℝ} (hb : 0 < b) (hT : b < T) : 2 ≤ farRatio T b := by
  have hd : 0 < T^2-b^2 := by nlinarith
  rw [farRatio,le_div_iff₀ hd]
  nlinarith

theorem far_K_box {b T t s : ℝ} (hT : b < T) (ht : T ≤ t)
    (hs : 0 < s) (hbs : s ≤ b) :
    2*s^2 ≤ t^2*K t s ∧ t^2*K t s ≤ farRatio T b * s^2 := by
  have hp := hs.trans_le hbs
  have htp := hp.trans hT
  have hst := hbs.trans_lt (hT.trans_le ht)
  have ht' := htp.trans_le ht
  have hd : 0 < T^2-b^2 := by nlinarith
  have hd' : 0 < t^2-s^2 := by nlinarith
  have hl := log_ratio_bound hs.le hst
  rw [K,abs_of_neg (sub_neg.mpr hst),neg_sub,add_comm s t,← mul_assoc]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hl.1 (by positivity))
    field_simp
    exact le_rfl
  · apply (mul_le_mul_of_nonneg_left hl.2 (by positivity : 0 ≤ t^2*(s/t))).trans
    unfold farRatio
    field_simp
    nlinarith only [mul_le_mul (pow_le_pow_left₀ htp.le ht 2)
      (pow_le_pow_left₀ hs.le hbs 2) (sq_nonneg _) (sq_nonneg _)]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

def headMoment (h : ℝ → ℝ) (b : ℝ) := 1/3 + ∫ s in Ioc (1:ℝ) b, s^2*(h s)^3

def remoteDensity (h : ℝ → ℝ) (t s : ℝ) := t^2*K t s*capD h s

lemma remoteDensity_int {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (remoteDensity (ray u R e) t) (Ioi 0) := by
  unfold remoteDensity
  simp only [mul_assoc]
  exact (ray_mass_D hu hc.1 he ht).1.const_mul _

lemma remoteDensity_model {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    t^2*ray u R e t =
      (R/Real.pi) * (∫ s in Ioi 0, remoteDensity (ray u R e) t s) := by
  rw [(ray_mass_D hu hc.1 he ht).2]
  simp only [remoteDensity,mul_assoc,integral_const_mul]
  ring

lemma headMoment_identity {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {b : ℝ} (hb : 1 ≤ b) :
    IntegrableOn (fun s => s^2*capD (ray u R e) s) (Ioc 0 b) ∧
    headMoment (ray u R e) b = ∫ s in Ioc 0 b, s^2*capD (ray u R e) s := by
  have hcont := ray_contD hu R e
  have hi : IntegrableOn (fun s => s^2*capD (ray u R e) s) (Ioc 0 b) := by
    have hh : Continuous (fun s => s^2*capD (ray u R e) s) := by
      unfold capD
      fun_prop
    exact hh.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioc 1 b) :=
    Set.disjoint_left.mpr (fun _ ha hb => (not_lt_of_ge ha.2) hb.1)
  have h₁ : EqOn (fun s => s^2*capD (ray u R e) s) (fun s => s^2) (Ioc (0:ℝ) 1) := by
    intro s hs
    simp only [capD_inner hc he hs,mul_one]
  have h₂ : EqOn (fun s => s^2*capD (ray u R e) s) (fun s => s^2*(ray u R e s)^3)
      (Ioc 1 b) := by
    intro s hs
    simp only [capD_outer hc he hs.1]
  refine ⟨hi,?_⟩
  rw [← Ioc_union_Ioc_eq_Ioc zero_le_one hb,setIntegral_union hd measurableSet_Ioc
    (hi.mono_set (Ioc_subset_Ioc_right hb)) (hi.mono_set (Ioc_subset_Ioc_left zero_le_one)),
    setIntegral_congr_fun measurableSet_Ioc h₁,setIntegral_congr_fun measurableSet_Ioc h₂,
    square_mass zero_le_one,headMoment]
  norm_num

lemma capD_nonnegative (u : X → ℝ) (R : ℝ) (e : X) (s : ℝ) :
    0 ≤ capD (ray u R e) s :=
  pow_nonneg (le_min (pot_nonneg _ _) zero_le_one) _

lemma remoteDensity_head {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {b T t : ℝ} (hb : 1 ≤ b) (hT : b < T) (ht : T ≤ t) :
    2*headMoment (ray u R e) b ≤ (∫ s in Ioc 0 b, remoteDensity (ray u R e) t s) ∧
    (∫ s in Ioc 0 b, remoteDensity (ray u R e) t s) ≤
      farRatio T b * headMoment (ray u R e) b := by
  have htp := ((zero_lt_one.trans_le hb).trans hT).trans_le ht
  have hi := (remoteDensity_int hu hc he htp).mono_set
    (show Ioc 0 b ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  obtain ⟨hj,heq⟩ := headMoment_identity hu hc he hb
  rw [heq,← integral_const_mul,← integral_const_mul (farRatio T b)]
  constructor
  · apply setIntegral_mono_on (hj.const_mul _) hi measurableSet_Ioc
    intro s hs
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (far_K_box hT ht hs.1 hs.2).1 (capD_nonnegative _ _ _ _)
  · apply setIntegral_mono_on hi (hj.const_mul _) measurableSet_Ioc
    intro s hs
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (far_K_box hT ht hs.1 hs.2).2 (capD_nonnegative _ _ _ _)

lemma remoteDensity_tail {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {b T t D : ℝ} (hb : 1 ≤ b) (hT : b < T) (ht : T ≤ t)
    (hD : 0 ≤ D) (hf : ∀ s, b < s → s^2*ray u R e s ≤ D) :
    0 ≤ (∫ s in Ioi b, remoteDensity (ray u R e) t s) ∧
    (∫ s in Ioi b, remoteDensity (ray u R e) t s) ≤ D^3 * remoteFee T b := by
  have hp := zero_lt_one.trans_le hb
  have htp := (hp.trans hT).trans_le ht
  have hi := (remoteDensity_int hu hc he htp).mono_set (Ioi_subset_Ioi hp.le)
  have hj := (remoteKernel_integral hp (hT.trans_le ht)).1
  constructor
  · apply setIntegral_nonneg measurableSet_Ioi
    intro s hs
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (K_nonneg072 htp (hp.trans hs).le))
      (capD_nonnegative _ _ _ _)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (remoteKernel_bound hp hT ht) (pow_nonneg hD 3))
    rw [← integral_const_mul]
    apply setIntegral_mono_on hi (hj.const_mul _) measurableSet_Ioi
    intro s hs
    have hs' := hp.trans hs
    have hh := pow_le_pow_left₀
      (mul_nonneg (sq_nonneg s) (show 0 ≤ ray u R e s from pot_nonneg _ _)) (hf s hs) 3
    have hcub : (ray u R e s)^3 ≤ D^3*(s^6)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      linarith only [hh]
    rw [remoteDensity,capD_outer hc he (hb.trans_lt hs),remoteKernel,
      mul_left_comm (D^3)]
    exact mul_le_mul_of_nonneg_left hcub (mul_nonneg (sq_nonneg _) (K_nonneg072 htp hs'.le))

theorem remote_profile {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {b T t D : ℝ} (hb : 1 ≤ b) (hT : b < T) (ht : T ≤ t)
    (hD : 0 ≤ D) (hf : ∀ s, b < s → s^2*ray u R e s ≤ D) :
    (R/Real.pi)*(2*headMoment (ray u R e) b) ≤ t^2*ray u R e t ∧
    t^2*ray u R e t ≤ (R/Real.pi)*
      (farRatio T b * headMoment (ray u R e) b + D^3 * remoteFee T b) := by
  have hp := zero_lt_one.trans_le hb
  have htp := (hp.trans hT).trans_le ht
  have hi := remoteDensity_int hu hc he htp
  have hd : Disjoint (Ioc (0:ℝ) b) (Ioi b) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  obtain ⟨h₁,h₂⟩ := remoteDensity_head hu hc he hb hT ht
  obtain ⟨h₃,h₄⟩ := remoteDensity_tail hu hc he hb hT ht hD hf
  rw [remoteDensity_model hu hc he htp,← Ioc_union_Ioi_eq_Ioi hp.le,
      setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
        (hi.mono_set (Ioi_subset_Ioi hp.le))]
  have hRp := (div_pos hc.1 Real.pi_pos).le
  exact ⟨mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg h₁ h₃) hRp,
    mul_le_mul_of_nonneg_left (add_le_add h₂ h₄) hRp⟩

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

def remoteRow (h g : ℝ → ℝ) (t s : ℝ) := t^2*row h g t s

lemma remoteRow_eq (h g : ℝ → ℝ) (t s : ℝ) :
    remoteRow h g t s = |t^2*K t s - t^2*h t*K 1 s| * (Q h g s*w s) := by
  rw [remoteRow,row,L,← mul_assoc (t^2),← mul_assoc (t^2),
    ← abs_of_nonneg (sq_nonneg t),← abs_mul]
  simp only [abs_of_nonneg (sq_nonneg t)]
  rw [mul_sub,mul_assoc,mul_assoc (t^2) (h t)]

lemma remoteRow_int {h g : ℝ → ℝ} (hr : regularRow h g) {t : ℝ} (ht : 1 < t) :
    IntegrableOn (remoteRow h g t) (Ioi 1) := (hr t ht).const_mul _

def upperLine (β d s : ℝ) := β*s^2 - d*K 1 s
def lowerLine (D s : ℝ) := D*K 1 s - 2*s^2
def remoteBox (β d D a b : ℝ) := max (upperLine β d b) (lowerLine D a)

lemma remoteBox_bound {h : ℝ → ℝ} {a b c T t d D s : ℝ}
    (ha : 1 < a) (hbc : b ≤ c) (hT : c < T) (ht : T ≤ t) (hs : s ∈ Ioc a b)
    (hd : 0 ≤ d) (hl : d ≤ t^2*h t) (hu : t^2*h t ≤ D) :
    |t^2*K t s - t^2*h t*K 1 s| ≤ remoteBox (farRatio T c) d D a b := by
  have hap := zero_lt_one.trans ha
  have hsp := hap.trans hs.1
  have hbp := hsp.trans_le hs.2
  have hcp := hbp.trans_le hbc
  have hβ := (show (0:ℝ) ≤ 2 by norm_num).trans (farRatio_ge hcp hT)
  have hK := far_K_box hT ht hsp (hs.2.trans hbc)
  have hsa := K1_anti ha (ha.trans hs.1) hs.1.le
  have hsb := K1_anti (ha.trans hs.1) ((ha.trans hs.1).trans_le hs.2) hs.2
  have h₁ := mul_le_mul hl hsb (K_nonneg072 zero_lt_one hbp.le) (hd.trans hl)
  have h₂ := mul_le_mul hu hsa (K_nonneg072 zero_lt_one hsp.le) ((hd.trans hl).trans hu)
  unfold remoteBox upperLine lowerLine
  rw [abs_le]
  constructor
  · have hm := (le_max_right (farRatio T c*b^2-d*K 1 b) (D*K 1 a-2*a^2))
    linarith only [h₂,hm,hK.1,pow_le_pow_left₀ hap.le hs.1.le 2]
  · exact (sub_le_sub (hK.2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsp.le hs.2 2) hβ)) h₁).trans
        (le_max_left _ _)

def fineCell (h g : ℝ → ℝ) (β d D a b : ℝ) :=
  (b-a)*remoteBox β d D a b*envelope h g a b

def roughCell (h g : ℝ → ℝ) (β D a b : ℝ) :=
  envelope h g a b * (β*((b^3-a^3)/3) + D*(ballK 1 b - ballK 1 a))

theorem remote_fine {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {a b c T t d D : ℝ} (ha : 1 < a) (hab : a ≤ b) (hbc : b ≤ c) (hT : c < T)
    (ht : T ≤ t) (hd : 0 ≤ d) (hl : d ≤ t^2*h t) (hu : t^2*h t ≤ D) :
    (∫ s in Ioc a b, remoteRow h g t s) ≤ fineCell h g (farRatio T c) d D a b := by
  have ht' := (((ha.trans_le hab).trans_le hbc).trans hT).trans_le ht
  have hi := (remoteRow_int hr ht').mono_set
    (show Ioc a b ⊆ Ioi 1 from fun _ hs => ha.trans hs.1)
  let M := remoteBox (farRatio T c) d D a b * envelope h g a b
  have hm : IntegrableOn (fun _ : ℝ => M) (Ioc a b) :=
    integrableOn_const (by simp)
  calc
    _ ≤ ∫ _s in Ioc a b, M := by
      apply setIntegral_mono_on hi hm measurableSet_Ioc
      intro s hs
      rw [remoteRow_eq]
      have hx := remoteBox_bound ha hbc hT ht hs hd hl hu
      exact mul_le_mul hx (cell_ub hh hg ha.le hs)
        (mul_nonneg (Q_pos _ _ _) (weight_pos (ha.trans hs.1)).le)
        ((abs_nonneg _).trans hx)
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hab]
      unfold fineCell M
      ring

theorem remote_rough {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {a b c T t D : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hT : c < T)
    (ht : T ≤ t) (hu : t^2*h t ≤ D) :
    (∫ s in Ioc a b, remoteRow h g t s) ≤ roughCell h g (farRatio T c) D a b := by
  have ht' := (((ha.trans hab).trans hbc).trans_lt hT).trans_le ht
  have hp := zero_le_one.trans ha
  have htp := zero_lt_one.trans ht'
  have hi := (remoteRow_int hr ht').mono_set
    (show Ioc a b ⊆ Ioi 1 from fun _ hs => ha.trans_lt hs.1)
  have hx : IntegrableOn (fun s : ℝ => s^2) (Ioc a b) :=
    (show Continuous (fun s : ℝ => s^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₁ := hx.const_mul (farRatio T c)
  have h₂ := (K_Ioc_int zero_lt_one hp hab).const_mul D
  rw [roughCell,← square_mass hab,← K_ball_set zero_lt_one hp hab,
    ← integral_const_mul (farRatio T c),← integral_const_mul D,
    ← integral_add h₁ h₂,← integral_const_mul (envelope h g a b)]
  apply setIntegral_mono_on hi ((h₁.add h₂).const_mul _) measurableSet_Ioc
  intro s hs
  have hsp := hp.trans_lt hs.1
  have hn := K_nonneg072 zero_lt_one hsp.le
  have hu' := (hh.1 t ht'.le).1
  have h₃ := mul_nonneg (sq_nonneg t) (K_nonneg072 htp hsp.le)
  have h₄ := mul_nonneg (mul_nonneg (sq_nonneg t) hu') hn
  rw [remoteRow_eq,mul_comm (envelope h g a b)]
  refine mul_le_mul_of_nonneg_left (cell_ub hh hg ha hs) (abs_nonneg _) |>.trans ?_
  apply mul_le_mul_of_nonneg_right _ (envelope_nonneg h g ha hab)
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg h₃,abs_of_nonneg h₄]
  exact add_le_add (far_K_box hT ht hsp (hs.2.trans hbc)).2
    (mul_le_mul_of_nonneg_right hu hn)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

def pairTail (X₁ X₂ : ℝ) := X₁^2+X₁*X₂+X₂^2

lemma pairTail_nonneg (X₁ X₂ : ℝ) : 0 ≤ pairTail X₁ X₂ := by
  unfold pairTail
  nlinarith [sq_nonneg (X₁+X₂),sq_nonneg X₁,sq_nonneg X₂]

lemma tailQ_bound {h g : ℝ → ℝ} (hh : shape h) (hg : shape g)
    {s X₁ X₂ : ℝ} (hs : 1 < s) (ha : s^2*h s ≤ X₁) (hb : s^2*g s ≤ X₂) :
    Q h g s * w s ≤ pairTail X₁ X₂ * (s^6)⁻¹ := by
  have hp := zero_lt_one.trans hs
  have h₁ := mul_nonneg (sq_nonneg s) (hh.1 s hs.le).1
  have h₂ := mul_nonneg (sq_nonneg s) (hg.1 s hs.le).1
  have hq : Q h g s * s^4 ≤ pairTail X₁ X₂ := by
    unfold Q pairTail
    linarith only [pow_le_pow_left₀ h₁ ha 2,pow_le_pow_left₀ h₂ hb 2,
      mul_le_mul ha hb h₂ (h₁.trans ha)]
  apply (mul_le_mul_of_nonneg_left (w_le hs) (Q_pos _ _ _)).trans
  field_simp
  exact hq

def remoteRemainder (T b D X₁ X₂ : ℝ) :=
  pairTail X₁ X₂*(remoteFee T b + D*K 1 b*((b^5)⁻¹/5))

theorem remote_row_tail {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {b T t D X₁ X₂ : ℝ} (hb : 1 < b) (hT : b < T) (ht : T ≤ t)
    (hu : t^2*h t ≤ D) (hf : ∀ s, b < s → s^2*h s ≤ X₁)
    (hj : ∀ s, b < s → s^2*g s ≤ X₂) :
    (∫ s in Ioi b, remoteRow h g t s) ≤ remoteRemainder T b D X₁ X₂ := by
  have hp := zero_lt_one.trans hb
  have hbt := hT.trans_le ht
  have htp := hp.trans hbt
  have ht' := hb.trans hbt
  have htn := mul_nonneg (sq_nonneg t) (hh.1 t ht'.le).1
  have h₁ := (remoteKernel_integral hp hbt).1
  have h₂ := (invPow_tail 6 (by decide) hp).1.const_mul (D*K 1 b)
  have hi := (remoteRow_int hr ht').mono_set (Ioi_subset_Ioi hb.le)
  have hv := (invPow_tail 6 (by decide) hp).2
  norm_num at hv
  calc
    _ ≤ ∫ s in Ioi b, pairTail X₁ X₂ * (remoteKernel t s + D*K 1 b*(s^6)⁻¹) := by
      apply setIntegral_mono_on hi ((h₁.add h₂).const_mul _) measurableSet_Ioi
      intro s hs
      have hs' := mem_Ioi.mp hs
      have hsp := hp.trans hs'
      have hs1 := hb.trans hs'
      have hn := K_nonneg072 zero_lt_one hsp.le
      have ha := mul_nonneg (sq_nonneg t) (K_nonneg072 htp hsp.le)
      have hc := mul_nonneg htn hn
      have hsum : |t^2*K t s - t^2*h t*K 1 s| ≤ t^2*K t s + D*K 1 b := by
        apply (abs_sub _ _).trans
        rw [abs_of_nonneg ha,abs_of_nonneg hc]
        exact add_le_add le_rfl (mul_le_mul hu (K1_anti hb hs1 hs'.le) hn (htn.trans hu))
      rw [remoteRow_eq]
      apply (mul_le_mul hsum (tailQ_bound hh hg hs1 (hf s hs') (hj s hs'))
        (mul_nonneg (Q_pos _ _ _) (weight_pos hs1).le) ((abs_nonneg _).trans hsum)).trans_eq
      dsimp only [Pi.add_apply,remoteKernel]
      ring
    _ ≤ _ := by
      rw [integral_const_mul,integral_add h₁ h₂,integral_const_mul,hv,remoteRemainder]
      apply mul_le_mul_of_nonneg_left _ (pairTail_nonneg _ _)
      exact add_le_add (remoteKernel_bound hp hT ht) (by exact le_of_eq (by ring))

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

inductive FarLedger (h g : ℝ → ℝ) (β d D : ℝ) : ℝ → ℝ → ℝ → Prop
  | edge {a b p : ℝ} (hab : a ≤ b) (hp : roughCell h g β D a b ≤ p) : FarLedger h g β d D a b p
  | inside {a b p : ℝ} (ha : 1 < a) (hab : a ≤ b) (hp : fineCell h g β d D a b ≤ p) :
      FarLedger h g β d D a b p
  | join {a b c p q : ℝ} (hl : FarLedger h g β d D a b p) (hr : FarLedger h g β d D b c q) :
      FarLedger h g β d D a c (p+q)

lemma FarLedger.ordered {h g : ℝ → ℝ} {β d D a b p : ℝ}
    (hl : FarLedger h g β d D a b p) : a ≤ b := by
  induction hl with
  | edge hab _ => exact hab
  | inside _ hab _ => exact hab
  | join _ _ ih ij => exact ih.trans ij

theorem FarLedger.bound {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {a b c T t d D p : ℝ} (hT : c < T) (ht : T ≤ t) (hd : 0 ≤ d)
    (hl : d ≤ t^2*h t) (hu : t^2*h t ≤ D)
    (ledger : FarLedger h g (farRatio T c) d D a b p) (ha : 1 ≤ a) (hbc : b ≤ c) :
    (∫ s in Ioc a b, remoteRow h g t s) ≤ p := by
  induction ledger with
  | edge hab hp => exact (remote_rough hh hg hr ha hab hbc hT ht hu).trans hp
  | inside ha' hab hp => exact (remote_fine hh hg hr ha' hab hbc hT ht hd hl hu).trans hp
  | @join a b e p q lb rb ih ij =>
    have hab := lb.ordered
    have hbe := rb.ordered
    have hb := ha.trans hab
    have ht' := ((hb.trans (hbe.trans hbc)).trans_lt hT).trans_le ht
    have hi := remoteRow_int hr ht'
    have hdisj : Disjoint (Ioc a b) (Ioc b e) :=
      Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy.1
    rw [← Ioc_union_Ioc_eq_Ioc hab hbe,setIntegral_union hdisj measurableSet_Ioc
      (hi.mono_set (fun _ hx => ha.trans_lt hx.1))
      (hi.mono_set (fun _ hx => hb.trans_lt hx.1))]
    exact add_le_add (ih ha (hbe.trans hbc)) (ij hb hbc)

def farCertificate (R S : ℝ) (h g : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ b X₁ X₂ d D p : ℝ, 1 < b ∧ b < T ∧ 0 ≤ X₁ ∧
    (∀ s, b < s → s^2*h s ≤ X₁) ∧ (∀ s, b < s → s^2*g s ≤ X₂) ∧
    0 ≤ d ∧ d ≤ (R/Real.pi)*(2*headMoment h b) ∧
    (R/Real.pi)*(farRatio T b * headMoment h b + X₁^3 * remoteFee T b) ≤ D ∧
    FarLedger h g (farRatio T b) d D 1 b p ∧
    (S/Real.pi)*(p+remoteRemainder T b D X₁ X₂) ≤ (1589/1600)*(1-1/T)

lemma remoteRow_price {S T t cost : ℝ} (hS : 0 < S) (hT : 1 < T) (ht : T ≤ t)
    {h g : ℝ → ℝ} (hp : (∫ s in Ioi (1:ℝ), remoteRow h g t s) ≤ cost)
    (hc : (S/Real.pi)*cost ≤ (1589/1600)*(1-1/T)) :
    (S/Real.pi)/w t * (∫ s in Ioi (1:ℝ), row h g t s) ≤ 1589/1600 := by
  have ht' := hT.trans_le ht
  have hTp := zero_lt_one.trans hT
  have htp := zero_lt_one.trans ht'
  have hwt : 1-1/T ≤ t^2*w t := by
    rw [show t^2*w t = 1-1/t by unfold w; field_simp]
    exact sub_le_sub_left (one_div_le_one_div_of_le hTp ht) _
  unfold remoteRow at hp
  rw [integral_const_mul] at hp
  rw [div_mul_eq_mul_div,div_le_iff₀ (weight_pos ht')]
  apply le_of_mul_le_mul_left _ (pow_pos htp 2)
  rw [mul_left_comm (t^2) (S/Real.pi),mul_left_comm (t^2) (1589/1600)]
  exact (mul_le_mul_of_nonneg_left hp (div_pos hS Real.pi_pos).le).trans
    (hc.trans (mul_le_mul_of_nonneg_left hwt (by norm_num)))

theorem cap_far_bound {u v : X → ℝ} (hu : cap u) (hv : cap v) {R S : ℝ}
    (hc : contact u R) (hc' : contact v S) {e : X} (he : ‖e‖=1) {T t : ℝ}
    (hcert : farCertificate R S (ray u R e) (ray v S e) T) (ht : T ≤ t) :
    (S/Real.pi)/w t * (∫ s in Ioi (1:ℝ), row (ray u R e) (ray v S e) t s) ≤ 1589/1600 := by
  obtain ⟨b,X₁,X₂,d,D,p,hb,hT,hX,hf,hj,hd,hl,hz,ledger,hprice⟩ := hcert
  have h₁ := ray_shape hu hc he
  have h₂ := ray_shape hv hc' he
  have hr := ray_regular hc hc' he (pot_cont hu) (pot_cont hv)
  obtain ⟨hl',hz'⟩ := remote_profile hu hc he hb.le hT ht hX hf
  have hh := ledger.bound h₁ h₂ hr hT ht hd (hl.trans hl') (hz'.trans hz) le_rfl le_rfl
  have he' := remote_row_tail h₁ h₂ hr hb hT ht (hz'.trans hz) hf hj
  apply remoteRow_price hc'.1 (hb.trans hT) ht _ hprice
  have hi := remoteRow_int hr ((hb.trans hT).trans_le ht)
  have hdisj : Disjoint (Ioc (1:ℝ) b) (Ioi b) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  rw [← Ioc_union_Ioi_eq_Ioi hb.le,setIntegral_union hdisj measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hb.le))]
  exact add_le_add hh he'

end
end Scout072
end
end

end TF075Prior
