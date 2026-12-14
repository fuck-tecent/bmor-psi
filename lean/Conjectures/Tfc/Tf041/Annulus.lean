import Conjectures.Tfc.Tf041.Midpoint

namespace Tf041Proof

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041
variable {N : ℕ} {p m r t a C D γ : ℝ} {f g : Profile N}

def shell (r : ℝ) (x : Space N) : ℝ := max (1 - |‖x‖/r - 3|) 0
def subShell (r a : ℝ) (f : Profile N) (x : Space N) : ℝ := f x - a * shell r x
def Above (f : Profile N) (r t : ℝ) : Prop := ∀ᵐ x ∂volume, ‖x‖ < 4*r → t ≤ f x
def Decay (f : Profile N) (γ D : ℝ) : Prop := ∀ᵐ x ∂volume, x ≠ 0 → f x ≤ D * ‖x‖^(-γ)
def localMass (f : Profile N) (r : ℝ) := ∫ x in ball (0 : Space N) (12*r), f x
def box (r : ℝ) (x : Space N) : ℝ := (ball (0 : Space N) r).indicator 1 x
def volCoef (N : ℕ) (s : ℝ) := s^N * unitVolume N
def shellMass (N : ℕ) := ∫ x : Space N, shell 1 x

theorem volCoef_pos (N : ℕ) {s : ℝ} (hs : 0 < s) : 0 < volCoef N s :=
  mul_pos (pow_pos hs _) (unitVolume_pos N)

theorem box_nn (r : ℝ) (x : Space N) : 0 ≤ box r x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

theorem box_int (N : ℕ) (r : ℝ) : Integrable (box (N:=N) r) volume :=
  (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)

theorem box_integral (N : ℕ) {s : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (∫ x : Space N, box (s*r) x) = volCoef N s * r^(N:ℝ) := by
  have hv : volume.real (ball (0:Space N) (s*r)) = (s*r)^N * unitVolume N :=
    ball_real_eq (mul_pos hs hr)
  unfold box volCoef
  rw [integral_indicator_one measurableSet_ball, hv, mul_pow,Real.rpow_natCast]
  ring

theorem shell_nn (r : ℝ) (x : Space N) : 0 ≤ shell r x := le_max_right _ _
theorem shell_le (r : ℝ) (x : Space N) : shell r x ≤ 1 :=
  max_le (sub_le_self _ (abs_nonneg _)) zero_le_one

theorem shell_cont (N : ℕ) (r : ℝ) : Continuous (shell (N:=N) r) := by
  unfold shell;fun_prop

theorem shell_support (hr : 0 < r) {x : Space N} (hx : shell r x ≠ 0) :
    2*r < ‖x‖ ∧ ‖x‖ < 4*r := by
  have h := lt_of_le_of_ne (shell_nn r x) hx.symm
  rw [shell,lt_max_iff] at h
  have hh := abs_lt.mp (sub_pos.mp (h.resolve_right (lt_irrefl _)))
  exact ⟨(lt_div_iff₀ hr).mp (by linarith),(div_lt_iff₀ hr).mp (by linarith)⟩

theorem shell_lip (hr : 1 ≤ r) (x y : Space N) :
    |shell r x - shell r y| ≤ ‖x-y‖ := by
  have hp := zero_lt_one.trans_le hr
  unfold shell
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos hp]
  exact (div_le_self (abs_nonneg _) hr).trans (abs_norm_sub_norm_le x y)

theorem shell_int (N : ℕ) (hr : 0 < r) : Integrable (shell (N:=N) r) volume := by
  refine (box_int N (4*r)).mono' (shell_cont N r).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (shell_nn r x)]
  by_cases hx : shell r x = 0
  · rw [hx];exact box_nn _ _
  · rw [box,indicator_of_mem (mem_ball_zero_iff.mpr (shell_support hr hx).2)]
    exact shell_le _ _

theorem shellMass_pos (hN : 1 ≤ N) : 0 < shellMass N := by
  let _ : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨x,hx⟩ := exists_norm_eq (Space N) (by norm_num : (0:ℝ) ≤ 3)
  apply integral_pos_of_integrable_nonneg_ne_zero (x:=x) (shell_cont _ _) (shell_int _ zero_lt_one)
    (shell_nn _)
  norm_num [shell,hx]

theorem shell_integral (N : ℕ) (hr : 0 < r) :
    (∫ x : Space N, shell r x) = r^(N:ℝ) * shellMass N := by
  have he (x : Space N) : shell r x = shell 1 (r⁻¹ • x) := by
    unfold shell
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,div_one,div_eq_mul_inv,mul_comm]
  simp_rw [he]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,finrank_euclideanSpace_fin,
    Real.rpow_natCast,smul_eq_mul]
  rfl

theorem shell_goods (hr : 0 < r) (ha : 0 < a) (hf : NonnegativeAE f)
    (hs : Above f r (2*a)) : ∀ᵐ x ∂volume,
      0 ≤ subShell r a f x ∧ subShell r a f x ≤ f x ∧ f x/2 ≤ subShell r a f x := by
  filter_upwards [hs,hf] with x hx h
  unfold subShell
  have ha' : 0 ≤ a * shell r x := mul_nonneg ha.le (shell_nn r _)
  have he : a*shell r x ≤ f x/2 := by
    by_cases hzero : shell r x = 0
    · rw [hzero,mul_zero];linarith
    exact (mul_le_of_le_one_right ha.le (shell_le r x)).trans
      (by linarith [hx (shell_support hr hzero).2])
  exact ⟨by linarith,by linarith,by linarith⟩

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041
variable {N : ℕ} {p m r t a C D γ : ℝ} {f g : Profile N}

variable {β : ℝ}
def localPiece (β : ℝ) (y : Space N) : ℝ :=
  (ball (0:Space N) 12).indicator (fun z => ‖z‖ ^ (-β)) y

def farPiece (β : ℝ) (y : Space N) : ℝ :=
  (Ioi (1:ℝ)).indicator (fun z => z ^ (-β)) ‖y‖

theorem localPiece_int (hN : 1 ≤ N) (hb : β < (N:ℝ)) :
    Integrable (localPiece (N:=N) β) volume := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  refine integrableOn_ball_of_norm_le_rpow (C := (1:ℝ)) (α := β)
    (by simpa only [finrank_euclideanSpace_fin] using hN)
    (by simpa only [finrank_euclideanSpace_fin] using hb)
    (.of_forall ?_) (measurable_norm.pow_const _).aestronglyMeasurable
  intro y
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul]

theorem farPiece_int (hN : 1 ≤ N) (hb : (N:ℝ) < β) :
    Integrable (farPiece (N:=N) β) volume := by
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  apply (integrable_fun_norm_addHaar (f := (Ioi (1:ℝ)).indicator (fun z => z ^ (-β)))
    (volume : Measure (Space N))).mpr
  rw [finrank_euclideanSpace_fin]
  have hi : IntegrableOn (fun y : ℝ => y ^ ((N:ℝ)-1-β)) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
  have hi' := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  refine hi'.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro y hy
  simp only [smul_eq_mul]
  by_cases h : y ∈ Ioi (1:ℝ)
  · rw [indicator_of_mem h,indicator_of_mem h,← Real.rpow_natCast,
      ← Real.rpow_add (mem_Ioi.mp hy), Nat.cast_sub hN,Nat.cast_one,sub_eq_add_neg _ β]
  · simp only [indicator_of_notMem h, mul_zero]

theorem localPiece_nn (β : ℝ) (y : Space N) : 0 ≤ localPiece β y :=
  Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) y

theorem farPiece_nn (β : ℝ) (y : Space N) : 0 ≤ farPiece β y := by
  apply Set.indicator_nonneg _ ‖y‖
  exact fun z hz => Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp hz).le) _

def capFactor (β : ℝ) := (1/2:ℝ)^(-β)

theorem capFactor_pos (β : ℝ) : 0 < capFactor β := by unfold capFactor; positivity


def blow (r : ℝ) (f : Profile N) (x : Space N) := f (r⁻¹ • x)

theorem blow_int (hr : 0 < r) (hf : Integrable f volume) :
    Integrable (blow r f) volume :=
  (integrable_comp_smul_iff volume f (inv_ne_zero hr.ne')).mpr hf

theorem blow_integral (hr : 0 < r) (f : Profile N) :
    (∫ x, blow r f x) = r^(N:ℝ) * ∫ x, f x := by
  unfold blow
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,finrank_euclideanSpace_fin,
    Real.rpow_natCast,smul_eq_mul]

theorem blow_norm (hr : 0 < r) (x : Space N) : ‖r⁻¹ • x‖ = ‖x‖/r := by
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,div_eq_mul_inv,mul_comm]

theorem blow_local (hr : 0 < r) {x : Space N} (hx : ‖x‖ < 12*r) (β : ℝ) :
    ‖x‖^(-β) = r^(-β) * blow r (localPiece β) x := by
  have h : r⁻¹ • x ∈ ball (0:Space N) 12 :=
    mem_ball_zero_iff.mpr (by rw [blow_norm hr];exact (div_lt_iff₀ hr).mpr hx)
  rw [blow,localPiece,indicator_of_mem h,blow_norm hr,
    ← Real.mul_rpow hr.le (div_nonneg (norm_nonneg _) hr.le),mul_div_cancel₀ _ hr.ne']

theorem blow_far (hr : 0 < r) {x : Space N} (hx : r < ‖x‖) (β : ℝ) :
    ‖x‖^(-β) = r^(-β) * blow r (farPiece β) x := by
  have h : ‖r⁻¹ • x‖ ∈ Ioi (1:ℝ) :=
    mem_Ioi.mpr (by rw [blow_norm hr];exact (one_lt_div hr).mpr hx)
  rw [blow,farPiece,indicator_of_mem h,blow_norm hr,
    ← Real.mul_rpow hr.le (div_nonneg (norm_nonneg _) hr.le),mul_div_cancel₀ _ hr.ne']

theorem blow_box (hr : 0 < r) {x : Space N} (hx : ‖x‖ < 12*r) :
    blow r (box 12) x = 1 := by
  have h : r⁻¹ • x ∈ ball (0:Space N) 12 :=
    mem_ball_zero_iff.mpr (by rw [blow_norm hr];exact (div_lt_iff₀ hr).mpr hx)
  rw [blow,box,indicator_of_mem h,Pi.one_apply]

theorem int_ball (hf : MemLp f 2 (lebesgue N)) (r : ℝ) :
    IntegrableOn f (ball (0:Space N) r) volume := by
  have h : MemLp (box (N:=N) r) 2 volume :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet (1:ℝ)
      (Or.inr measure_ball_lt_top.ne)
  apply (integrable_indicator_iff measurableSet_ball).mp
  refine (h.integrable_mul hf).congr (.of_forall fun x => ?_)
  by_cases hx : x ∈ ball (0:Space N) r
  · rw [Pi.mul_apply,box,indicator_of_mem hx,Pi.one_apply,one_mul,indicator_of_mem hx]
  · rw [Pi.mul_apply,box,indicator_of_notMem hx,zero_mul,indicator_of_notMem hx]

theorem localMass_nn (hn : NonnegativeAE f) (r : ℝ) : 0 ≤ localMass f r :=
  integral_nonneg_of_ae (ae_restrict_of_ae hn)

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041

variable {N : ℕ} {p m γ D K r t : ℝ} {f : Profile N}


def AnnulusBound (N : ℕ) : Prop :=
  ∀ {γ D : ℝ}, 0 < γ → 0 ≤ D → ∃ K : ℝ, 1 ≤ K ∧ ∀ {p : ℝ},
    1 < p → 1 ≤ 2/p → ∀ {f : Profile N}, IsGlobalMaximizer N (2/p) f →
    Decay f γ D → ∀ {r t : ℝ}, 1 ≤ r → 0 < t → Above f r t →
      t^(2/p-1) * r^(N:ℝ) ≤ K * (r^(5*(N:ℝ)/4-γ) + localMass f r)

theorem centered_above (hc : centered f) :
    ∀ᵐ x ∂volume, Above f (‖x‖/4) (f x) := by
  obtain ⟨U,ha,he⟩ := hc
  filter_upwards [he] with x hx
  filter_upwards [he] with y hy
  intro h
  rw [hx,hy]
  exact ha (mem_Ici.mpr (norm_nonneg y)) (mem_Ici.mpr (norm_nonneg x)) (by linarith)

theorem Above.rough (ha : Above f (r/4) t) (hf : DensityClass N m f)
    (hr : 0 < r) (ht : 0 < t) : t^2 * (r^(N:ℝ) * unitVolume N) ≤ 1 := by
  have hi : Integrable (fun x => |f x|^2) volume := by
    change Integrable (fun x => |f x|^2) (lebesgue N)
    simpa only [Real.norm_eq_abs] using hf.memLp_two.integrable_norm_pow (p:=2) (by decide)
  have hle : ∀ᵐ x ∂volume, t^2*box r x ≤ |f x|^2 := by
    filter_upwards [ha] with x hx
    by_cases h : x ∈ ball (0 : Space N) r
    · have hh := hx (by linarith [mem_ball_zero_iff.mp h])
      rw [box,indicator_of_mem h,Pi.one_apply,mul_one,abs_of_pos (ht.trans_le hh)]
      exact pow_le_pow_left₀ ht.le hh _
    · rw [box,indicator_of_notMem h,mul_zero]
      exact sq_nonneg _
  have hh := integral_mono_ae ((box_int N r).const_mul (t^2)) hi hle
  have hv := box_integral N zero_lt_one hr
  rw [one_mul,volCoef,one_pow,one_mul,mul_comm] at hv
  rw [integral_const_mul,hv] at hh
  rw [← hf.moment_two]
  exact hh

def baseCoef (N : ℕ) : ℝ := Real.sqrt (1 / unitVolume N)

theorem baseCoef_pos (N : ℕ) : 0 < baseCoef N := Real.sqrt_pos.mpr (one_div_pos.mpr (unitVolume_pos _))

theorem base_decay (hf : DensityClass N m f) (hc : centered f) :
    Decay f ((N:ℝ)/2) (baseCoef N) := by
  filter_upwards [centered_above hc] with x hx
  intro hx'
  have hr := norm_pos_iff.mpr hx'
  have hv := unitVolume_pos N
  have hb := baseCoef_pos N
  by_cases ht : 0 < f x
  · apply le_of_sq_le_sq _ (mul_pos hb (Real.rpow_pos_of_pos hr _)).le
    rw [mul_pow,baseCoef,Real.sq_sqrt (one_div_pos.mpr hv).le,← Real.rpow_mul_natCast hr.le,
      show -((N:ℝ)/2)*↑(2:ℕ) = -(N:ℝ) by push_cast;ring,Real.rpow_neg hr.le,
      ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hr (N:ℝ)), le_div_iff₀ hv, mul_assoc]
    exact hx.rough hf hr ht
  · exact (le_of_not_gt ht).trans (mul_pos hb (Real.rpow_pos_of_pos hr _)).le


end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041

variable {N : ℕ} {p m γ D K r t : ℝ} {f : Profile N}


def baseMass (N : ℕ) := baseCoef N * ∫ x : Space N, localPiece ((N:ℝ)/2) x

theorem baseMass_nn (N : ℕ) : 0 ≤ baseMass N :=
  mul_nonneg (baseCoef_pos _).le (integral_nonneg (localPiece_nn _))

theorem coarse_mass_le (hN : 1 ≤ N) (hf : DensityClass N m f) (hc : centered f)
    (hr : 0 < r) : localMass f r ≤ baseMass N * r^((N:ℝ)/2) := by
  let _ : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hb := baseCoef_pos N
  have hne := (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hi := blow_int hr (localPiece_int hN (show (N:ℝ)/2 < N by linarith))
  rw [localMass,← integral_indicator measurableSet_ball]
  refine le_trans (integral_mono_ae
    ((int_ball hf.memLp_two _).integrable_indicator measurableSet_ball)
    (hi.const_mul (baseCoef N * r^(-((N:ℝ)/2)))) ?_) ?_
  · filter_upwards [hne,base_decay hf hc] with x hx hd
    by_cases h : x ∈ ball (0 : Space N) (12*r)
    · rw [indicator_of_mem h,mul_assoc,← blow_local hr (mem_ball_zero_iff.mp h)]
      exact hd hx
    · rw [indicator_of_notMem h]
      exact mul_nonneg (by positivity) (localPiece_nn _ _)
  · rw [integral_const_mul,blow_integral hr,baseMass]
    apply le_of_eq
    rw [mul_assoc,← mul_assoc (r^(-((N:ℝ)/2))),← Real.rpow_add hr,
      show -((N:ℝ)/2) + N = (N:ℝ)/2 by ring]
    ring

def maxMass (N : ℕ) (D : ℝ) :=
  baseMass N + D * ∫ x : Space N, farPiece (2*(N:ℝ)) x

theorem maxMass_nn (N : ℕ) (hD : 0 ≤ D) : 0 ≤ maxMass N D := by
  exact add_nonneg (baseMass_nn _) (mul_nonneg hD (integral_nonneg (farPiece_nn _)))

theorem refined_mass (hN : 1 ≤ N) (hf : DensityClass N m f) (hc : centered f)
    (hD : 0 ≤ D) (hd : Decay f (2*(N:ℝ)) D) :
    Integrable f volume ∧ (∫ x, f x) ≤ maxMass N D := by
  let _ : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hb := baseCoef_pos N
  have hne := (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hi := (localPiece_int hN (show (N:ℝ)/2 < N by linarith)).const_mul (baseCoef N)
  have hj := (farPiece_int hN (show (N:ℝ) < 2*(N:ℝ) by linarith)).const_mul D
  let E : Profile N := fun x => baseCoef N * localPiece ((N:ℝ)/2) x + D * farPiece (2*(N:ℝ)) x
  have he : Integrable E volume := hi.add hj
  have hp : ∀ᵐ x ∂volume, f x ≤ E x := by
    filter_upwards [hne,base_decay hf hc,hd] with x hx hl hu
    unfold E
    by_cases h : 1 < ‖x‖
    · apply le_add_of_nonneg_of_le (mul_nonneg hb.le (localPiece_nn _ _))
      rw [farPiece,indicator_of_mem (mem_Ioi.mpr h)]
      exact hu hx
    · apply le_add_of_le_of_nonneg _ (mul_nonneg hD (farPiece_nn _ _))
      rw [localPiece,indicator_of_mem (mem_ball_zero_iff.mpr (by linarith : ‖x‖ < 12))]
      exact hl hx
  have hfi : Integrable f volume := by
    refine he.mono' hf.memLp_two.aestronglyMeasurable ?_
    filter_upwards [hf.nonnegative,hp] with x hx h
    rwa [Real.norm_of_nonneg hx]
  refine ⟨hfi,(integral_mono_ae hfi he hp).trans_eq ?_⟩
  unfold E
  rw [integral_add hi hj,integral_const_mul,integral_const_mul]
  rfl


end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041

variable {N : ℕ} {p m γ D K r t : ℝ} {f : Profile N}


theorem power_at_most_one {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    x ^ a ≤ 1 + x := by
  rcases le_total x 1 with h|h
  · exact (Real.rpow_le_one hx.le h ha).trans (le_add_of_nonneg_right hx.le)
  · exact (Real.rpow_le_rpow_of_exponent_le h ha').trans (by rw [Real.rpow_one];linarith)

theorem sharpen_scalar {n C : ℝ} (hn : 0 < n) (hD : 0 ≤ D) (hC : 1 ≤ C)
    (hm : 1 ≤ m) (hm' : m ≤ 1+1/16) (hr : 0 < r) (ht : 0 < t)
    (hb : t ≤ D * (4*r)^(-(n/2)))
    (ha : 1 ≤ r → t^(m-1) ≤ C * r^(-(n/4))) :
    t ≤ ((1+D)*C^16*4^(2*n)) * (4*r)^(-(2*n)) := by
  have hc := zero_lt_one.trans_le hC
  have h4 : 0 < (4:ℝ) := by norm_num
  rw [Real.mul_rpow h4.le hr.le,← mul_assoc, mul_assoc ((1+D)*C^16),
      ← Real.rpow_add h4,add_neg_cancel,Real.rpow_zero,mul_one]
  rcases le_total r 1 with h|h
  · have hp : (4*r)^(-(n/2)) ≤ r^(-(2*n)) := by
      rw [Real.mul_rpow h4.le hr.le]
      apply le_trans (mul_le_of_le_one_left (Real.rpow_pos_of_pos hr _).le
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 4) (by linarith)))
      exact Real.rpow_le_rpow_of_exponent_ge hr h (by linarith)
    exact hb.trans (mul_le_mul ((show D ≤ 1+D by linarith).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hC))) hp
      (by positivity) (by positivity))
  · have hb' : t ≤ D := hb.trans (mul_le_of_le_one_right hD
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))
    have hp := pow_le_pow_left₀ (Real.rpow_pos_of_pos ht (m-1)).le (ha h) 16
    rw [mul_pow,← Real.rpow_mul_natCast ht.le,← Real.rpow_mul_natCast hr.le,
      show -(n/4)*↑(16:ℕ) = -(4*n) by push_cast;ring] at hp
    have hleft : t^(1-(m-1)*↑(16:ℕ)) ≤ 1+D := by
      refine (power_at_most_one ht (by push_cast;linarith) (by push_cast;linarith)).trans ?_
      linarith
    have hright := hp.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h (by linarith : -(4*n) ≤ -(2*n))) (by positivity))
    have hm' := mul_le_mul hleft hright (by positivity) (by positivity)
    rwa [← Real.rpow_add ht,sub_add_cancel,Real.rpow_one,← mul_assoc] at hm'

def sharpCoef (N : ℕ) (C : ℝ) := (1+baseCoef N)*C^16*4^(2*(N:ℝ))

theorem sharpCoef_nn (N : ℕ) (C : ℝ) : 0 ≤ sharpCoef N C := by
  have h := baseCoef_pos N
  unfold sharpCoef
  positivity

theorem sharpen_ineq (hN : 1 ≤ N) (hf : DensityClass N m f) (hc : centered f)
    (hK : 1 ≤ K) (hr : 1 ≤ r)
    (ha : t^(m-1) * r^(N:ℝ) ≤ K * (r^(5*(N:ℝ)/4-(N:ℝ)/2) + localMass f r)) :
    t^(m-1) ≤ K*(1+baseMass N) * r^(-((N:ℝ)/4)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hr' := zero_lt_one.trans_le hr
  have hmass := (coarse_mass_le hN hf hc hr').trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr (by linarith : (N:ℝ)/2 ≤ 5*(N:ℝ)/4-(N:ℝ)/2))
    (baseMass_nn N))
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hr' (N:ℝ))
  refine ha.trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmass)
    (zero_le_one.trans hK)) ?_)
  rw [mul_assoc (K*_ : ℝ),← Real.rpow_add hr',
    show -((N:ℝ)/4) + N = 5*(N:ℝ)/4-(N:ℝ)/2 by ring]
  exact le_of_eq (by ring)


end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041
variable {N : ℕ} {p m r t a C D γ : ℝ} {f g : Profile N}

theorem shell_mem (hr : 0 < r) (ha : 0 < a) (hf : NonnegativeAE f)
    (hs : Above f r (2*a)) {q : ℝ≥0∞} (hq : MemLp f q (lebesgue N)) :
    MemLp (subShell r a f) q (lebesgue N) := by
  apply hq.mono'
  · exact hq.aestronglyMeasurable.sub ((shell_cont N r).aestronglyMeasurable.const_mul _)
  filter_upwards [shell_goods hr ha hf hs] with x hx
  rw [Real.norm_of_nonneg hx.1]
  exact hx.2.1

theorem integrable_abs_m (hm : 0 < m) (hf : MemLp f (ENNReal.ofReal m) (lebesgue N)) :
    Integrable (absPow m f) volume := by
  have h := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hm.le] at h
  simp only [Real.norm_eq_abs] at h
  exact h

theorem shell_mass_pos (hm : 1 ≤ m) (hr : 0 < r) (ha : 0 < a) (hf : DensityClass N m f)
    (hs : Above f r (2*a)) : 0 < localLq m (subShell r a f) := by
  have hm' := zero_lt_one.trans_le hm
  have hfi := integrable_abs_m hm' hf.memLp_m
  have hgi := integrable_abs_m hm' (shell_mem hr ha hf.nonnegative hs hf.memLp_m)
  calc
    0 < (1/2:ℝ)^m * localLq m f := by rw [hf.moment_m];positivity
    _ ≤ _ := by
      unfold localLq lebesgue
      rw [← integral_const_mul]
      apply integral_mono_ae (hfi.const_mul _) hgi
      filter_upwards [shell_goods hr ha hf.nonnegative hs,hf.nonnegative] with x hx h
      unfold absPow
      rw [abs_of_nonneg hx.1,abs_of_nonneg h,← Real.mul_rpow (by norm_num) h]
      exact Real.rpow_le_rpow (by positivity) (by linarith [hx.2.2]) hm'.le

theorem shell_sq_lower (hr : 0 < r) (ha : 0 < a) (hf : DensityClass N m f)
    (hs : Above f r (2*a)) : 1/4 ≤ massL2 (subShell r a f) := by
  have hgi := (shell_mem hr ha hf.nonnegative hs hf.memLp_two).integrable_sq
  calc
    1/4 = 1/4 * massL2 f := by rw [hf.moment_two,mul_one]
    _ ≤ _ := by
      simp only [massL2,sq_abs]
      rw [← integral_const_mul]
      apply integral_mono_ae (hf.memLp_two.integrable_sq.const_mul _) hgi
      filter_upwards [shell_goods hr ha hf.nonnegative hs,hf.nonnegative] with x hx h
      nlinarith [hx.2.2]

theorem shell_sq_upper (hr : 0 < r) (ha : 0 < a) (hf : DensityClass N m f)
    (hs : Above f r (2*a)) : massL2 (subShell r a f) ≤ 1 := by
  have hgi := (shell_mem hr ha hf.nonnegative hs hf.memLp_two).integrable_sq
  rw [← hf.moment_two]
  simp only [massL2,sq_abs]
  apply integral_mono_ae hgi hf.memLp_two.integrable_sq
  filter_upwards [shell_goods hr ha hf.nonnegative hs] with x hx
  exact pow_le_pow_left₀ hx.1 hx.2.1 _

theorem rpow_mass_lower (hm : 1 ≤ m) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : v ≤ u) :
    (u-v)*u^(m-1) ≤ u^m - v^m := by
  have hδ := sub_nonneg.mpr hm
  have hl : ∀ w : ℝ, 0 ≤ w → w^m = w*w^(m-1) := by
    intro w hw
    have he := Real.rpow_add_of_nonneg hw (show (0:ℝ) ≤ 1 by norm_num) hδ
    rw [show (1:ℝ)+(m-1) = m by ring,Real.rpow_one] at he
    exact he
  rw [hl u hu,hl v hv,sub_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv h hδ) hv) _

theorem shell_mass_loss (hm : 1 ≤ m) (hr : 0 < r) (ha : 0 < a) (hf : DensityClass N m f)
    (hs : Above f r (2*a)) :
    a * (2*a)^(m-1) * (r^(N:ℝ) * shellMass N) ≤ 1 - localLq m (subShell r a f) := by
  have hm' := zero_lt_one.trans_le hm
  have hfi := integrable_abs_m hm' hf.memLp_m
  have hgi := integrable_abs_m hm' (shell_mem hr ha hf.nonnegative hs hf.memLp_m)
  conv_rhs => rw [← hf.moment_m]
  unfold localLq lebesgue
  rw [← shell_integral N hr,← integral_const_mul,← integral_sub hfi hgi]
  apply integral_mono_ae ((shell_int N hr).const_mul _) (hfi.sub hgi)
  filter_upwards [shell_goods hr ha hf.nonnegative hs,hf.nonnegative,hs] with x hx h ht
  simp only [Pi.sub_apply,absPow]
  rw [abs_of_nonneg hx.1,abs_of_nonneg h]
  refine le_trans ?_ (rpow_mass_lower hm h hx.1 hx.2.1)
  rw [subShell,sub_sub_cancel, mul_right_comm a]
  by_cases hx' : shell r x = 0
  · simp only [hx',mul_zero,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (ht (shell_support hr hx').2) (sub_nonneg.mpr hm))
    (mul_nonneg ha.le (shell_nn _ _))

theorem decay_le (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hd : Decay f γ D) :
    ∀ᵐ x ∂volume, ∀ s : ℝ, 0 < s → s ≤ ‖x‖ → f x ≤ D*s^(-γ) := by
  filter_upwards [hd] with x hx
  intro s hs h
  exact (hx (norm_pos_iff.mp (hs.trans_le h))).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs h (neg_nonpos.mpr hγ)) hD)

theorem shell_sq_loss (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hd : Decay f γ D) (hr : 0 < r)
    (ha : 0 < a) (hf : DensityClass N m f) (hs : Above f r (2*a)) :
    1 - massL2 (subShell r a f) ≤ 2*a*(D*r^(-γ)) * (volCoef N 4 * r^(N:ℝ)) := by
  have hfi := hf.memLp_two.integrable_sq
  have hgi := (shell_mem hr ha hf.nonnegative hs hf.memLp_two).integrable_sq
  conv_lhs => rw [← hf.moment_two]
  simp only [massL2,lebesgue,sq_abs] at hfi hgi ⊢
  rw [← box_integral N (show (0:ℝ)<4 by norm_num) hr,← integral_const_mul,← integral_sub hfi hgi]
  apply integral_mono_ae (hfi.sub hgi) ((box_int N _).const_mul _)
  filter_upwards [decay_le hγ hD hd,hf.nonnegative] with x hx h
  simp only [Pi.sub_apply]
  by_cases hx0 : shell r x = 0
  · rw [subShell,hx0,mul_zero,sub_zero,sub_self]
    exact mul_nonneg (by positivity) (box_nn _ _)
  obtain ⟨h₁,h₂⟩ := shell_support hr hx0
  have h₃ := hx r hr (by linarith)
  rw [subShell,box,indicator_of_mem (mem_ball_zero_iff.mpr h₂),Pi.one_apply,mul_one]
  have h₄ := mul_le_of_le_one_right ha.le (shell_le r x)
  nlinarith [mul_le_mul_of_nonneg_right h₄ h, mul_le_mul_of_nonneg_left h₃ ha.le,
    sq_nonneg (a*shell r x)]

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041
variable {N : ℕ} {p m r t a C D γ : ℝ} {f g : Profile N}

theorem shell_separate (hr : 1 ≤ r) {x y : Space N} (hl : ‖x-y‖ < 1)
    (h : shell r x ≠ shell r y) : r < ‖x‖ ∧ ‖x‖ < 5*r := by
  have hr' := zero_lt_one.trans_le hr
  by_cases hx : shell r x = 0
  · have hy : shell r y ≠ 0 := by rw [hx] at h; exact h.symm
    obtain ⟨h₁,h₂⟩ := shell_support hr' hy
    have hb := abs_lt.mp ((abs_norm_sub_norm_le x y).trans_lt hl)
    constructor <;> linarith
  · obtain ⟨h₁,h₂⟩ := shell_support hr' hx
    constructor <;> linarith

theorem shell_diff_sq (hr : 1 ≤ r) (ha : 0 < a) {x y : Space N} (hl : ‖x-y‖ < 1)
    (hC : 0 ≤ C) (hx : 0 ≤ subShell r a f x) (hy : 0 ≤ subShell r a f y)
    (hx' : subShell r a f x ≤ f x) (hy' : subShell r a f y ≤ f y)
    (hfx : r ≤ ‖x‖ → f x ≤ C) (hfy : r ≤ ‖y‖ → f y ≤ C) :
    (subShell r a f x - subShell r a f y)^2 - (f x-f y)^2 ≤
      4*a*‖x-y‖*C * box (5*r) x := by
  by_cases he : shell r x = shell r y
  · rw [subShell,subShell,he,sub_sub_sub_cancel_right,sub_self]
    exact mul_nonneg (by positivity) (box_nn _ _)
  obtain ⟨hhx,h₁⟩ := shell_separate hr hl he
  have hhy := (shell_separate hr (show ‖y-x‖ < 1 by rwa [norm_sub_rev]) (Ne.symm he)).1
  have h₂ := hfx hhx.le
  have h₃ := hfy hhy.le
  have h₄ : |subShell r a f x - subShell r a f y + (f x-f y)| ≤ 4*C :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have h₅ : |subShell r a f x - subShell r a f y - (f x-f y)| ≤ a*‖x-y‖ := by
    rw [show subShell r a f x - subShell r a f y - (f x-f y) =
      -(a*(shell r x-shell r y)) by unfold subShell;ring,abs_neg,abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (shell_lip hr x y) ha.le
  rw [box,indicator_of_mem (mem_ball_zero_iff.mpr h₁),Pi.one_apply,mul_one,sq_sub_sq]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_mul h₄ h₅ (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem safe_translate {P : Space N → Prop} (h : ∀ᵐ x ∂volume, P x) (z : Space N) :
    ∀ᵐ x ∂volume, P (x-z) :=
  (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae h

theorem err_sq (hf : MemLp f 2 (lebesgue N)) (z : Space N) :
    Integrable (fun x => (f x - f (x-z))^2) volume :=
  (hf.sub (memLp_translate hf z)).integrable_sq

theorem shell_err (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hd : Decay f γ D) (hr : 1 ≤ r)
    (ha : 0 < a) (hf : DensityClass N m f) (hs : Above f r (2*a))
    {z : Space N} (hz : ‖z‖ < 1) :
    translationError (subShell r a f) z - translationError f z ≤
      4*a*‖z‖*(D*r^(-γ)) * (volCoef N 5 * r^(N:ℝ)) := by
  have hr' := zero_lt_one.trans_le hr
  have hfi := err_sq hf.memLp_two z
  have hgi := err_sq (shell_mem hr' ha hf.nonnegative hs hf.memLp_two) z
  simp only [translationError,massL2,sq_abs,Pi.sub_apply,TfcTf000.translate,lebesgue]
  rw [← box_integral N (show (0:ℝ)<5 by norm_num) hr',← integral_const_mul,
    ← integral_sub hgi hfi]
  apply integral_mono_ae (hgi.sub hfi) ((box_int N _).const_mul _)
  have hgood := shell_goods hr' ha hf.nonnegative hs
  have hdec := decay_le hγ hD hd
  filter_upwards [hgood,safe_translate hgood z,hdec,safe_translate hdec z] with x hx hy hx' hy'
  have h : ‖x-(x-z)‖ = ‖z‖ := by rw [sub_sub_cancel]
  have ht := shell_diff_sq hr ha (h.trans_lt hz) (by positivity : 0 ≤ D*r^(-γ))
    hx.1 hy.1 hx.2.1 hy.2.1 (hx' r hr') (hy' r hr')
  rw [h] at ht
  exact ht

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041
variable {N : ℕ} {p m r t a C D γ : ℝ} {f g : Profile N}

def cross (r : ℝ) (f : Profile N) (z : Space N) := ∫ x, shell r x * f (x-z)

theorem shell_lp_two (N : ℕ) (hr : 0 < r) : MemLp (shell (N:=N) r) 2 volume := by
  have h : MemLp (box (N:=N) (4*r)) 2 volume :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet (1:ℝ)
      (Or.inr measure_ball_lt_top.ne)
  refine h.mono' (shell_cont N r).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (shell_nn r x)]
  by_cases hx : shell r x = 0
  · rw [hx];exact box_nn _ _
  · rw [box,indicator_of_mem (mem_ball_zero_iff.mpr (shell_support hr hx).2)]
    exact shell_le _ _

theorem cross_int (hr : 0 < r) (hf : MemLp f 2 (lebesgue N)) (z : Space N) :
    Integrable (fun x => shell r x * f (x-z)) volume :=
  (shell_lp_two N hr).integrable_mul (memLp_translate hf z)

theorem cross_rev (r : ℝ) (f : Profile N) (z : Space N) :
    (∫ x, shell r (x-z) * f x) = cross r f (-z) := by
  unfold cross
  have he := integral_sub_right_eq_self (μ:=volume) (fun y => shell r y * f (y+z)) z
  simpa only [sub_add_cancel,sub_neg_eq_add] using he

theorem cross_corr (hr : 0 < r) (ha : 0 < a) (hf : DensityClass N m f)
    (hs : Above f r (2*a)) (z : Space N) :
    correlation f z - correlation (subShell r a f) z ≤
      a * (cross r f z + cross r f (-z)) := by
  have hfi := correlation_integrable hf.memLp_two z
  have hgi := correlation_integrable (shell_mem hr ha hf.nonnegative hs hf.memLp_two) z
  have hc := cross_int hr hf.memLp_two z
  have hc' : Integrable (fun x => shell r (x-z)*f x) volume :=
    (memLp_translate (shell_lp_two N hr) z).integrable_mul hf.memLp_two
  rw [← cross_rev,cross,correlation,correlation]
  unfold lebesgue at hfi hgi ⊢
  rw [← integral_sub hfi hgi,← integral_add hc hc',← integral_const_mul]
  refine integral_mono_ae (hfi.sub hgi) ((hc.add hc').const_mul _) (.of_forall fun x => ?_)
  simp only [subShell]
  nlinarith [mul_nonneg (sq_nonneg a) (mul_nonneg (shell_nn r x) (shell_nn r (x-z)))]

theorem cross_small (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hd : Decay f γ D) (hr : 0 < r)
    (hf : MemLp f 2 (lebesgue N)) {z : Space N} (hz : ‖z‖ < r) :
    cross r f z ≤ (D*r^(-γ)) * (r^(N:ℝ) * shellMass N) := by
  rw [← shell_integral N hr,← integral_const_mul]
  apply integral_mono_ae (cross_int hr hf z) ((shell_int N hr).const_mul _)
  filter_upwards [safe_translate (decay_le hγ hD hd) z] with x hx
  by_cases he : shell r x = 0
  · simp only [he,zero_mul,mul_zero,le_refl]
  rw [mul_comm (shell r x)]
  exact mul_le_mul_of_nonneg_right
    (hx r hr (by linarith [(shell_support hr he).1,norm_sub_norm_le x z])) (shell_nn _ _)

theorem cross_middle (hr : 0 < r) (hf : MemLp f 2 (lebesgue N)) (hn : NonnegativeAE f)
    {z : Space N} (hz : ‖z‖ < 8*r) :
    cross r f z ≤ localMass f r := by
  have hi := (integrable_indicator_iff measurableSet_ball).mpr (int_ball hf (12*r))
  rw [localMass,← integral_indicator measurableSet_ball,← integral_sub_right_eq_self _ z]
  apply integral_mono_ae (cross_int hr hf z)
    ((measurePreserving_sub_right volume z).integrable_comp_of_integrable hi)
  filter_upwards [safe_translate hn z] with x hx
  change shell r x * f (x-z) ≤ (ball (0:Space N) (12*r)).indicator f (x-z)
  by_cases he : shell r x = 0
  · rw [he,zero_mul]
    by_cases ht : x-z ∈ ball (0:Space N) (12*r)
    · rw [indicator_of_mem ht];exact hx
    rw [indicator_of_notMem ht]
  have h : x-z ∈ ball (0:Space N) (12*r) :=
    mem_ball_zero_iff.mpr (by linarith [(shell_support hr he).2,norm_sub_le x z])
  rw [indicator_of_mem h]
  exact mul_le_of_le_one_left hx (shell_le _ _)

theorem cross_large (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hd : Decay f γ D) (hr : 0 < r)
    (hf : MemLp f 2 (lebesgue N)) {z : Space N} (hz : 8*r ≤ ‖z‖) :
    cross r f z ≤ D * (capFactor γ * ‖z‖^(-γ)) * (r^(N:ℝ) * shellMass N) := by
  rw [← shell_integral N hr,← integral_const_mul]
  apply integral_mono_ae (cross_int hr hf z) ((shell_int N hr).const_mul _)
  filter_upwards [safe_translate (decay_le hγ hD hd) z] with x hx
  by_cases he : shell r x = 0
  · simp only [he,zero_mul,mul_zero,le_refl]
  have hz' : 0 < ‖z‖ := by linarith
  have ht := norm_sub_norm_le z x
  rw [norm_sub_rev] at ht
  rw [mul_comm (shell r x),capFactor,← Real.mul_rpow (by norm_num) hz'.le]
  exact mul_le_mul_of_nonneg_right
    (hx _ (by positivity) (by linarith [(shell_support hr he).2])) (shell_nn _ _)

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041
variable {N : ℕ} {p m r t a C D γ : ℝ} {f g : Profile N}

def crossMajor (γ D r : ℝ) (f : Profile N) (z : Space N) : ℝ :=
  (D*r^(-γ)) * (r^(N:ℝ) * shellMass N) * r^(-(3*(N:ℝ)/4)) *
    blow r (localPiece (3*(N:ℝ)/4)) z +
  localMass f r * r^(-(N:ℝ)) * blow r (box 12) z +
  D * capFactor γ * (r^(N:ℝ)*shellMass N) * r^(-((N:ℝ)+γ)) * blow r (farPiece ((N:ℝ)+γ)) z

theorem cross_kernel (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hd : Decay f γ D)
    (hr : 0 < r) (hf : MemLp f 2 (lebesgue N)) (hn : NonnegativeAE f)
    {z w : Space N} (hw : ‖w‖ = ‖z‖) :
    criticalFarKernel N 0 z * cross r f w ≤ crossMajor γ D r f z := by
  have hN' : (0:ℝ) ≤ N := by positivity
  have hS := shellMass_pos hN
  have hC := capFactor_pos γ
  have hM := localMass_nn hn r
  have h₁ := mul_nonneg (show 0 ≤ (D*r^(-γ)) * (r^(N:ℝ) * shellMass N) * r^(-(3*(N:ℝ)/4))
      by positivity) (localPiece_nn (3*(N:ℝ)/4) (r⁻¹ • z))
  have h₂ := mul_nonneg (show 0 ≤ localMass f r * r^(-(N:ℝ)) by positivity) (box_nn 12 (r⁻¹ • z))
  have h₃ := mul_nonneg (show 0 ≤ D * capFactor γ * (r^(N:ℝ)*shellMass N) * r^(-((N:ℝ)+γ))
      by positivity) (farPiece_nn ((N:ℝ)+γ) (r⁻¹ • z))
  by_cases hz : ‖z‖ < 1
  · have hm : z ∉ (ball (0:Space N) 1)ᶜ := notMem_compl_iff.mpr (mem_ball_zero_iff.mpr hz)
    rw [criticalFarKernel,indicator_of_notMem hm,zero_mul]
    exact add_nonneg (add_nonneg h₁ h₂) h₃
  have hzp := zero_lt_one.trans_le (not_lt.mp hz)
  have hm : z ∈ (ball (0:Space N) 1)ᶜ := mt mem_ball_zero_iff.mp hz
  rw [criticalFarKernel,indicator_of_mem hm,zero_sub]
  by_cases hs : ‖z‖ < r
  · refine le_trans ?_ ((le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃))
    have hlow := cross_small hγ hD hd hr hf (hw.trans_lt hs)
    have hk := Real.rpow_le_rpow_of_exponent_le (not_lt.mp hz)
      (by linarith : -(N:ℝ) ≤ -(3*(N:ℝ)/4))
    refine le_trans (mul_le_mul_of_nonneg_left hlow (by positivity)) ?_
    refine le_trans (mul_le_mul_of_nonneg_right hk (by positivity)) (le_of_eq ?_)
    rw [blow_local hr (show ‖z‖ < 12*r by linarith) (3*(N:ℝ)/4)]
    unfold blow
    ring
  by_cases ht : ‖z‖ < 8*r
  · refine le_trans ?_ ((le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right h₃))
    have hmid := cross_middle hr hf hn (hw.trans_lt ht)
    have hk := Real.rpow_le_rpow_of_nonpos hr (not_lt.mp hs) (neg_nonpos.mpr hN')
    refine le_trans (mul_le_mul_of_nonneg_left hmid (by positivity)) ?_
    refine le_trans (mul_le_mul_of_nonneg_right hk hM) (le_of_eq ?_)
    change _ = localMass f r * r^(-(N:ℝ)) * blow r (box 12) z
    rw [blow_box hr (show ‖z‖ < 12*r by linarith),mul_one,mul_comm]
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg h₁ h₂))
  have hbig := cross_large hγ hD hd hr hf ((not_lt.mp ht).trans_eq hw.symm)
  rw [hw] at hbig
  refine le_trans (mul_le_mul_of_nonneg_left hbig (by positivity)) (le_of_eq ?_)
  calc
    _ = D * capFactor γ * (r^(N:ℝ)*shellMass N) * ‖z‖^(-((N:ℝ)+γ)) := by
      rw [neg_add,Real.rpow_add hzp]
      ring
    _ = _ := by
      rw [blow_far hr (show r < ‖z‖ by linarith) ((N:ℝ)+γ),← mul_assoc]

theorem corr_loss_point (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hd : Decay f γ D)
    (hr : 0 < r) (ha : 0 < a) (hf : DensityClass N m f) (hs : Above f r (2*a))
    (z : Space N) :
    criticalFarKernel N 0 z * correlation f z -
    criticalFarKernel N 0 z * correlation (subShell r a f) z ≤
    2*a*crossMajor γ D r f z := by
  have h₁ := cross_kernel hN hγ hD hd hr hf.memLp_two hf.nonnegative
    (show ‖z‖ = ‖z‖ by rfl)
  have h₂ := cross_kernel hN hγ hD hd hr hf.memLp_two hf.nonnegative (norm_neg z)
  have h₃ := mul_le_mul_of_nonneg_left (cross_corr hr ha hf hs z) (criticalFarKernel_nonneg N 0 z)
  rw [← mul_sub]
  exact h₃.trans (by nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) ha.le])

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041
variable {N : ℕ} {p m r t a C D γ : ℝ} {f g : Profile N}

def growth (γ r : ℝ) (f : Profile N) := r^(5*(N:ℝ)/4-γ) + localMass f r
def farRank (N : ℕ) (γ D : ℝ) :=
  D * shellMass N * (∫ z : Space N, localPiece (3*(N:ℝ)/4) z) +
  (∫ z : Space N, box 12 z) +
  D * capFactor γ * shellMass N * (∫ z : Space N, farPiece ((N:ℝ)+γ) z)

theorem farRank_nn (hN : 1 ≤ N) (γ : ℝ) (hD : 0 ≤ D) : 0 ≤ farRank N γ D := by
  have hS := shellMass_pos hN
  have hC := capFactor_pos γ
  unfold farRank
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (integral_nonneg (localPiece_nn _)))
    (integral_nonneg (box_nn _))) (mul_nonneg (by positivity) (integral_nonneg (farPiece_nn _)))

theorem growth_pos (hr : 0 < r) (hn : NonnegativeAE f) (γ : ℝ) : 0 < growth γ r f := by
  exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hr _) (localMass_nn hn r)

theorem growth_rpow (hr : 1 ≤ r) (hn : NonnegativeAE f) (γ : ℝ) :
    r^(N:ℝ)*r^(-γ) ≤ growth γ r f := by
  rw [← Real.rpow_add (zero_lt_one.trans_le hr)]
  have hN : (0:ℝ) ≤ N := by positivity
  exact (Real.rpow_le_rpow_of_exponent_le hr (by linarith : (N:ℝ)+(-γ) ≤ 5*(N:ℝ)/4-γ)).trans
    (le_add_of_nonneg_right (localMass_nn hn r))

theorem crossMajor_sum (hN : 1 ≤ N) (hγ : 0 < γ) (D : ℝ) (hr : 0 < r) (f : Profile N) :
    Integrable (crossMajor γ D r f) volume ∧
    (∫ z, crossMajor γ D r f z) =
      D * shellMass N * (∫ z : Space N, localPiece (3*(N:ℝ)/4) z) * r^(5*(N:ℝ)/4-γ) +
      (∫ z : Space N, box 12 z)*localMass f r +
      D * capFactor γ * shellMass N * (∫ z : Space N, farPiece ((N:ℝ)+γ) z) *
        (r^(N:ℝ)*r^(-γ)) := by
  have hN' : (0:ℝ)<N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have h₁ := (blow_int hr (localPiece_int hN (by linarith : 3*(N:ℝ)/4 < N))).const_mul
    ((D*r^(-γ)) * (r^(N:ℝ) * shellMass N) * r^(-(3*(N:ℝ)/4)))
  have h₂ := (blow_int hr (box_int N 12)).const_mul (localMass f r * r^(-(N:ℝ)))
  have h₃ := (blow_int hr (farPiece_int hN (by linarith : (N:ℝ) < (N:ℝ)+γ))).const_mul
    (D * capFactor γ * (r^(N:ℝ)*shellMass N) * r^(-((N:ℝ)+γ)))
  refine ⟨(h₁.add h₂).add h₃,?_⟩
  have h₁₂ : Integrable (fun z : Space N =>
      (D*r^(-γ)) * (r^(N:ℝ) * shellMass N) * r^(-(3*(N:ℝ)/4)) *
        blow r (localPiece (3*(N:ℝ)/4)) z +
      localMass f r * r^(-(N:ℝ)) * blow r (box 12) z) volume := h₁.add h₂
  unfold crossMajor
  rw [integral_add h₁₂ h₃,integral_add h₁ h₂]
  simp only [integral_const_mul,blow_integral hr]
  have he : r^(5*(N:ℝ)/4-γ) = r^(-γ) * r^(N:ℝ) * r^(-(3*(N:ℝ)/4)) * r^(N:ℝ) := by
    simp only [← Real.rpow_add hr]
    congr 1
    ring
  have he' : r^(-(N:ℝ))*r^(N:ℝ)=1 := by rw [← Real.rpow_add hr,neg_add_cancel,Real.rpow_zero]
  have he'' : r^(-((N:ℝ)+γ))*r^(N:ℝ) = r^(-γ) := by
    rw [← Real.rpow_add hr,neg_add,add_right_comm,neg_add_cancel,zero_add]
  congr 1
  · congr 1
    · rw [he]; ring
    · calc
        _ = ((∫ z : Space N, box 12 z)*localMass f r) * (r^(-(N:ℝ))*r^(N:ℝ)) := by ring
        _ = _ := by rw [he',mul_one]
  · calc
      _ = D * capFactor γ * shellMass N * (∫ z : Space N, farPiece ((N:ℝ)+γ) z) *
          (r^(N:ℝ)*(r^(-((N:ℝ)+γ))*r^(N:ℝ))) := by ring
      _ = _ := by rw [he'']

theorem crossMajor_le (hN : 1 ≤ N) (hγ : 0 < γ) (hD : 0 ≤ D) (hr : 1 ≤ r)
    (hn : NonnegativeAE f) :
    (∫ z, crossMajor γ D r f z) ≤ farRank N γ D * growth γ r f := by
  have hr' := zero_lt_one.trans_le hr
  have hS := shellMass_pos hN
  have hC := capFactor_pos γ
  rw [(crossMajor_sum hN hγ D hr' f).2,farRank,add_mul,add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (localMass_nn hn r))
      (mul_nonneg (by positivity) (integral_nonneg (localPiece_nn _)))
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      (integral_nonneg (box_nn _))
  · exact mul_le_mul_of_nonneg_left (growth_rpow hr hn γ)
      (mul_nonneg (by positivity) (integral_nonneg (farPiece_nn _)))

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041
variable {N : ℕ} {p m r t a C D γ : ℝ} {f g : Profile N}

def nearRank (N : ℕ) : ℝ := ∫ z : Space N, localPiece ((N:ℝ)-1) z

theorem nearRank_nn (N : ℕ) : 0 ≤ nearRank N :=
  integral_nonneg (localPiece_nn _)

theorem shell_near_point (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hd : Decay f γ D)
    (hr : 1 ≤ r) (ha : 0 < a) (hf : DensityClass N m f) (hs : Above f r (2*a)) :
    ∀ᵐ z ∂volume, nearIntegrand (subShell r a f) z ≤ nearIntegrand f z +
      (4*a*(D*r^(-γ)) * (volCoef N 5 * r^(N:ℝ))) * localPiece ((N:ℝ)-1) z := by
  let _ : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hv := volCoef_pos N (by norm_num : (0:ℝ)<5)
  have hr' := zero_lt_one.trans_le hr
  filter_upwards [volume.ae_ne (0:Space N)] with z hz
  have hzp := norm_pos_iff.mpr hz
  by_cases h : ‖z‖ < 1
  · have hm := mem_ball_zero_iff.mpr h
    have hm' := mem_ball_zero_iff.mpr (show ‖z‖ < 12 by linarith)
    rw [nearIntegrand,nearIntegrand,criticalNearKernel,indicator_of_mem hm,
      localPiece,indicator_of_mem hm',← sub_le_iff_le_add',← mul_sub]
    refine le_trans (mul_le_mul_of_nonneg_left (shell_err hγ hD hd hr ha hf hs h)
      (Real.rpow_nonneg (norm_nonneg _) _)) (le_of_eq ?_)
    rw [show -((N:ℝ)-1) = (0-(N:ℝ))+1 by ring,Real.rpow_add hzp,Real.rpow_one]
    ring
  · have hm : z ∉ ball (0:Space N) 1 := mt mem_ball_zero_iff.mp h
    rw [nearIntegrand,nearIntegrand,criticalNearKernel,indicator_of_notMem hm,zero_mul,zero_mul,
      zero_add]
    exact mul_nonneg (by positivity) (localPiece_nn _ _)

theorem shell_near (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hd : Decay f γ D)
    (hr : 1 ≤ r) (ha : 0 < a) (hf : DensityClass N m f) (hs : Above f r (2*a))
    (hn : FiniteNearForm f) :
    FiniteNearForm (subShell r a f) ∧
    nearTranslationIntegral 0 (subShell r a f) - nearTranslationIntegral 0 f ≤
      (4*a*(D*r^(-γ)) * (volCoef N 5 * r^(N:ℝ))) * nearRank N := by
  have hli := localPiece_int hN (by linarith : (N:ℝ)-1 < N)
  have hmaj := shell_near_point hN hγ hD hd hr ha hf hs
  let c := 4*a*(D*r^(-γ)) * (volCoef N 5 * r^(N:ℝ))
  have hf' : Integrable (nearIntegrand f) volume := hn
  have hg₂ := shell_mem (zero_lt_one.trans_le hr) ha hf.nonnegative hs hf.memLp_two
  have hgi : Integrable (nearIntegrand (subShell r a f)) volume := by
    apply (hf'.add (hli.const_mul c)).mono'
    · exact (((measurable_norm.pow_const _).indicator measurableSet_ball).mul
        (continuous_translationError hg₂).measurable).aestronglyMeasurable
    filter_upwards [hmaj] with z hz
    rw [nearIntegrand,Real.norm_of_nonneg (criticalNearIntegrand_nonneg 0 _ z)]
    exact hz
  refine ⟨hgi,?_⟩
  have h := integral_mono_ae hgi (hf'.add (hli.const_mul c)) hmaj
  simp only [Pi.add_apply] at h
  rw [integral_add hf' (hli.const_mul c), integral_const_mul] at h
  exact sub_le_iff_le_add'.mpr h

theorem shell_raw (hN : 1 ≤ N) (hm : 1 ≤ 2/p) (hγ : 0 ≤ γ) (hD : 0 ≤ D)
    (hd : Decay f γ D) (hr : 1 ≤ r) (ha : 0 < a)
    (hf : IsGlobalMaximizer N (2/p) f) (hs : Above f r (2*a)) :
    Raw p (subShell r a f) := by
  have hr' := zero_lt_one.trans_le hr
  exact ⟨(shell_goods hr' ha hf.1.nonnegative hs).mono (fun _ h => h.1),
    shell_mem hr' ha hf.1.nonnegative hs hf.1.memLp_m,
    shell_mem hr' ha hf.1.nonnegative hs hf.1.memLp_two,
    shell_mass_pos hm hr' ha hf.1 hs,
    lt_of_lt_of_le (by norm_num) (shell_sq_lower hr' ha hf.1 hs),
    (shell_near hN hγ hD hd hr ha hf.1 hs hf.2.1).1⟩

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041
variable {N : ℕ} {p m r t a C D γ : ℝ} {f g : Profile N}

theorem far_integrable_sub (hN : 1 ≤ N) (hp : 1 < p) (hr : 0 < r)
    (ha : 0 < a) (hf : DensityClass N (2/p) f) (hs : Above f r (2*a)) :
    Integrable (fun z => criticalFarKernel N 0 z * correlation (subShell r a f) z)
      (lebesgue N) := by
  have hg := shell_mem hr ha hf.nonnegative hs hf.memLp_two
  have he := shell_goods hr ha hf.nonnegative hs
  have hg' : NonnegativeAE (subShell r a f) := he.mono (fun _ h => h.1)
  apply (full_class_far_integrable hN hp hf).mono'
  · exact ((criticalFarKernel_measurable N 0).mul
      (continuous_correlation hg).measurable).aestronglyMeasurable
  refine .of_forall fun z => ?_
  have hk := criticalFarKernel_nonneg N 0 z
  rw [Real.norm_of_nonneg (mul_nonneg hk (correlation_nonneg hg' z))]
  apply mul_le_mul_of_nonneg_left _ hk
  apply integral_mono_ae (correlation_integrable hg z) (correlation_integrable hf.memLp_two z)
  filter_upwards [he,safe_translate he z] with x hx hy
  exact mul_le_mul hx.2.1 hy.2.1 hy.1 (hx.1.trans hx.2.1)

theorem shell_far (hN : 1 ≤ N) (hp : 1 < p) (hγ : 0 < γ) (hD : 0 ≤ D) (hd : Decay f γ D)
    (hr : 1 ≤ r) (ha : 0 < a) (hf : DensityClass N (2/p) f) (hs : Above f r (2*a)) :
    farCorrelationIntegral 0 f - farCorrelationIntegral 0 (subShell r a f) ≤
      2*a*(farRank N γ D * growth γ r f) := by
  have hr' := zero_lt_one.trans_le hr
  have h₁ := full_class_far_integrable hN hp hf
  have h₂ := far_integrable_sub hN hp hr' ha hf hs
  have h₃ := (crossMajor_sum hN hγ D hr' f).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (crossMajor_le hN hγ hD hr hf.nonnegative) (show 0 ≤ 2*a by positivity))
  rw [farCorrelationIntegral,farCorrelationIntegral,← integral_sub h₁ h₂,← integral_const_mul]
  exact integral_mono_ae (h₁.sub h₂) (h₃.const_mul _) (.of_forall
    (corr_loss_point hN hγ.le hD hd hr' ha hf hs))

theorem shell_moments (hN : 1 ≤ N) (hp : 1 < p) (hγ : 0 < γ) (hD : 0 ≤ D)
    (hd : Decay f γ D) (hr : 1 ≤ r) (ha : 0 < a) (hf : IsGlobalMaximizer N (2/p) f)
    (hs : Above f r (2*a)) :
    1-massL2 (subShell r a f) ≤ (2*D*volCoef N 4) * (a*growth γ r f) ∧
    nearTranslationIntegral 0 (subShell r a f) - nearTranslationIntegral 0 f ≤
      (4*D*volCoef N 5*nearRank N) * (a*growth γ r f) ∧
    farCorrelationIntegral 0 f - farCorrelationIntegral 0 (subShell r a f) ≤
      (2*farRank N γ D) * (a*growth γ r f) := by
  have hr' := zero_lt_one.trans_le hr
  have hgv := growth_rpow hr hf.1.nonnegative γ
  have h4 := volCoef_pos N (by norm_num : (0:ℝ)<4)
  have h5 := volCoef_pos N (by norm_num : (0:ℝ)<5)
  have hn := nearRank_nn N
  refine ⟨(shell_sq_loss hγ.le hD hd hr' ha hf.1 hs).trans ?_,
    (shell_near hN hγ.le hD hd hr ha hf.1 hs hf.2.1).2.trans ?_,
    (shell_far hN hp hγ hD hd hr ha hf.1 hs).trans_eq (by ring)⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hgv ha.le) (show 0 ≤ 2*D*volCoef N 4 by positivity))
    ring
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hgv ha.le) (show 0 ≤ 4*D*volCoef N 5*nearRank N by positivity))
    ring

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041
variable {N : ℕ} {p m r t a C D γ : ℝ} {f g : Profile N}

theorem log_extract {A B Jg Jf d : ℝ} (hp : 1 < p) (hd : 0 < d) (hA : 0 < A)
    (hA' : A ≤ 1) (hB : 1/4 ≤ B)
    (hcmp : Jg/B + (Real.log B - p * Real.log A) / d ≤ Jf) :
    1/4*(1-A) ≤ d*(B*Jf-Jg)+(1-B) := by
  have hB' : 0 < B := by linarith
  have hlogB := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hB') hB'.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ hB'.ne'] at hlogB
  have hlogA := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hA)
    (show 0 ≤ B*p by positivity)
  have hA₁ := mul_le_mul_of_nonneg_right
    (hB.trans (le_mul_of_one_le_right hB'.le hp.le)) (sub_nonneg.mpr hA')
  have haux := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ hd).mp ((le_sub_iff_add_le').mpr hcmp)) hB'.le
  have heq : B*((Jf-Jg/B)*d) = d*(B*Jf-Jg) := by field_simp
  rw [heq] at haux
  linarith only [hA₁,hlogA,hlogB,haux]

theorem ball_lower (hN : 1 ≤ N) (hp : 1 < p) (hf : IsGlobalMaximizer N (2/p) f) :
    criticalForm (ballTrial N) ≤ criticalForm f := by
  have hd : DensityClass N (2/p) (ballTrial N) :=
    ⟨ballTrial_nonnegativeAE N,ballTrial_memLp _ _,ballTrial_memLp _ _,
      ballTrial_localLq hN (by positivity),ballTrial_massL2 hN⟩
  have hn : FiniteNearForm (ballTrial N) := ballTrial_zero_near_integrable hN
  have hh := hf.2.2 _ hd
  rw [extendedEnergy_eq_coe hn,extendedEnergy_eq_coe hf.2.1] at hh
  exact_mod_cast hh

def cmpRank (N : ℕ) (γ D : ℝ) :=
  |firstCoefficient N - criticalForm (ballTrial N)| * (2*D*volCoef N 4) +
    (4*D*volCoef N 5*nearRank N)/(2*sphereCoefficient N) +
    (2*farRank N γ D)/sphereCoefficient N

theorem cmpRank_nn (hN : 1 ≤ N) (γ : ℝ) (hD : 0 ≤ D) : 0 ≤ cmpRank N γ D := by
  have h4 := volCoef_pos N (by norm_num : (0:ℝ)<4)
  have h5 := volCoef_pos N (by norm_num : (0:ℝ)<5)
  have hn := nearRank_nn N
  have hF := farRank_nn hN γ hD
  have hσ := sphereCoefficient_pos hN
  unfold cmpRank
  positivity

theorem form_decompose (hf : DensityClass N m f) (g : Profile N) :
    massL2 g * criticalForm f - criticalForm g =
      (firstCoefficient N - criticalForm f) * (1-massL2 g) +
      (nearTranslationIntegral 0 g - nearTranslationIntegral 0 f)/(2*sphereCoefficient N) +
      (farCorrelationIntegral 0 f - farCorrelationIntegral 0 g)/sphereCoefficient N := by
  rw [criticalForm,criticalForm,hf.moment_two]
  ring

theorem form_bound (hN : 1 ≤ N) (hp : 1 < p) (hγ : 0 < γ) (hD : 0 ≤ D)
    (hd : Decay f γ D) (hr : 1 ≤ r) (ha : 0 < a) (hf : IsGlobalMaximizer N (2/p) f)
    (hs : Above f r (2*a)) :
    massL2 (subShell r a f) * criticalForm f - criticalForm (subShell r a f) ≤
      cmpRank N γ D * (a*growth γ r f) := by
  obtain ⟨h₂,hₙ,hF⟩ := shell_moments hN hp hγ hD hd hr ha hf hs
  have hσ := sphereCoefficient_pos hN
  have hκ := (sub_le_sub_left (ball_lower hN hp hf) (firstCoefficient N)).trans
    (le_abs_self _)
  have hB := sub_nonneg.mpr (shell_sq_upper (zero_lt_one.trans_le hr) ha hf.1 hs)
  rw [form_decompose hf.1]
  refine le_trans (add_le_add (add_le_add (mul_le_mul hκ h₂ hB (abs_nonneg _))
    (div_le_div_of_nonneg_right hₙ (by positivity))) (div_le_div_of_nonneg_right hF hσ.le))
    (le_of_eq ?_)
  unfold cmpRank
  ring

def optRank (N : ℕ) (γ D : ℝ) := (N:ℝ)*cmpRank N γ D + 2*D*volCoef N 4

theorem optimizer_loss (hN : 1 ≤ N) (hp : 1 < p) (hm : 1 ≤ 2/p) (hγ : 0 < γ)
    (hD : 0 ≤ D) (hd : Decay f γ D) (hr : 1 ≤ r) (ha : 0 < a)
    (hf : IsGlobalMaximizer N (2/p) f) (hs : Above f r (2*a)) :
    1/4*(a * (2*a)^(2/p-1) * (r^(N:ℝ) * shellMass N)) ≤
      optRank N γ D * (a*growth γ r f) := by
  have hr' := zero_lt_one.trans_le hr
  have hN' : (0:ℝ)<N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hden := mul_pos hN' (sub_pos.mpr hp)
  have hp' : 0 < p := zero_lt_one.trans hp
  have hp₂ := (le_div_iff₀ hp').mp hm
  have hden' : (N:ℝ)*(p-1) ≤ (N:ℝ) :=
    mul_le_of_le_one_right hN'.le (by linarith)
  have hg := shell_raw hN hm hγ.le hD hd hr ha hf hs
  have hS := shellMass_pos hN
  have hA := shell_mass_loss hm hr' ha hf.1 hs
  have hA' : localLq (2/p) (subShell r a f) ≤ 1 :=
    sub_nonneg.mp ((show 0 ≤ a * (2*a)^(2/p-1) * (r^(N:ℝ)*shellMass N) by positivity).trans hA)
  have hlog := log_extract hp hden hg.mass_pos hA' (shell_sq_lower hr' ha hf.1 hs)
    (hg.compare hN hp hf)
  have hL := form_bound hN hp hγ hD hd hr ha hf hs
  have hC := mul_nonneg (cmpRank_nn hN γ hD) (mul_pos ha (growth_pos hr' hf.1.nonnegative γ)).le
  have hg₂ := (shell_moments hN hp hγ hD hd hr ha hf hs).1
  refine (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 1/4)).trans (hlog.trans ?_)
  refine le_trans (add_le_add ((mul_le_mul_of_nonneg_left hL hden.le).trans
    (mul_le_mul_of_nonneg_right hden' hC)) hg₂) (le_of_eq ?_)
  unfold optRank
  ring

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041
variable {N : ℕ} {p m r t a C D γ : ℝ} {f g : Profile N}

/-- Remove half the lower height on a Lipschitz shell, using only a weak
a.e. radial envelope. The constant is independent of p down to the endpoint. -/
theorem annulus_estimate (hN : 1 ≤ N) (hγ : 0 < γ) (hD : 0 ≤ D) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {p : ℝ} (_hp : 1 < p) (_hm : 1 ≤ 2/p) {f : Profile N},
      IsGlobalMaximizer N (2/p) f → Decay f γ D →
      ∀ {r t : ℝ}, 1 ≤ r → 0 < t → Above f r t →
        t^(2/p-1) * r^(N:ℝ) ≤ K * (r^(5*(N:ℝ)/4-γ) + localMass f r) := by
  refine ⟨max 1 (4*optRank N γ D/shellMass N),le_max_left _ _,?_⟩
  intro p hp hm f hf hd r t hr ht hs
  have ha := half_pos ht
  have hs' : Above f r (2*(t/2)) := by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  have hS := shellMass_pos hN
  have h := optimizer_loss hN hp hm hγ hD hd hr ha hf hs'
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (growth_pos (zero_lt_one.trans_le hr) hf.1.nonnegative γ).le)
  apply le_of_mul_le_mul_left _ (show 0 < (1/4:ℝ)*(t/2)*shellMass N by positivity)
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · ring
  · unfold growth
    field_simp

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041

variable {N : ℕ} {p m γ D K r t : ℝ} {f : Profile N}


theorem improved_decay (hN : 1 ≤ N) (ha : AnnulusBound N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {p : ℝ}, 1 < p → 1 ≤ 2/p → 2/p ≤ 1+1/16 →
      ∀ {f : Profile N}, IsGlobalMaximizer N (2/p) f → centered f → Decay f (2*(N:ℝ)) D := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hb := baseCoef_pos N
  obtain ⟨K,hK,h⟩ := ha (half_pos hn) hb.le
  let C := K * (1+baseMass N)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hK (le_add_of_nonneg_right (baseMass_nn N))
  refine ⟨sharpCoef N C,sharpCoef_nn _ _,?_⟩
  intro p hp hm hm' f hf hc
  have hd := base_decay hf.1 hc
  filter_upwards [hd,centered_above hc] with x hx ha'
  intro hne
  have hx' := norm_pos_iff.mpr hne
  by_cases ht : 0 < f x
  · let r := ‖x‖ / 4
    have he : 4*r = ‖x‖ := by unfold r;ring
    have hr : 0 < r := by unfold r;positivity
    have hbb : f x ≤ baseCoef N * (4*r)^(-((N:ℝ)/2)) := by rw [he];exact hx hne
    have hhi (hr' : 1 ≤ r) : (f x)^(2/p-1) ≤ C * r^(-((N:ℝ)/4)) :=
      sharpen_ineq hN hf.1 hc hK hr' (h hp hm hf hd hr' ht ha')
    have hs := sharpen_scalar hn hb.le hC hm hm' hr ht hbb hhi
    rw [he] at hs
    exact hs
  · exact (le_of_not_gt ht).trans
      (mul_nonneg (sharpCoef_nn _ _) (Real.rpow_nonneg (norm_nonneg _) _))

theorem bootstrap (hN : 1 ≤ N) :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 < K ∧ ∀ {p : ℝ}, 1 < p → 1 ≤ 2/p → 2/p ≤ 1+1/16 →
      ∀ {f : Profile N}, IsGlobalMaximizer N (2/p) f → centered f →
        Integrable f volume ∧ (∫ x, f x) ≤ M ∧
        ∀ {r t : ℝ}, 1 ≤ r → 0 < t → Above f r t → t^(2/p-1) * r^(N:ℝ) ≤ K := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ha : AnnulusBound N := fun {_ _} hγ hD => annulus_estimate hN hγ hD
  obtain ⟨D,hD,h⟩ := improved_decay hN ha
  obtain ⟨K,hK,h'⟩ := ha (show 0 < 2*(N:ℝ) by positivity) hD
  have hm0 := maxMass_nn N hD
  refine ⟨maxMass N D,K*(1+maxMass N D),hm0,by positivity,?_⟩
  intro p hp hm hm' f hf hc
  have hd := h hp hm hm' hf hc
  obtain ⟨hi,hmass⟩ := refined_mass hN hf.1 hc hD hd
  refine ⟨hi,hmass,?_⟩
  intro r t hr ht hs
  refine (h' hp hm hf hd hr ht hs).trans (mul_le_mul_of_nonneg_left
    (add_le_add (Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)) ?_) (zero_le_one.trans hK))
  exact (setIntegral_le_integral hi hf.1.nonnegative).trans hmass

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041
variable {N : ℕ} {p m r t a C D γ : ℝ} {f g : Profile N}

theorem above_of_measure {R : ℝ} (hc : centered f)
    (hv : (lebesgue N).real (ball (0:Space N) R) < breadth f t) :
    Above f (R/4) t := by
  obtain ⟨U,hu,he⟩ := hc
  filter_upwards [he] with x hx
  intro h
  have hR : ‖x‖ < R := by linarith
  by_contra! ht
  have hm : superlevelDistribution f t ≤ lebesgue N (ball (0:Space N) R) := by
    apply measure_mono_ae
    filter_upwards [he] with y hy
    intro hyt
    change t < f y at hyt
    rw [mem_ball_zero_iff]
    by_contra! hyR
    have hx' := hu (mem_Ici.mpr (norm_nonneg x)) (mem_Ici.mpr (norm_nonneg y))
      (hR.le.trans hyR)
    rw [← hx,← hy] at hx'
    exact (not_lt.mpr hx') (ht.trans hyt)
  have hm' : lebesgue N (ball (0:Space N) R) ≠ ∞ :=
    (measure_ball_lt_top (μ:=volume) (x:=(0:Space N)) (r:=R)).ne
  exact (not_le.mpr hv) (ENNReal.toReal_mono hm' hm)

theorem grain_bound (hm : 1 ≤ m) (hm' : m ≤ 2) (ht : 0 < t) :
    t^(m-1) ≤ 1 + t^2 := by
  rcases le_total 1 t with h|h
  · refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h (by norm_num;linarith)
  · exact (Real.rpow_le_one ht.le h (sub_nonneg.mpr hm)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem distribution_of_above {N : ℕ} (hN : 1 ≤ N) {K m : ℝ} (hK : 0 < K) (hm : 1 ≤ m)
    (hm' : m ≤ 2) {f : Profile N} (hf : DensityClass N m f) (hc : Selection033.centered f)
    (h : ∀ {r t : ℝ}, 1 ≤ r → 0 < t → Above f r t → t^(m-1) * r^(N:ℝ) ≤ K) :
    Distribution m (2 * (1 + volCoef N 4 * (K + 1))) f := by
  intro t ht
  have hV := volCoef_pos N (by norm_num : (0:ℝ)<4)
  by_cases hzero : breadth f t = 0
  · rw [hzero,mul_zero];positivity
  have hb := lt_of_le_of_ne (breadth_nn f t) (Ne.symm hzero)
  let v := ENNReal.ofReal (breadth f t/2)
  let R := volumeRadius N v
  have hv : v ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hb)).ne'
  have hv' : v ≠ ∞ := ENNReal.ofReal_ne_top
  have hR : 0 < R := volumeRadius_pos hv hv'
  have hvol : (lebesgue N).real (ball (0:Space N) R) = breadth f t/2 := by
    rw [measureReal_def,volumeRadius_ball_measure hN hv']
    exact ENNReal.toReal_ofReal (half_pos hb).le
  have ha := above_of_measure hc (hvol.trans_lt (half_lt_self hb))
  have hvol' : R^(N:ℝ) * unitVolume N = breadth f t/2 := by
    rw [ball_real_eq hR] at hvol
    rwa [Real.rpow_natCast]
  have hmain : t^(m-1)*(R^(N:ℝ)*unitVolume N) ≤ 1+volCoef N 4*(K+1) := by
    rcases le_or_gt 1 (R/4) with hr|hr
    · have he : R^(N:ℝ)*unitVolume N = volCoef N 4 * (R/4)^(N:ℝ) := by
        rw [volCoef,Real.rpow_natCast,Real.rpow_natCast,mul_right_comm,
          ← mul_pow,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
      rw [he,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (h hr ht ha) hV.le).trans (by linarith)
    · have hsmall : R^(N:ℝ)*unitVolume N ≤ volCoef N 4 := by
        rw [volCoef,Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le (by linarith) _) (unitVolume_pos N).le
      have hrough := ha.rough hf hR ht
      have hcoef := unitVolume_pos N
      refine (mul_le_mul_of_nonneg_right (grain_bound hm hm' ht) (by positivity :
        0 ≤ R^(N:ℝ)*unitVolume N)).trans ?_
      linarith [mul_pos hV hK]
  rw [hvol'] at hmain
  linarith

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041

variable {N : ℕ} {p m γ D K r t : ℝ} {f : Profile N}


theorem uniform_tail (N : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, 1 ≤ C ∧ UniformTail N (1/16) C := by
  obtain ⟨M,K,_,hK,hh⟩ := bootstrap hN
  let L := 2 * (1 + volCoef N 4 * (K + 1))
  refine ⟨max 1 (max M L),le_max_left _ _,?_⟩
  intro p hp hm hm' f hf hc
  obtain ⟨hi,hM,ha⟩ := hh hp hm hm' hf hc
  refine ⟨hi,hM.trans ((le_max_left M L).trans (le_max_right _ _)),?_⟩
  have hd : Distribution (2/p) L f :=
    distribution_of_above hN hK hm (by linarith) hf.1 hc ha
  exact fun t ht => (hd t ht).trans ((le_max_right M L).trans (le_max_right _ _))

theorem edge_exists (N : ℕ) (hN : 1 ≤ N) : Edge N :=
  edge_of_tail N hN (uniform_tail N hN)

end Height041
end
end

end Tf041Proof
