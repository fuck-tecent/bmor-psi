import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part013
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part004

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 DiAdditiveResearch.Stationary Filter
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 650000 in
def regularInv (z : ℝ) := 16384*z/positiveCoordinate (16384*z^2)
set_option maxHeartbeats 650000 in
theorem regularInv_smooth : ContDiff ℝ ∞ regularInv :=
  (contDiff_const.mul contDiff_id).div
    (positiveCoordinate_smooth.comp (contDiff_const.mul (contDiff_id.pow 2))) (fun _ => (positiveCoordinate_pos _).ne')
set_option maxHeartbeats 650000 in
theorem regularInv_eq {z : ℝ} (hz : 1/128 ≤ |z|) : regularInv z = z⁻¹ := by
  have h := sq_le_sq₀ (by norm_num : (0:ℝ)≤1/128) (abs_nonneg z) |>.mpr hz
  rw [sq_abs] at h
  have hne : z ≠ 0 := by intro he; simp [he] at hz; linarith
  rw [regularInv,positiveCoordinate_eq (by nlinarith : 3/8 ≤ 16384*z^2)]
  field_simp
  <;> ring

set_option maxHeartbeats 650000 in
def phaseSlope (p : ℝ × ℝ) (t : ℝ) := p.2 - p.1/(positiveCoordinate t)^2
set_option maxHeartbeats 650000 in
theorem phaseSlope_smooth : ContDiff ℝ ∞ (Function.uncurry phaseSlope) := by
  have ht := positiveCoordinate_smooth.comp (f:=fun q : (ℝ × ℝ) × ℝ => q.2) contDiff_snd
  exact (contDiff_snd.comp contDiff_fst).sub ((contDiff_fst.comp contDiff_fst).div (ht.pow 2)
    (fun q => pow_ne_zero _ (positiveCoordinate_pos q.2).ne'))

set_option maxHeartbeats 650000 in
def inverseSlope (p : (ℝ × ℝ) × ℝ) (t : ℝ) : ℂ := regularInv (phaseSlope p.1 t)
set_option maxHeartbeats 650000 in
theorem inverseSlope_smooth : ContDiff ℝ ∞ (Function.uncurry inverseSlope) := by
  let F (q : ((ℝ × ℝ) × ℝ) × ℝ) := (q.1.1,q.2)
  have hf : ContDiff ℝ ∞ F := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  exact Complex.ofRealCLM.contDiff.comp (regularInv_smooth.comp (phaseSlope_smooth.comp (f:=F) hf))

set_option maxHeartbeats 650000 in
def transport (w : ℝ → ℂ) (p : (ℝ × ℝ) × ℝ) (t : ℝ) := deriv (fun u => w u*inverseSlope p u) t
set_option maxHeartbeats 650000 in
def amplitudeJet (f : ℝ → ℝ) : ℕ → ((ℝ × ℝ) × ℝ) → ℝ → ℂ
  | 0,p,t => logWindow radialTest f p.2 t
  | n+1,p,t => transport (amplitudeJet f n p) p t

set_option maxHeartbeats 650000 in
theorem amplitudeJet_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (amplitudeJet f n)) := by
  induction n with
  | zero =>
    exact (logWindow_joint radialTest_smooth radialTest_support hf).comp
      (f:=fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.2,q.2)) ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  | succ n ih =>
    exact joint_y_deriv (F:=fun p t => amplitudeJet f n p t*inverseSlope p t) (ih.mul inverseSlope_smooth)

set_option maxHeartbeats 650000 in
theorem amplitudeJet_off (f : ℝ → ℝ) (n : ℕ) (p : (ℝ × ℝ) × ℝ) {t : ℝ}
    (ht : t ∉ Icc (1/2:ℝ) (3/2)) : amplitudeJet f n p t = 0 := by
  induction n generalizing t with
  | zero =>
    have hh := radialWindow_support t (fun h => ht ⟨h.1.le,h.2.le⟩)
    simp [amplitudeJet,logWindow,radialTest,hh]
  | succ n ih =>
    have hh : (fun u => amplitudeJet f n p u*inverseSlope p u) =ᶠ[𝓝 t] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with u hu
      simp [ih hu]
    simpa only [amplitudeJet,transport,Pi.zero_apply,deriv_zero] using hh.deriv_eq

set_option maxHeartbeats 650000 in
theorem amplitudeJet_budget {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ (Icc (-(1:ℝ)) 1 ×ˢ Icc (-(1:ℝ)) 1) ×ˢ Icc (-(8:ℝ)) 8,
      ∀ t ∈ Icc (7/16:ℝ) 4, ‖amplitudeJet f n p t‖ ≤ C := by
  let K := ((Icc (-(1:ℝ)) 1 ×ˢ Icc (-(1:ℝ)) 1) ×ˢ Icc (-(8:ℝ)) 8) ×ˢ Icc (7/16:ℝ) 4
  have hK : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (amplitudeJet_smooth hf n).continuous.continuousOn
  exact ⟨max 0 C,le_max_left _ _,fun p hp t ht => (hC (p,t) ⟨hp,ht⟩).trans (le_max_right ..)⟩
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 Filter
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 650000 in
def phaseValue (p : ℝ × ℝ) (t : ℝ) := p.1/positiveCoordinate t+p.2*t
set_option maxHeartbeats 650000 in
def nonstatWave (p : ℝ × ℝ) (v t : ℝ) : ℂ := Complex.exp (((v*phaseValue p t:ℝ):ℂ)*I)

set_option maxHeartbeats 650000 in
theorem nonstatWave_cont (p : ℝ × ℝ) (v : ℝ) : Continuous (nonstatWave p v) := by
  have hv : Continuous (phaseValue p) := (continuous_const.div positiveCoordinate_smooth.continuous (fun t => (positiveCoordinate_pos t).ne')).add
    (continuous_const.mul continuous_id)
  exact ((Complex.continuous_ofReal.comp (continuous_const.mul hv)).mul continuous_const).cexp

set_option maxHeartbeats 650000 in
theorem nonstatWave_deriv (p : ℝ × ℝ) (v : ℝ) {t : ℝ} (ht : 3/8 < t) :
    HasDerivAt (nonstatWave p v) (((v:ℂ)*I)*(phaseSlope p t:ℂ)*nonstatWave p v t) t := by
  have hId : HasDerivAt positiveCoordinate 1 t := (hasDerivAt_id t).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds ht] with y hy; exact positiveCoordinate_eq hy.le)
  have hd := ((hasDerivAt_const t p.1).div hId (positiveCoordinate_pos t).ne').add ((hasDerivAt_id t).const_mul p.2)
  have hp : HasDerivAt (phaseValue p) (phaseSlope p t) t := by
    change HasDerivAt (phaseValue p) _ t at hd
    convert hd using 1 <;> simp [phaseSlope] <;> ring
  have he := (((hp.const_mul v).ofReal_comp.mul_const I).cexp)
  change HasDerivAt (nonstatWave p v) _ t at he
  convert he using 1 <;> simp only [nonstatWave,Complex.ofReal_mul] <;> ring

set_option maxHeartbeats 650000 in
def jetIntegral (f : ℝ → ℝ) (n : ℕ) (p : (ℝ × ℝ) × ℝ) (v : ℝ) : ℂ :=
  ∫ t in (7/16:ℝ)..4, amplitudeJet f n p t * nonstatWave p.1 v t

set_option maxHeartbeats 650000 in
theorem jet_integral_step {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (p : (ℝ × ℝ) × ℝ) (v : ℝ)
    (hsep : ∀ t ∈ Icc (1/2:ℝ) (3/2), 1/128 ≤ |phaseSlope p.1 t|) :
    ((v:ℂ)*I)*jetIntegral f n p v = -jetIntegral f (n+1) p v := by
  let A := amplitudeJet f n p
  let U (t : ℝ) := A t*inverseSlope p t
  let E := nonstatWave p.1 v
  let D : ℂ := (v:ℂ)*I
  have hmap : ContDiff ℝ ∞ (fun t : ℝ => (p,t)) := contDiff_const.prodMk contDiff_id
  have hA : ContDiff ℝ ∞ A := (amplitudeJet_smooth hf n).comp (f:=fun t : ℝ => (p,t)) hmap
  have hU : ContDiff ℝ ∞ U := hA.mul (inverseSlope_smooth.comp (f:=fun t : ℝ => (p,t)) hmap)
  have hsl : Continuous (phaseSlope p.1) := phaseSlope_smooth.continuous.comp (f:=fun t : ℝ => (p.1,t)) (continuous_const.prodMk continuous_id)
  have hDE : Continuous (fun t : ℝ => D*(phaseSlope p.1 t:ℂ)*E t) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hsl)).mul (nonstatWave_cont ..)
  have heq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (a:=(7/16:ℝ)) (b:=4) (u:=U) (v:=E)
    (fun t _ => (hU.differentiable (by decide) t).hasDerivAt.hasDerivWithinAt)
    (fun t ht => (nonstatWave_deriv p.1 v (by rw [uIcc_of_le (by norm_num : (7/16:ℝ)≤4)] at ht; linarith [ht.1])).hasDerivWithinAt)
    ((hU.continuous_deriv (by decide)).intervalIntegrable ..) (hDE.intervalIntegrable ..)
  have hleft : U (7/16) = 0 := by simp [U,A,amplitudeJet_off f n p (by norm_num : (7/16:ℝ) ∉ Icc (1/2:ℝ) (3/2))]
  have hright : U 4 = 0 := by simp [U,A,amplitudeJet_off f n p (by norm_num : (4:ℝ) ∉ Icc (1/2:ℝ) (3/2))]
  rw [hleft,hright,zero_mul,zero_mul,sub_zero,zero_sub] at heq
  refine Eq.trans ?_ heq
  unfold jetIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ Icc (1/2:ℝ) (3/2)
  · have hne : phaseSlope p.1 t ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) (hsep t ht))
    have hc : (phaseSlope p.1 t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    dsimp only [U,A,inverseSlope,D,E]
    rw [regularInv_eq (hsep t ht),Complex.ofReal_inv]
    field_simp
  · simp [U,A,amplitudeJet_off f n p ht]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary Filter
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 650000 in
theorem jet_norm_identity {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : (ℝ × ℝ) × ℝ) (v : ℝ)
    (hsep : ∀ t ∈ Icc (1/2:ℝ) (3/2), 1/128 ≤ |phaseSlope p.1 t|) (N : ℕ) :
    |v|^N*‖jetIntegral f 0 p v‖ = ‖jetIntegral f N p v‖ := by
  induction N with
  | zero => simp
  | succ n ih =>
    have he := congrArg (fun z : ℂ => ‖z‖) (jet_integral_step hf n p v hsep)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,norm_neg] at he
    rw [pow_succ,mul_comm (|v|^n),mul_assoc,ih,he]

set_option maxHeartbeats 650000 in
theorem nonstationary_profile_decay (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ ({w0,deriv w0} : Set (ℝ → ℝ)), ∀ L α β v : ℝ,
      |α| ≤ 1 → |β| ≤ 1 →
      (∀ t ∈ Icc (1/2:ℝ) (3/2), 1/128 ≤ |β-α/t^2|) →
      |v|^N * ‖∫ t in (1/2:ℝ)..4, logWindow radialTest f L t *
        Complex.exp (((v*(α/t+β*t):ℝ):ℂ)*I)‖ ≤ C := by
  have hD := (contDiff_infty_iff_deriv.mp w0_contDiff).2
  obtain ⟨C₀,h₀,H₀⟩ := amplitudeJet_budget w0_contDiff N
  obtain ⟨C₁,h₁,H₁⟩ := amplitudeJet_budget hD N
  refine ⟨4*(C₀+C₁),by positivity,?_⟩
  intro f hf L α β v hα hβ hs
  have hclip : logWindow radialTest f L = logWindow radialTest f (clipShift L) := by
    rcases hf with he | he
    · subst f
      exact logWindow_clip radialTest_support (fun t ht => w0_eq_one_of_le (by linarith))
        (fun t ht => w0_eq_zero_of_ge ht) L
    · change f = deriv w0 at he
      subst f
      exact logWindow_clip radialTest_support
        (fun t ht => deriv_w0_off (by rw [abs_of_nonpos (by linarith)]; linarith))
        (fun t ht => deriv_w0_off (by rw [abs_of_nonneg (by linarith)]; linarith)) L
  let p : (ℝ × ℝ) × ℝ := ((α,β),clipShift L)
  have hp : p ∈ (Icc (-(1:ℝ)) 1 ×ˢ Icc (-(1:ℝ)) 1) ×ˢ Icc (-(8:ℝ)) 8 :=
    ⟨⟨abs_le.mp hα,abs_le.mp hβ⟩,clipShift_mem L⟩
  have hFF : ContDiff ℝ ∞ f ∧ ∀ t ∈ Icc (7/16:ℝ) 4, ‖amplitudeJet f N p t‖ ≤ C₀+C₁ := by
    rcases hf with he | he
    · subst f
      exact ⟨w0_contDiff,fun t ht => (H₀ p hp t ht).trans (by linarith)⟩
    · change f = deriv w0 at he
      subst f
      exact ⟨hD,fun t ht => (H₁ p hp t ht).trans (by linarith)⟩
  have hsep : ∀ t ∈ Icc (1/2:ℝ) (3/2), 1/128 ≤ |phaseSlope p.1 t| := by
    intro t ht
    simpa only [phaseSlope,positiveCoordinate_eq (by linarith [ht.1] : 3/8 ≤ t),p] using hs t ht
  let F (t : ℝ) := amplitudeJet f 0 p t*nonstatWave p.1 v t
  have hF : Continuous F := ((amplitudeJet_smooth hFF.1 0).continuous.comp
    (f:=fun t : ℝ => (p,t)) (continuous_const.prodMk continuous_id)).mul (nonstatWave_cont ..)
  have hz : (∫ t in (7/16:ℝ)..(1/2:ℝ), F t) = 0 := by
    rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℂ))]
    · simp
    intro t ht
    rw [uIcc_of_le (by norm_num : (7/16:ℝ)≤1/2)] at ht
    have hw := radialWindow_support t (fun h => (not_lt_of_ge ht.2) h.1)
    simp [F,amplitudeJet,logWindow,radialTest,hw]
  have he : (∫ t in (1/2:ℝ)..4, logWindow radialTest f L t * Complex.exp (((v*(α/t+β*t):ℝ):ℂ)*I)) = jetIntegral f 0 p v := by
    change _ = ∫ t in (7/16:ℝ)..4, F t
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable (7/16) (1/2)) (hF.intervalIntegrable (1/2) 4),hz,zero_add]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1/2:ℝ)≤4)] at ht
    simp only [F,amplitudeJet,nonstatWave,phaseValue,positiveCoordinate_eq (by linarith [ht.1] : 3/8 ≤ t),p,hclip]
  rw [he,jet_norm_identity hFF.1 p v hsep]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(7/16:ℝ)) (b:=4) (C:=C₀+C₁) (f:=fun t => amplitudeJet f N p t*nonstatWave p.1 v t) (by
      intro t ht; rw [Set.uIoc_of_le (by norm_num : (7/16:ℝ)≤4)] at ht
      simpa only [norm_mul,nonstatWave,Complex.norm_exp_ofReal_mul_I,mul_one] using hFF.2 t ⟨ht.1.le,ht.2⟩)
  exact hb.trans (by norm_num; linarith)
end
end DiAdditiveResearch.Arithmetic
end
