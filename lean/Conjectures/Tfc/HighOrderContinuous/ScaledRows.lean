import Conjectures.Tfc.HighOrderContinuous.OrderedProfiles
import Conjectures.Tfc.HighOrderContinuous.AngularProfiles

/- Follows the verified high-order sliding argument from Conjectures.Tfc.Tf016
   (Goldbach Proofs, Apache-2.0, commit 70b2cdab1), packaged for HighOrderContinuous. -/

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 HOContAngular
open scoped ENNReal RealInnerProductSpace
namespace HOContSlide
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

abbrev Ray := Ioi (0:ℝ)
abbrev μ (N : ℕ) := Measure.volumeIoiPow (N-1)

def ringInt (N : ℕ) (f : Space N → ℝ) (r : Ray) :=
  ∫ θ : HOContAngular.S N, f (r.1 • θ.1) ∂σ N

lemma ray_ae (N : ℕ) (x : ℝ) : ∀ᵐ r ∂μ N, Real.log r.1 ≠ x := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have hp : ∀ᵐ y : ℝ ∂volume.restrict (Ioi (0:ℝ)), y ≠ Real.exp x :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [(measurePreserving_subtype_coe measurableSet_Ioi).quasiMeasurePreserving.ae hp] with r hr
  exact fun he => hr ((Real.exp_log r.2.out).symm.trans (congrArg Real.exp he))

lemma polar (hN : 1 ≤ N) {f : Space N → ℝ} (hi : Integrable f volume) :
    Integrable (ringInt N f) (μ N) ∧
      (∫ x, f x) = ∫ r, ringInt N f r ∂μ N := by
  let : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let Y := ({(0 : Space N)}ᶜ : Set (Space N))
  let g := fun z : HOContAngular.S N × Ray =>
    f ((homeomorphUnitSphereProd (Space N)).symm z).1
  have hsub : Integrable (fun y : Y => f y) (volume.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hi.restrict
  have hprod : Integrable g ((σ N).prod (μ N)) := by
    have h := ((volume : Measure (Space N)).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
      (homeomorphUnitSphereProd (Space N)).measurableEmbedding (g:=g)).mp
      (by simpa only [g,Function.comp_def,Homeomorph.symm_apply_apply] using hsub)
    simpa only [σ,μ,finrank_euclideanSpace_fin] using h
  constructor
  · unfold ringInt
    simpa only [g,homeomorphUnitSphereProd_symm_apply_coe] using hprod.integral_prod_right
  calc
    _ = ∫ z : Y, f z ∂volume.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,
        restrict_compl_singleton]
    _ = ∫ z, g z ∂(σ N).prod (μ N) := by
      have h := (volume : Measure (Space N)).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (homeomorphUnitSphereProd (Space N)).measurableEmbedding g
      simpa only [g, Function.comp_def, Homeomorph.symm_apply_apply,
        σ, μ,finrank_euclideanSpace_fin] using h
    _ = _ := by
      simpa only [ringInt,g,homeomorphUnitSphereProd_symm_apply_coe] using integral_prod_symm g hprod

end HOContSlide
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 HOContAngular
open scoped ENNReal RealInnerProductSpace
namespace HOContSlide
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

lemma norm_swap {e : Space N} (he : ‖e‖ = 1) (θ : HOContAngular.S N) (t : ℝ) :
    ‖t • e-θ.1‖ = ‖e-t • θ.1‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,he,unit θ,
    real_inner_smul_left,real_inner_smul_right]
  ring

lemma angular_mean {e : Space N} (he : ‖e‖ = 1) (b r : ℝ) :
    (∫ θ : HOContAngular.S N, ‖e - r • θ.1‖^(-(2*b)) ∂σ N) = HOContAngular.F e b r := by
  apply integral_congr_ae
  filter_upwards with θ
  rw [den_norm he,← Real.rpow_two,← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

lemma wing_mean (hN : 1 ≤ N) {e : Space N} (he : ‖e‖ = 1) (b : ℝ)
    {x : ℝ} (hx : x ≠ 0) :
    (∫ θ : HOContAngular.S N, ‖Real.exp x • e - θ.1‖^(-(2*b)) ∂σ N) = wing e b x := by
  rcases hx.lt_or_gt with h|h
  · rw [wing_left hN he b h]
    simp_rw [norm_swap he]
    exact angular_mean he b _
  · rw [wing_right hN he b h,← angular_mean he,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with θ
    have hz : Real.exp x • e - θ.1 = Real.exp x • (e - Real.exp (-x) • θ.1) := by
      rw [smul_sub,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
    rw [hz,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.mul_rpow
      (Real.exp_pos _).le (norm_nonneg _),← Real.exp_mul,mul_comm x]

def row (N : ℕ) (α : ℝ) (U : ℝ → ℝ) (x y : Space N) :=
  rieszKernel N α (x-y) * U ‖y‖

def loadR (N : ℕ) (α : ℝ) (U : ℝ → ℝ) (r : Ray) :=
  rieszConstant N α * r.1^(α-(N:ℝ)) * U r.1

def axis (r : Ray) := Real.log r.1

lemma ring_mean (hN : 1 ≤ N) (hαN : α < N) {e : Space N} (he : ‖e‖ = 1)
    (U : ℝ → ℝ) (x : ℝ) (r : Ray) (hr : axis r ≠ x) :
    ringInt N (row N α U (Real.exp x • e)) r =
      wing e (((N:ℝ)-α)/2) (x-axis r) * loadR N α U r := by
  have hb : α-(N:ℝ) = -(2*(((N:ℝ)-α)/2)) := by ring
  rw [← wing_mean hN he _ (sub_ne_zero.mpr hr.symm),← integral_mul_const]
  unfold ringInt
  apply integral_congr_ae
  filter_upwards with θ
  have hsc : Real.exp x • e-r.1 • θ.1 = r.1 • (Real.exp (x-axis r) • e - θ.1) := by
    rw [smul_sub,smul_smul,axis,Real.exp_sub,Real.exp_log r.2.out,mul_div_cancel₀ _ r.2.out.ne']
  rw [row,hsc,rieszKernel_smul _ r.2.out,rieszKernel_eq_norm_rpow hαN,loadR]
  simp only [norm_smul,unit θ,Real.norm_eq_abs,abs_of_pos r.2.out,mul_one]
  rw [← hb]
  ring

lemma ring_zero (hαN : α < N) (U : ℝ → ℝ) (r : Ray) :
    ringInt N (row N α U 0) r = (σ N).real univ * loadR N α U r := by
  unfold ringInt
  simp only [row,zero_sub,rieszKernel_eq_norm_rpow hαN,norm_neg,norm_smul,unit,
    Real.norm_eq_abs,abs_of_pos r.2.out,mul_one,integral_const,smul_eq_mul,loadR]

end HOContSlide
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 HOContAngular
open scoped ENNReal RealInnerProductSpace
namespace HOContSlide
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

def srcU (p : ℝ) (U : ℝ → ℝ) (τ r : ℝ) := (U (Real.exp τ*r))^p
def portal (V : ℝ → ℝ) (x : ℝ) := V (Real.exp x)

namespace Occupied
variable (h : Occupied a R U V)

include h

lemma nn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ U r := by
  rcases lt_or_ge r R with hx|hx
  · exact (h.pos r ⟨hr,hx⟩).le
  · rw [h.zero r hx]

lemma top (r : ℝ) (hr : 0 ≤ r) : U r ≤ U 0 := by
  rcases lt_or_ge r R with hx|hx
  · exact h.anti.antitoneOn ⟨le_rfl,h.rad⟩ ⟨hr,hx⟩ hr
  · rw [h.zero r hx]
    exact h.nn _ le_rfl

lemma row_int (ha : a.IsAdmissible) (τ : ℝ) (x : Space a.N) :
    Integrable (row a.N a.alpha (srcU a.p U τ) x) volume := by
  have hm : Measurable (fun y : Space a.N => srcU a.p U τ ‖y‖) :=
    (h.bounded.comp (measurable_const.mul measurable_norm)).pow_const _
  have hc : HasCompactSupport (fun y : Space a.N => srcU a.p U τ ‖y‖) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Space a.N) (R / Real.exp τ))
    intro y hy
    simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hy
    rw [srcU,h.zero _ (by rw [mul_comm];exact ((div_lt_iff₀ (Real.exp_pos _)).mp hy).le),
      Real.zero_rpow ha.p_pos.ne']
  have hb : ∀ᵐ y : Space a.N ∂lebesgue a.N, ‖srcU a.p U τ ‖y‖‖ ≤ (U 0)^a.p := by
    filter_upwards with y
    have hp := mul_nonneg (Real.exp_pos τ).le (norm_nonneg y)
    rw [srcU,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (h.nn _ hp) _)]
    exact Real.rpow_le_rpow (h.nn _ hp) (h.top _ hp) ha.p_pos.le
  exact rieszKernel_convolution_integrable_of_bounded_compact_density ha.1 ha.alpha_pos
    ha.alpha_lt_N hm.aestronglyMeasurable hc hb x

lemma load_int (ha : a.IsAdmissible) (τ : ℝ) :
    Integrable (loadR a.N a.alpha (srcU a.p U τ)) (μ a.N) := by
  have hi := (polar ha.1 (h.row_int ha τ 0)).1
  have he : ringInt a.N (row a.N a.alpha (srcU a.p U τ) 0) =
      fun r => (σ a.N).real univ * loadR a.N a.alpha (srcU a.p U τ) r :=
    funext (ring_zero ha.alpha_lt_N _)
  rw [he] at hi
  exact (hi.const_mul ((σ a.N).real univ)⁻¹).congr (Eventually.of_forall fun _ =>
    inv_mul_cancel_left₀ (sphere_mass ha.1).ne' _)

lemma load_nn (ha : a.IsAdmissible) (τ : ℝ) (r : Ray) :
    0 ≤ loadR a.N a.alpha (srcU a.p U τ) r :=
  mul_nonneg (mul_nonneg (rieszConstant_pos ha.alpha_pos ha.alpha_lt_N).le
    (Real.rpow_nonneg r.2.out.le _))
    (Real.rpow_nonneg (h.nn _ (mul_nonneg (Real.exp_pos _).le r.2.out.le)) _)

lemma scaled {e : Space a.N} (he : ‖e‖ = 1) (τ x : ℝ) :
    (∫ y, row a.N a.alpha (srcU a.p U τ) (Real.exp x • e) y) =
      Real.exp (-(a.alpha*τ)) * portal V (x+τ) := by
  let f := fun y : Space a.N => rieszKernel a.N a.alpha (Real.exp τ • (Real.exp x • e) - y)
    * (U ‖y‖)^a.p
  have ht := Real.exp_pos τ
  have heq (y : Space a.N) :
      f (Real.exp τ • y) =
        (Real.exp τ)^(a.alpha-(a.N:ℝ))*row a.N a.alpha (srcU a.p U τ) (Real.exp x • e) y := by
    unfold f srcU row
    rw [← smul_sub,rieszKernel_smul _ ht,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_assoc]
  have hz : (∫ y, f y) = portal V (x+τ) := by
    have h' := h.potential (Real.exp τ • (Real.exp x • e))
    rw [norm_smul,norm_smul,he,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht,
      abs_of_pos (Real.exp_pos _),← Real.exp_add,add_comm τ x] at h'
    exact h'.symm
  have hi := Measure.integral_comp_smul volume f (Real.exp τ)
  simp_rw [heq] at hi
  rw [finrank_euclideanSpace_fin,abs_of_pos (inv_pos.mpr (pow_pos ht _)),smul_eq_mul,hz,
    integral_const_mul] at hi
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos ht (a.alpha-(a.N:ℝ))).ne'
  rw [hi,← mul_assoc,Real.rpow_sub ht,Real.rpow_natCast,← Real.exp_mul,Real.exp_neg,
    mul_comm a.alpha τ]
  field_simp

lemma integral_repr (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1) (τ x : ℝ) :
    let H := fun r => wing e (((a.N:ℝ)-a.alpha)/2) (x-axis r) *
      loadR a.N a.alpha (srcU a.p U τ) r
    Integrable H (μ a.N) ∧ (∫ r, H r ∂μ a.N) =
      Real.exp (-(a.alpha*τ)) * portal V (x+τ) := by
  obtain ⟨hi,heq⟩ := polar ha.1 (h.row_int ha τ (Real.exp x • e))
  have he' := (ray_ae a.N x).mono
    (fun r hr => ring_mean ha.1 ha.alpha_lt_N he (srcU a.p U τ) x r hr)
  exact ⟨hi.congr he', (integral_congr_ae he').symm.trans (heq.symm.trans (h.scaled he τ x))⟩

end Occupied
end HOContSlide
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 HOContAngular
open scoped ENNReal RealInnerProductSpace
namespace HOContSlide
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

structure SmoothDown (f : ℝ → ℝ) : Prop where
  d : ∀ x, HasDerivAt f (deriv f x) x
  dc : Continuous (deriv f)
  neg : ∀ x, deriv f x < 0
  bot : Tendsto (deriv f) atBot (𝓝 0)

lemma blade_regularity {h : Ray → ℝ} (B : Blade W) (hh : Integrable h (μ N))
    (hn : ∀ r, 0 ≤ h r)
    (hi : ∀ x, Integrable (fun r => W (x-axis r)*h r) (μ N))
    (he : ∀ x, (∫ r, W (x-axis r)*h r ∂μ N) = V x)
    (hp : ∀ x, 0 < V x) : SmoothDown V := by
  obtain ⟨M,hM,_,hl⟩ := B.size
  let D := fun (x : ℝ) (r : Ray) => deriv W (x-axis r)*h r
  let P := fun (x : ℝ) (r : Ray) => W (x-axis r)*h r
  have hD (x : ℝ) : AEStronglyMeasurable (D x) (μ N) := by
    have ha : Measurable axis := measurable_subtype_coe.log
    exact (((measurable_deriv W).comp (measurable_const.sub ha)).aestronglyMeasurable).mul
      hh.aestronglyMeasurable
  have hb (x : ℝ) : ∀ᵐ r ∂μ N, ‖D x r‖ ≤ M*h r := by
    filter_upwards with r
    dsimp only [D]
    rw [norm_mul,Real.norm_eq_abs (h r),abs_of_nonneg (hn r)]
    have hv := norm_deriv_le_of_lipschitz (x₀:=x-axis r) hl
    rw [Real.coe_nnabs,abs_of_pos hM] at hv
    exact mul_le_mul_of_nonneg_right hv (hn r)
  have hd (x : ℝ) : Integrable (D x) (μ N) ∧ HasDerivAt V (∫ r, D x r ∂μ N) x := by
    have hL (r : Ray) : LipschitzWith (Real.nnabs (M*h r)) (fun x => P x r) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have ha := hl.dist_le_mul (x-axis r) (y-axis r)
      rw [Real.dist_eq,Real.dist_eq,sub_sub_sub_cancel_right,Real.coe_nnabs,abs_of_pos hM] at ha
      change dist (W (x-axis r)*h r) (W (y-axis r)*h r) ≤ _
      rw [Real.dist_eq,Real.dist_eq,← sub_mul,abs_mul,Real.coe_nnabs,
        abs_of_nonneg (mul_nonneg hM.le (hn r)),abs_of_nonneg (hn r),mul_right_comm M]
      exact mul_le_mul_of_nonneg_right ha (hn r)
    have hdd : ∀ᵐ r ∂μ N, HasDerivAt (fun t => P t r) (D x r) x := by
      filter_upwards [ray_ae N x] with r hr
      have hz := (B.dif (x-axis r) (sub_ne_zero.mpr hr.symm)).comp_of_eq x
        ((hasDerivAt_id' x).sub_const (axis r)) rfl
      rw [mul_one] at hz
      exact hz.mul_const (h r)
    have hV : (fun x => ∫ r, P x r ∂μ N) = V := funext he
    rw [← hV]
    exact hasDerivAt_integral_of_dominated_loc_of_lip
      (F:=P) (bound:=fun r => M*h r) univ_mem
      (Eventually.of_forall fun x => (hi x).aestronglyMeasurable) (hi x)
      (hD x) (Eventually.of_forall fun r => (hL r).lipschitzOnWith) (hh.const_mul M) hdd
  have hf : deriv V = fun x => ∫ r, D x r ∂μ N := funext fun x => (hd x).2.deriv
  constructor
  · intro x
    rw [hf]
    exact (hd x).2
  · rw [hf,continuous_iff_continuousAt]
    intro x
    refine continuousAt_of_dominated (F:=D) (Eventually.of_forall hD)
      (Eventually.of_forall hb) (hh.const_mul M) ?_
    filter_upwards [ray_ae N x] with r hr
    have ht : Tendsto (fun x => x-axis r) (𝓝 x) (𝓝 (x-axis r)) :=
      (continuous_id.sub continuous_const).continuousAt
    exact ((B.dc (x-axis r) (sub_ne_zero.mpr hr.symm)).tendsto.comp ht).mul_const (h r)
  · intro x
    rw [hf]
    have hnon : 0 ≤ᵐ[μ N] -D x := by
      filter_upwards [ray_ae N x] with r hr
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (B.neg _ (sub_ne_zero.mpr hr.symm)).le (hn r))
    have hlt : 0 < ∫ r, (-D x) r ∂μ N := by
      apply lt_of_le_of_ne (integral_nonneg_of_ae hnon)
      intro hz
      have hz' := (integral_eq_zero_iff_of_nonneg_ae hnon (hd x).1.neg).mp hz.symm
      apply (hp x).ne
      rw [← he]
      symm
      calc
        _ = ∫ _r : Ray, (0:ℝ) ∂μ N := by
          apply integral_congr_ae
          filter_upwards [ray_ae N x,hz'] with r hr hr'
          change -(deriv W (x-axis r)*h r) = 0 at hr'
          have ht := (mul_eq_zero.mp (neg_eq_zero.mp hr')).resolve_left
            (B.neg _ (sub_ne_zero.mpr hr.symm)).ne
          rw [ht,mul_zero]
        _ = 0 := integral_zero _ _
    simpa only [Pi.neg_apply,integral_neg,neg_pos] using hlt
  · rw [hf]
    have hh' : ∀ᵐ r ∂μ N, Tendsto (fun x => D x r) atBot (𝓝 (0:ℝ)) := by
      filter_upwards with r
      have ht : Tendsto (fun x => x-axis r) atBot atBot :=
        by simpa only [sub_eq_add_neg,id_eq] using tendsto_atBot_add_const_right atBot (-(axis r)) tendsto_id
      simpa only [zero_mul,D,Function.comp_apply] using (B.bot.comp ht).mul_const (h r)
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F:=D) (f:=fun _ => (0:ℝ)) (l:=atBot) (fun r => M*h r)
      (Eventually.of_forall hD) (Eventually.of_forall hb) (hh.const_mul M) hh'

end HOContSlide
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 HOContAngular
open scoped ENNReal RealInnerProductSpace
namespace HOContSlide
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

def traceV (V : ℝ → ℝ) (x : ℝ) := Real.log (portal V x)

lemma SmoothDown.cts (H : SmoothDown V) : Continuous V :=
  continuous_iff_continuousAt.mpr fun x => (H.d x).continuousAt

lemma SmoothDown.log (H : SmoothDown V) (hv : ∀ x, 0 < V x) {m : ℝ}
    (hm : 0 < m) (hl : Tendsto V atBot (𝓝 m)) :
    SmoothDown (fun x => Real.log (V x)) := by
  have hd (x : ℝ) := (H.d x).log (hv x).ne'
  have he : deriv (fun x => Real.log (V x)) = fun x => deriv V x / V x :=
    funext fun x => (hd x).deriv
  constructor
  · intro x; rw [he]; exact hd x
  · rw [he]
    exact H.dc.div H.cts (fun x => (hv x).ne')
  · intro x; rw [he]
    exact div_neg_of_neg_of_pos (H.neg x) (hv x)
  · rw [he]
    change Tendsto (deriv V / V) atBot (𝓝 0)
    simpa only [zero_div] using H.bot.div hl hm.ne'

namespace Occupied
variable (h : Occupied a R U V)

include h

lemma portal_pos (x : ℝ) : 0 < portal V x := h.vpos _ (Real.exp_pos x).le

lemma portal_bot : Tendsto (portal V) atBot (𝓝 (V 0)) :=
  (h.cts 0 (mem_Ici.mpr le_rfl)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨Real.tendsto_exp_atBot,Eventually.of_forall fun x => (Real.exp_pos x).le⟩)

lemma trace_bot : Tendsto (traceV V) atBot (𝓝 (Real.log (V 0))) :=
  h.portal_bot.log (h.vpos 0 (mem_Ici.mpr le_rfl)).ne'

lemma trace_top (x : ℝ) : traceV V x ≤ Real.log (V 0) :=
  Real.log_le_log (h.portal_pos x) (h.vanti.antitoneOn (mem_Ici.mpr le_rfl) (Real.exp_pos x).le (Real.exp_pos x).le)

lemma trace_reg (ha : a.IsAdmissible) (hα : 2 < a.alpha) : SmoothDown (traceV V) := by
  have hN := ha.1
  let : Nonempty (Fin a.N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  have hb := blade hN he (by linarith [ha.alpha_lt_N] : 0 < ((a.N:ℝ)-a.alpha)/2) (by linarith)
  refine SmoothDown.log ?_ h.portal_pos (h.vpos 0 (mem_Ici.mpr le_rfl)) h.portal_bot
  apply blade_regularity hb (h.load_int ha 0) (h.load_nn ha 0)
    (fun x => (h.integral_repr ha he 0 x).1) _ h.portal_pos
  intro x
  simpa only [mul_zero,neg_zero,Real.exp_zero,one_mul,add_zero] using (h.integral_repr ha he 0 x).2

end Occupied

end HOContSlide
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 HOContAngular
open scoped ENNReal RealInnerProductSpace
namespace HOContSlide
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

def diff (V W : ℝ → ℝ) (τ x : ℝ) := traceV W (x+τ) - traceV V x

def Steady (V W : ℝ → ℝ) (τ : ℝ) : Prop :=
  ∀ x y : ℝ, x < y → diff V W τ x < 0 → diff V W τ y ≤ diff V W τ x

lemma log_diff (U : ℝ → ℝ) (V : ℝ → ℝ) {x y : ℝ}
    (hU : 0 < U x) (hV : 0 < V y) :
    Real.exp (Real.log (U x)-Real.log (V y)) = U x / V y := by
  rw [Real.exp_sub,Real.exp_log hU,Real.exp_log hV]

lemma diff_sign {τ c x : ℝ} (h : Occupied a R U V) (g : Occupied a S G W) :
    let H := Real.exp (-(a.alpha*τ))*portal W (x+τ) - Real.exp (c-a.alpha*τ)*portal V x
    (diff V W τ x < c → H < 0) ∧ (c < diff V W τ x → 0 < H) := by
  dsimp only
  have he : Real.exp (diff V W τ x) = portal W (x+τ)/portal V x :=
    log_diff _ _ (g.portal_pos _) (h.portal_pos _)
  rw [Real.exp_sub,Real.exp_neg]
  constructor
  · intro hi
    have ht := Real.exp_lt_exp.mpr hi
    rw [he,div_lt_iff₀ (h.portal_pos x)] at ht
    apply sub_neg.mpr
    field_simp
    exact ht
  · intro hi
    have ht := Real.exp_lt_exp.mpr hi
    rw [he,lt_div_iff₀ (h.portal_pos x)] at ht
    apply sub_pos.mpr
    field_simp
    exact ht

lemma bad_input (ha : a.IsAdmissible) (hα : 2 < a.alpha)
    (h : Occupied a R U V) (g : Occupied a S G W) {τ : ℝ} (hs : ¬ Steady V W τ) :
    ∃ d x y : ℝ, 0 < d ∧ d < Real.exp (-(a.alpha*τ)/a.p) ∧ x < y ∧
      G (Real.exp (x+τ)) < d*U (Real.exp x) ∧ d*U (Real.exp y) < G (Real.exp (y+τ)) := by
  unfold Steady at hs
  push Not at hs
  obtain ⟨x,y,hxy,hx,hy⟩ := hs
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hx hy)
  obtain ⟨hc₀,hcy⟩ := lt_min_iff.mp hc'
  let d := Real.exp ((c-a.alpha*τ)/a.p)
  have hd : 0 < d := Real.exp_pos _
  have hd' : d < Real.exp (-(a.alpha*τ)/a.p) := Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_right (by linarith) ha.p_pos)
  have heq : d^a.p = Real.exp (c-a.alpha*τ) := by
    unfold d
    rw [← Real.exp_mul,div_mul_cancel₀ _ ha.p_pos.ne']
  have hN := ha.1
  let : Nonempty (Fin a.N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  let B := wing e (((a.N:ℝ)-a.alpha)/2)
  have hb : Blade B := blade hN he (by linarith [ha.alpha_lt_N]) (by linarith)
  let f := fun r => loadR a.N a.alpha (srcU a.p G τ) r -
    d^a.p * loadR a.N a.alpha (srcU a.p U 0) r
  have hi (z : ℝ) : Integrable (fun r => B (z-axis r)*f r) (μ a.N) ∧
      (∫ r, B (z-axis r)*f r ∂μ a.N) =
        Real.exp (-(a.alpha*τ))*portal W (z+τ) - Real.exp (c-a.alpha*τ)*portal V z := by
    obtain ⟨hu,hu'⟩ := h.integral_repr ha he 0 z
    obtain ⟨hv,hv'⟩ := g.integral_repr ha he τ z
    have he' : (fun r => B (z-axis r)*f r) =
        fun r => B (z-axis r)*loadR a.N a.alpha (srcU a.p G τ) r -
           d^a.p*(B (z-axis r)*loadR a.N a.alpha (srcU a.p U 0) r) := by
      funext
      unfold f
      ring
    rw [he']
    refine ⟨hv.sub (hu.const_mul _),?_⟩
    unfold B
    rw [integral_sub hv (hu.const_mul _),integral_const_mul,hu',hv',heq]
    simp
  have hp (r : Ray) : 0 < rieszConstant a.N a.alpha * r.1^(a.alpha-(a.N:ℝ)) :=
    mul_pos (rieszConstant_pos ha.alpha_pos ha.alpha_lt_N) (Real.rpow_pos_of_pos r.2.out _)
  have hf (r : Ray) : f r =
      (rieszConstant a.N a.alpha * r.1^(a.alpha-(a.N:ℝ))) *
      (G (Real.exp (axis r+τ))^a.p - (d*U (Real.exp (axis r)))^a.p) := by
    unfold f axis loadR srcU
    rw [add_comm (Real.log r.1),Real.exp_add,Real.exp_log r.2.out,
      Real.exp_zero,one_mul,Real.mul_rpow hd.le (h.nn _ r.2.out.le)]
    ring
  have hsep : ¬ (∀ s ∈ (univ : Set Ray), ∀ t ∈ (univ : Set Ray),
      0 < f s → f t < 0 → axis s ≤ axis t) := by
    intro hsep
    obtain ⟨hx₁,hx₂⟩ := hi x
    obtain ⟨hy₁,hy₂⟩ := hi y
    have hx' := (diff_sign (c:=c) h g).1 hc
    have hy' := (diff_sign (c:=c) h g).2 hcy
    rw [← hx₂] at hx'
    rw [← hy₂] at hy'
    exact (not_le.mpr hy') (hb.preserve (Eventually.of_forall (fun _ => mem_univ _)) hsep hxy hx₁ hy₁ hx')
  push Not at hsep
  obtain ⟨s,_,t,_,hs,ht,hst⟩ := hsep
  rw [hf s] at hs
  rw [hf t] at ht
  refine ⟨d,axis t,axis s,hd,hd',hst,?_,?_⟩
  · by_contra! hh
    exact (not_le.mpr (sub_neg.mp (neg_of_mul_neg_right ht (hp t).le)))
      (Real.rpow_le_rpow (mul_nonneg hd.le (h.nn _ (Real.exp_pos _).le)) hh ha.p_pos.le)
  · by_contra! hh
    exact (not_le.mpr (sub_pos.mp (pos_of_mul_pos_right hs (hp s).le)))
      (Real.rpow_le_rpow (g.nn _ (Real.exp_pos _).le) hh ha.p_pos.le)

end HOContSlide
end
end
