import Conjectures.Tfc.Tf015.OrderedProfiles
import Conjectures.Tfc.Tf015.AngularProfiles

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace Slide016
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

abbrev Ray := Ioi (0:ℝ)
abbrev μ (N : ℕ) := Measure.volumeIoiPow (N-1)

def ringInt (N : ℕ) (f : Space N → ℝ) (r : Ray) :=
  ∫ θ : TF016Angular.S N, f (r.1 • θ.1) ∂σ N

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
  let g := fun z : TF016Angular.S N × Ray =>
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

end Slide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace Slide016
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

lemma norm_swap {e : Space N} (he : ‖e‖ = 1) (θ : TF016Angular.S N) (t : ℝ) :
    ‖t • e-θ.1‖ = ‖e-t • θ.1‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,he,unit θ,
    real_inner_smul_left,real_inner_smul_right]
  ring

lemma angular_mean {e : Space N} (he : ‖e‖ = 1) (b r : ℝ) :
    (∫ θ : TF016Angular.S N, ‖e - r • θ.1‖^(-(2*b)) ∂σ N) = TF016Angular.F e b r := by
  apply integral_congr_ae
  filter_upwards with θ
  rw [den_norm he,← Real.rpow_two,← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

lemma wing_mean (hN : 1 ≤ N) {e : Space N} (he : ‖e‖ = 1) (b : ℝ)
    {x : ℝ} (hx : x ≠ 0) :
    (∫ θ : TF016Angular.S N, ‖Real.exp x • e - θ.1‖^(-(2*b)) ∂σ N) = wing e b x := by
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

end Slide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace Slide016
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
end Slide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace Slide016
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

end Slide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace Slide016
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

end Slide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace Slide016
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

end Slide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace Slide016
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

namespace SmoothDown

variable (H : SmoothDown V)

include H

lemma anti : StrictAnti V := by
  intro x y hxy
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope V (deriv V) hxy H.cts.continuousOn
    (fun z _ => H.d z)
  have hn := H.neg t
  rw [he,div_neg_iff] at hn
  exact sub_neg.mp (hn.resolve_left (by intro hh; linarith [hh.2])).1

lemma steep (l u : ℝ) : ∃ m : ℝ, 0 < m ∧ ∀ x y : ℝ,
    l ≤ x → x < y → y ≤ u → m*(y-x) ≤ V x-V y := by
  by_cases h : l ≤ u
  · obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h) H.dc.continuousOn
    refine ⟨-deriv V t,neg_pos.mpr (H.neg t),?_⟩
    intro x y hx hxy hy
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope V (deriv V) hxy H.cts.continuousOn
      (fun z _ => H.d z)
    have hd : deriv V z ≤ deriv V t := ht ⟨hx.trans hz.1.le,hz.2.le.trans hy⟩
    rw [he,div_le_iff₀ (sub_pos.mpr hxy)] at hd
    linarith
  · exact ⟨1,zero_lt_one,fun x y hx hxy hy => (h (hx.trans (hxy.le.trans hy))).elim⟩

lemma flat {m : ℝ} (hm : 0 < m) : ∃ t : ℝ, ∀ x y : ℝ,
    x < y → y ≤ t → V x-V y ≤ m*(y-x) := by
  obtain ⟨t,ht⟩ := eventually_atBot.mp (H.bot.eventually (eventually_gt_nhds (neg_neg_of_pos hm)))
  refine ⟨t,?_⟩
  intro x y hxy hy
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope V (deriv V) hxy H.cts.continuousOn
    (fun z _ => H.d z)
  have hd := ht z (hz.2.le.trans hy)
  rw [he,lt_div_iff₀ (sub_pos.mpr hxy)] at hd
  linarith

lemma step (l u : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, l ≤ x → x < y → y ≤ u →
      -m * (y-x) < (V (y+δ)-V y) - (V (x+δ)-V x) := by
  obtain ⟨ε,hε,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=l) (b:=u+1)).uniformContinuousOn_of_continuous H.dc.continuousOn) m hm
  obtain ⟨δ,hδ₀,hδ'⟩ := exists_between (lt_min hε zero_lt_one)
  obtain ⟨hδ₁,hδ₂⟩ := lt_min_iff.mp hδ'
  refine ⟨δ,hδ₀,?_⟩
  intro x y hx hxy hy
  let g := fun z : ℝ => V (z+δ)-V z
  have hD (z : ℝ) : HasDerivAt g (deriv V (z+δ)-deriv V z) z := by
    have h₁ := (H.d (z+δ)).comp_of_eq z ((hasDerivAt_id' z).add_const δ) rfl
    rw [mul_one] at h₁
    exact h₁.sub (H.d z)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope g (fun z => deriv V (z+δ)-deriv V z)
    hxy (fun z _ => (hD z).continuousAt.continuousWithinAt) (fun z _ => hD z)
  have h₁ := hx.trans hz.1.le
  have h₂ := hz.2.le.trans hy
  have h₃ := hδ (z+δ) ⟨by linarith,by linarith⟩ z ⟨h₁,by linarith⟩ (by
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hδ₀]
    exact hδ₁)
  rw [Real.dist_eq,he,abs_lt] at h₃
  exact (lt_div_iff₀ (sub_pos.mpr hxy)).mp h₃.1

end SmoothDown

def Obstruction (V W : ℝ → ℝ) (τ l u k : ℝ) : Prop :=
  ∃ x y : ℝ, l ≤ x+τ ∧ x < y ∧ y+τ ≤ u ∧ diff V W τ x < 0 ∧
    k*(traceV V x-traceV V y) ≤ diff V W τ y - diff V W τ x

theorem sliding (hf : SmoothDown (traceV V)) (hg : SmoothDown (traceV W))
    {A l u k : ℝ} (hk : 0 < k)
    (ho : ∀ τ, A ≤ τ → ¬ Steady V W τ → Obstruction V W τ l u k) :
    Steady V W A := by
  obtain ⟨m,hm,h₁⟩ := hg.steep l u
  obtain ⟨t,h₂⟩ := hf.flat hm
  let Bad := {τ | A ≤ τ ∧ ¬ Steady V W τ}
  have hb : u-t ∈ upperBounds Bad := by
    intro τ hτ
    by_contra! hbad
    obtain ⟨x,y,hx,hxy,hy,_,hd⟩ := ho τ hτ.1 hτ.2
    have hh := h₁ (x+τ) (y+τ) hx (by linarith) hy
    have hi := h₂ x y hxy (by linarith)
    unfold diff at hd
    linarith only [hh,hi,hd,mul_pos hk (sub_pos.mpr (hf.anti hxy))]
  have hbb : BddAbove Bad := ⟨u-t,hb⟩
  obtain ⟨n,hn,h₃⟩ := hf.steep (l-(u-t)) (u-A)
  obtain ⟨δ,hδ,h₄⟩ := hg.step l u (mul_pos hk hn)
  by_contra h
  have hne : Bad.Nonempty := ⟨A,le_rfl,h⟩
  obtain ⟨τ,hτ,hτ'⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup Bad) hδ)
  have hle := hb hτ
  obtain ⟨x,y,hx,hxy,hy,hd,hh⟩ := ho τ hτ.1 hτ.2
  have hh' := h₃ x y (by linarith) hxy (by linarith [hτ.1])
  have hv := h₄ (x+τ) (y+τ) hx (by linarith) hy
  have hw := hg.anti (show x+τ<x+τ+δ by linarith)
  have hnew : τ+δ ∈ Bad := by
    refine ⟨by linarith [hτ.1],fun hs => ?_⟩
    have hd' : diff V W (τ+δ) x < 0 := by
      rw [diff] at hd ⊢
      rw [← add_assoc]
      linarith only [hd,hw]
    have hineq := hs x y hxy hd'
    unfold diff at hineq hh
    rw [← add_assoc,← add_assoc] at hineq
    linarith only [hineq,hh,hv,mul_le_mul_of_nonneg_left hh' hk.le]
  exact (not_le.mpr (by linarith : sSup Bad < τ+δ)) (le_csSup hbb hnew)

end Slide016
end
end

section
open MeasureTheory Set Filter
open Slide016
noncomputable section
namespace Slide015

theorem moment_order {N : ℕ} {f g : Ray → ℝ} {d : ℝ} (hf : Integrable f (μ N))
    (hg : Integrable g (μ N)) (hf' : Integrable (fun r => r.1^2*f r) (μ N))
    (hg' : Integrable (fun r => r.1^2*g r) (μ N))
    (he : (∫ r, g r ∂μ N) = d*(∫ r,f r ∂μ N))
    (hs : ∀ r s : Ray, r < s → g r < d*f r → g s < d*f s)
    (hne : ¬(g =ᵐ[μ N] fun r => d*f r)) :
    (∫ r, r.1^2*g r ∂μ N) < d*(∫ r, r.1^2*f r ∂μ N) := by
  let B := {x : ℝ | ∃ r : Ray, g r < d*f r ∧ r.1 = x}
  have hn : B.Nonempty := by
    by_contra h
    have hle : 0 ≤ᵐ[μ N] (fun r => g r - d*f r) :=
      Eventually.of_forall fun r => sub_nonneg.mpr
        (le_of_not_gt fun ht => h ⟨r.1,r,ht,rfl⟩)
    have hz : (∫ r, g r - d*f r ∂μ N) = 0 := by
      rw [integral_sub hg (hf.const_mul d),integral_const_mul,he,sub_self]
    have ha := (integral_eq_zero_iff_of_nonneg_ae hle (hg.sub (hf.const_mul d))).mp hz
    exact hne (ha.mono fun _ hx => sub_eq_zero.mp hx)
  let k := sInf B
  have hlow : ∀ t ∈ B, 0 ≤ t := by
    rintro _ ⟨r,_,rfl⟩
    exact r.2.out.le
  have hk : 0 ≤ k := le_csInf hn hlow
  have hcross (r : Ray) (hr : g r > d*f r) : r.1 ≤ k := by
    apply le_csInf hn
    rintro _ ⟨s,ht,rfl⟩
    exact le_of_not_gt fun h => hr.not_ge (hs s r h ht).le
  let F := fun r : Ray => d*(r.1^2*f r) - r.1^2*g r - k^2*(d*f r-g r)
  have hfi : Integrable (fun r => d*f r-g r) (μ N) := (hf.const_mul d).sub hg
  have hfi2 : Integrable (fun r => d*(r.1^2*f r)-r.1^2*g r) (μ N) := (hf'.const_mul d).sub hg'
  have hi : Integrable F (μ N) := ((hf'.const_mul d).sub hg').sub (hfi.const_mul _)
  have hfac (r : Ray) : F r = (r.1^2-k^2)*(d*f r-g r) := by unfold F; ring
  have hF : 0 ≤ᵐ[μ N] F := by
    filter_upwards with r
    change 0 ≤ F r
    rw [hfac]
    rcases lt_trichotomy (g r) (d*f r) with ht|ht|ht
    · have hr : k ≤ r.1 := csInf_le ⟨0,hlow⟩ (show r.1 ∈ B from ⟨r,ht,rfl⟩)
      exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hk hr 2)) (sub_nonneg.mpr ht.le)
    · rw [ht,sub_self,mul_zero]
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ r.2.out.le (hcross r ht) 2))
        (sub_nonpos.mpr ht.le)
  have hpos : 0 < ∫ r, F r ∂μ N := by
    refine (integral_nonneg_of_ae hF).lt_of_ne ?_
    intro h
    have hz := (integral_eq_zero_iff_of_nonneg_ae hF hi).mp h.symm
    apply hne
    filter_upwards [hz,ray_ae N (Real.log k)] with r hr hne'
    have hdiff : r.1 ≠ k := fun hh => hne' (congrArg Real.log hh)
    have hsq : r.1^2-k^2 ≠ 0 := by
      rw [show r.1^2-k^2 = (r.1-k)*(r.1+k) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hdiff) (add_pos_of_pos_of_nonneg r.2.out hk).ne'
    change F r = 0 at hr
    rw [hfac] at hr
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left hsq)).symm
  unfold F at hpos
  rw [integral_sub hfi2 (hfi.const_mul (k^2)),
    integral_sub (hf'.const_mul d) hg',integral_const_mul,integral_const_mul,
    integral_sub (hf.const_mul d) hg,integral_const_mul,he,sub_self,mul_zero,sub_zero] at hpos
  exact sub_pos.mp hpos

end Slide015
end
end

section
open Set Filter Topology Slide016
noncomputable section
namespace Slide015

private lemma slide_of_deriv {f g : ℝ → ℝ} (hf : SmoothDown f) (hg : SmoothDown g)
    {τ x y : ℝ} (hxy : x < y)
    (hle : ∀ z ∈ Ioo x y, deriv g (z+τ) ≤ deriv f z) :
    g (y+τ)-f y ≤ g (x+τ)-f x := by
  let h := fun z : ℝ => g (z+τ)-f z
  have hd (z : ℝ) : HasDerivAt h (deriv g (z+τ)-deriv f z) z :=
    ((hg.d (z+τ)).comp_add_const z τ).sub (hf.d z)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope h (fun z => deriv g (z+τ)-deriv f z)
    hxy (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hn := sub_nonpos.mpr (hle z hz)
  rw [he,div_le_iff₀ (sub_pos.mpr hxy),zero_mul] at hn
  exact sub_nonpos.mp hn

private lemma lower_on_tail {f : ℝ → ℝ} {s : ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x)
    (ht : Tendsto f atTop (𝓝 s)) (hs : 0 < s) (l : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, l ≤ x → c ≤ f x := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_nhds (half_lt_self hs)))
  obtain ⟨t,_,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (le_max_left l R)) hc.continuousOn
  refine ⟨min (s/2) (f t),lt_min (half_pos hs) (hp t),?_⟩
  intro x hx
  rcases le_total x (max l R) with h|h
  · exact (min_le_right _ _).trans (hmin ⟨hx,h⟩)
  · exact (min_le_left _ _).trans (hR x ((le_max_right _ _).trans h)).le

private lemma deriv_scaled {f g : ℝ → ℝ} {z τ k b : ℝ}
    (hl : b ≤ (Real.exp z)^2 * (deriv f z+k))
    (hr : (Real.exp (z+τ))^2 * (deriv g (z+τ)+k) ≤ (Real.exp τ)^2*b) :
    deriv g (z+τ) ≤ deriv f z := by
  have e : (Real.exp (z+τ))^2 * (deriv g (z+τ)+k) ≤
      (Real.exp (z+τ))^2 * (deriv f z+k) := calc
    _ ≤ _ := hr
    _ ≤ (Real.exp τ)^2*((Real.exp z)^2*(deriv f z+k)) :=
      mul_le_mul_of_nonneg_left hl (sq_nonneg _)
    _ = _ := by rw [Real.exp_add,mul_pow]; ring
  have h := (mul_le_mul_iff_right₀ (show 0 < (Real.exp (z+τ))^2 by positivity)).mp e
  linarith only [h]

theorem start_slide {f g : ℝ → ℝ} {k m n : ℝ} (hf : SmoothDown f) (hg : SmoothDown g)
    (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hp : ∀ x, -k < deriv f x)
    (hu : Tendsto (fun x => (Real.exp x)^2 * (deriv f x + k)) atTop (𝓝 m))
    (hv : Tendsto (fun x => (Real.exp x)^2 * (deriv g x + k)) atTop (𝓝 n))
    (l : ℝ) : ∃ T : ℝ, ∀ τ ≥ T, ∀ x y : ℝ, l ≤ x+τ → x < y →
      g (y+τ)-f y ≤ g (x+τ)-f x := by
  have hexp : Tendsto (fun x : ℝ => (Real.exp x)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_exp_atTop
  have ht : Tendsto (fun x => deriv g x + k) atTop (𝓝 0) := by
    refine (hv.div_atTop hexp).congr' (Eventually.of_forall ?_)
    intro x
    have hx : (Real.exp x)^2 ≠ 0 := by positivity
    exact mul_div_cancel_left₀ _ hx
  have hder : Tendsto (fun x => -deriv g x) atTop (𝓝 k) := by
    simpa using (ht.sub_const k).neg
  obtain ⟨c,hc,hcl⟩ := lower_on_tail (f := fun x => -deriv g x) hg.dc.neg (fun x => neg_pos.mpr (hg.neg x)) hder hk l
  obtain ⟨L,hL⟩ := eventually_atBot.mp (hf.bot.eventually (eventually_gt_nhds (neg_neg_of_pos hc)))
  obtain ⟨b,hb,hbl⟩ := lower_on_tail (f := fun x => (Real.exp x)^2 * (deriv f x+k)) ((Real.continuous_exp.pow 2).mul (hf.dc.add continuous_const))
    (fun x => mul_pos (by positivity) (by linarith [hp x])) hu hm L
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hv.eventually (eventually_lt_nhds (lt_add_of_pos_right n hn)))
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((hexp.atTop_mul_const hb).eventually (eventually_ge_atTop (n+n)))
  refine ⟨max T (R-L),?_⟩
  intro τ hτ x y hx hxy
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hτ
  apply slide_of_deriv hf hg hxy
  intro z hz
  rcases le_total z L with hzL|hzL
  · have hc' := hcl (z+τ) (by linarith [hz.1])
    linarith only [hc',hL z hzL]
  · exact deriv_scaled (hbl z hzL) ((hR (z+τ) (by linarith)).le.trans (hT τ h₁))

theorem tail_slide {f g : ℝ → ℝ} {k m n : ℝ} (hf : SmoothDown f) (hg : SmoothDown g)
    (_hk : 0 < k) (_hm : 0 < m) (hn : 0 < n)
    (hu : Tendsto (fun x => (Real.exp x)^2 * (deriv f x + k)) atTop (𝓝 m))
    (hv : Tendsto (fun x => (Real.exp x)^2 * (deriv g x + k)) atTop (𝓝 n))
    {A : ℝ} (hc : n < (Real.exp A)^2*m) : ∃ a R : ℝ, a < A ∧ ∀ τ ≥ a, ∀ x y : ℝ,
      R ≤ x → x < y → g (y+τ)-f y ≤ g (x+τ)-f x := by
  have hgerm : ∀ᶠ a in 𝓝[<] A, n < (Real.exp a)^2*m :=
    (((Real.continuous_exp.pow 2).mul continuous_const).continuousWithinAt :
      Tendsto (fun a => (Real.exp a)^2*m) (𝓝[<] A) (𝓝 ((Real.exp A)^2*m))).eventually
      (eventually_gt_nhds hc)
  have hlt : ∀ᶠ a in 𝓝[<] A, a < A := self_mem_nhdsWithin
  obtain ⟨a,ha,hnm⟩ := (hlt.and hgerm).exists
  have hae : 0 < (Real.exp a)^2 := by positivity
  obtain ⟨b,hb,hbm⟩ := exists_between ((div_lt_iff₀' hae).mpr hnm)
  have hb0 := (div_pos hn hae).trans hb
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hu.eventually (eventually_gt_nhds hbm))
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hv.eventually (eventually_lt_nhds ((div_lt_iff₀' hae).mp hb)))
  refine ⟨a,max R (S-a),ha,?_⟩
  intro τ hτ x y hx hxy
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  apply slide_of_deriv hf hg hxy
  intro z hz
  apply deriv_scaled (hR z (h₁.trans hz.1.le)).le
  exact (hS (z+τ) (by linarith [hz.1])).le.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos a).le (Real.exp_le_exp.mpr hτ) _) hb0.le)

end Slide015
end
end
