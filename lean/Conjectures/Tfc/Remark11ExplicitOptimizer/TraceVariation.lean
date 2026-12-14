import Conjectures.Tfc.Remark11ExplicitOptimizer.ProfileMoments
import Conjectures.Tfc.Remark11ExplicitOptimizer.JacobiTransport

noncomputable section
open MeasureTheory Filter TfcRemark11SphereAux
open TfcTf000.GroundVariation TfcTf000.SphericalTests TfcTf000.PotentialComparison
open scoped Topology ENNReal

namespace TfcOptimizer
variable {N : ℕ} {α : ℝ} {u k : Profile N}

def traceBound (N : ℕ) (α : ℝ) :=
  ((N:ℝ)-α)/((N:ℝ)+α+2) + 2*((N:ℝ)-α+2)/((N:ℝ)+α+2)^2

def axisCoord (N : ℕ) (b : ℝ) (i : Fin (N+1)) (x : X N) := coord N i (stereo b x)

private theorem trace_scalar {n a M L D J W d t : ℝ}
    (ha : 0 < a) (hn : a < n) (hM : 0 < M)
    (hL : L = (n+2)*(n-a)/(2*a*(n+1))*M)
    (hD : D = M+L)
    (hd : d = (1-t)*(n-a)/(2*a*(n+1))*M)
    (h : (n+a+2)/(n+1) * (J + 2*t*(M/(n+1)+d) + t^2*D) ≤ W +
      (2-(n+a+2)/(n+1))*(2*t*(M/(n+1)) + t^2*M) +
      (2*(n+2)/(n+1)-(n+a+2)/(n+1))*(2*t*d + t^2*L) +
      2*((n+a+2)/(n+1))*a/(n+a)*(M/(n+1)+d+t*D)^2/D) :
    (n+a+2)/(n+1)*J ≤ W + 2/(n+1)^2*M := by
  have hn' := ha.trans hn
  rw [hD,hL,hd,show M + (n+2)*(n-a)/(2*a*(n+1))*M = n*(n+a+2)/(2*a*(n+1))*M by
    field_simp; ring] at h
  have h₁ : 0 ≤ (n-a)*(t+1)^2 * M := by have := sub_pos.mpr hn; positivity
  field_simp at h ⊢
  apply le_of_mul_le_mul_left _ (show 0 < n*(n+a)*(2*a) by positivity)
  linear_combination h + 2*a*(n+a) * h₁

open TfcTf000 (IsGroundState lebesgue coulombPair coulombPairIntegrand absPow)
private theorem shift_pair {P : TfcTf000.Parameters} {u k : TfcTf000.Profile P.N}
    (hg : IsGroundState P u)
    (hk : Measurable k) (hb : ∀ x, |k x| ≤ 1) (t : ℝ) :
    pair P u (fun x => k x + t) = pair P u k +
      2*t*linear P u k + t^2*TfcTf000.interaction P u := by
  let : SFinite (lebesgue P.N) := by unfold lebesgue; infer_instance
  let f := absPow P.p u
  let μ := (lebesgue P.N).prod (lebesgue P.N)
  let F := coulombPairIntegrand P f f
  have hF : Integrable F μ := hg.isSolution.1.coulomb_integrable hg.1
  have hi : Integrable (fun z => F z*k z.1) μ :=
    hF.mul_bdd (hk.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb z.1))
  have h₁ : (∫ z, F z*k z.1 ∂μ) = linear P u k := by
    rw [integral_prod _ hi]
    have h₂ := hg.isSolution.1.massL2_integrable
    have hq : Integrable (fun x => |u x|^P.q) (lebesgue P.N) := hg.isSolution.1.localLq_integrable hg.1.q_pos
    have hm : ∀ᵐ x ∂lebesgue P.N, ‖k x‖ ≤ 1 := ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x)
    unfold linear weight
    simp_rw [Real.rpow_two]
    rw [← integral_add (h₂.mul_bdd hk.aestronglyMeasurable hm)
      (hq.mul_bdd hk.aestronglyMeasurable hm)]
    apply integral_congr_ae
    filter_upwards [hg.isSolution.interaction_integrand_eq_local hg.1] with x hx
    have h : (∫ y, F (x,y) ∂lebesgue P.N) = |u x|^2 + |u x|^P.q := by
      simp only [F,coulombPairIntegrand]
      rw [integral_const_mul,mul_comm]
      exact hx
    rw [integral_mul_const,h,add_mul]
  have hkk : Integrable (coulombPairIntegrand P (f*k) (f*k)) μ := by
    refine (hi.mul_bdd (hk.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb z.2))).congr ?_
    filter_upwards with z
    simp only [F,coulombPairIntegrand,Pi.mul_apply,Function.comp_apply]
    ring
  have hkt : Integrable (coulombPairIntegrand P (f*k) (t • f)) μ := by
    refine (hi.const_mul t).congr ?_
    filter_upwards with z
    simp only [F,coulombPairIntegrand,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have htt : Integrable (coulombPairIntegrand P (t • f) (t • f)) μ := by
    refine (hF.const_mul (t^2)).congr ?_
    filter_upwards with z
    simp only [F,coulombPairIntegrand,Pi.smul_apply,smul_eq_mul]
    ring
  have he : coulombPair P (f*k) f = linear P u k := by
    refine Eq.trans (integral_congr_ae ?_) h₁
    filter_upwards with z
    simp only [F,coulombPairIntegrand,Pi.mul_apply]
    ring
  have hd : f * (fun x => k x + t) = f*k + t • f := by
    ext x
    simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h0 : TfcTf000.interaction P u = coulombPair P f f := hg.isSolution.1.interaction_eq_coulombPair hg.1
  change coulombPair P (f * (fun x => k x + t)) (f * (fun x => k x + t)) =
    coulombPair P (f*k) (f*k) + 2*t*linear P u k + t^2*TfcTf000.interaction P u
  rw [hd,TfcTf000.coulombPair_add_self hkk hkt htt,TfcTf000.coulombPair_smul_right,
    TfcTf000.coulombPair_smul_left,TfcTf000.coulombPair_smul_right,h0,he]
  ring

private theorem wInt {r : ℝ} (hi : Integrable (fun x => |u x|^r) volume)
    (hk : Measurable k) (hb : ∀ x, |k x| ≤ 1) :
    Integrable (fun x => |u x|^r * k x) volume :=
  hi.mul_bdd hk.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))

private theorem shift_weight {r : ℝ} (hi : Integrable (fun x => |u x|^r) volume)
    (hk : Measurable k) (hb : ∀ x, |k x| ≤ 1) (t : ℝ) :
    let g := fun x => k x + t
    weight u g r = weight u k r + t * ∫ x, |u x|^r ∧
    weight u (g*g) r = weight u (k*k) r + 2*t*weight u k r + t^2 * ∫ x, |u x|^r := by
  have h₁ := wInt hi hk hb
  have h₂ := wInt hi (hk.mul hk) (fun x => by
    change |k x*k x| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb x)).trans (hb x))
  dsimp only [weight,lebesgue]
  constructor
  · rw [← integral_const_mul,← integral_add h₁ (hi.const_mul t)]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add' h₂ (h₁.const_mul (2*t)),← integral_add (h₂.add (h₁.const_mul (2*t))) (hi.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.mul_apply,Pi.add_apply]
  ring

private theorem axis_sq (N : ℕ) (b : ℝ) (x : X N) :
    (∑ i, axisCoord N b i x ^ 2) = 1 := by
  have hh : ‖(stereo b x).val‖ = 1 :=
    by simpa only [Metric.mem_sphere,dist_zero_right] using (stereo b x).2
  change (∑ i, (stereo b x).val i ^ 2) = 1
  rw [← norm_sq_euc,hh,one_pow]

theorem axis_bd (b : ℝ) (i : Fin (N+1)) (x : X N) : |axisCoord N b i x| ≤ 1 := by
  have h := (Finset.single_le_sum (s := Finset.univ)
    (f := fun j => axisCoord N b j x ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq
      (axis_sq N b x)
  nlinarith [sq_abs (axisCoord N b i x)]

theorem axis_meas (b : ℝ) (i : Fin (N+1)) : Measurable (axisCoord N b i) := by
  have ht : Continuous (fun x : X N => b • x) := by fun_prop
  have h : Continuous (stereo (N := N) b) := (continuous_omegaFun.comp ht).subtype_mk _
  exact (coord N i).continuous.measurable.comp h.measurable

private theorem odd_weight (hc : centered u) (b r : ℝ) (i : Fin N) :
    weight u (axisCoord N b i.castSucc) r = 0 := by
  obtain ⟨g,_,_,he⟩ := hc
  let f (x : X N) := |g ‖x‖|^r * axisCoord N b i.castSucc x
  have hf : weight u (axisCoord N b i.castSucc) r = ∫ x, f x := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    unfold f
    rw [hx]
  have hn (x : X N) : f (-x) = -f x := by
    have hz : axisCoord N b i.castSucc (-x) = -axisCoord N b i.castSucc x := by
      change (omegaFun N (b • -x)) i.castSucc = -(omegaFun N (b • x)) i.castSucc
      simp [omegaFun_castSucc,OmegaFun]
    simp only [f,norm_neg,hz,mul_neg]
  have h := integral_neg_eq_self f volume
  simp_rw [hn,integral_neg] at h
  linarith

private theorem sum_weight (b : ℝ) {r : ℝ} (hi : Integrable (fun x => |u x|^r) volume) :
    (∑ i, weight u (axisCoord N b i * axisCoord N b i) r) = ∫ x, |u x|^r := by
  have h (i : Fin (N+1)) := wInt hi ((axis_meas b i).mul (axis_meas b i)) (fun x => by
    change |axisCoord N b i x*axisCoord N b i x| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (axis_bd b i x)).trans (axis_bd b i x))
  unfold weight lebesgue
  rw [← integral_finsetSum _ (fun i _ => h i)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.mul_apply,← sq,← Finset.mul_sum,axis_sq,mul_one]

theorem balance_axis (hN : 0 < N) (hu : admissible u) :
    ∃ b : ℝ, 0 < b ∧ axialMoment b u = meanPole N * mass u := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let F := fun (b : ℝ) (x : X N) => |u x|^2 * pole N b x
  have hi := mass_integrable hu
  have hm (b : ℝ) : AEStronglyMeasurable (F b) volume :=
    hi.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by unfold pole; fun_prop))
  have hb (b : ℝ) : ∀ᵐ x ∂volume, ‖F b x‖ ≤ |u x|^2 := by
    filter_upwards with x
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (pole_bound b x)
  have hc : Continuous (fun b => axialMoment b u) := by
    refine continuous_of_dominated hm hb hi (ae_of_all _ fun x => ?_)
    unfold pole
    have hg : Continuous (fun b : ℝ => 1+(b*‖x‖)^2) :=
      continuous_const.add ((continuous_id'.mul continuous_const).pow 2)
    exact continuous_const.mul ((continuous_const.div hg (fun b => by positivity)).sub continuous_const)
  have hlim : Tendsto (fun i : ℕ => axialMoment (i:ℝ) u) atTop (𝓝 (-mass u)) := by
    unfold mass
    rw [← integral_neg]
    refine tendsto_integral_of_dominated_convergence (F := fun i : ℕ => F (i:ℝ))
      _ (fun i => hm _) hi (fun i => hb _) ?_
    filter_upwards [(volume : Measure (X N)).ae_ne 0] with x hx
    have ht : Tendsto (fun i : ℕ => 1+((i:ℝ)*‖x‖)^2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hx)))
    simpa only [F,pole,zero_sub,mul_neg,mul_one] using
      (((tendsto_const_nhds (x := (2:ℝ))).div_atTop ht).sub_const 1).const_mul (|u x|^2)
  have hmass := (positive_moments hu).1
  have h₀ : axialMoment 0 u = mass u := by
    unfold axialMoment pole mass
    norm_num
  have h₁ : meanPole N * mass u < axialMoment 0 u := by
    rw [h₀]
    exact mul_lt_of_lt_one_left hmass ((div_lt_one (by positivity)).mpr (by linarith))
  have h₂ : 0 < meanPole N := by unfold meanPole; positivity
  obtain ⟨i,hi⟩ := (hlim.eventually (gt_mem_nhds (show -mass u < meanPole N * mass u by
    linarith [mul_pos h₂ hmass]))).exists
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc' (Nat.cast_nonneg (α := ℝ) i) hc.continuousOn
    (show meanPole N * mass u ∈ _ from ⟨hi.le,h₁.le⟩)
  exact ⟨b,lt_of_le_of_ne hb.1 (fun h => h₁.ne (by rw [h]; exact he.symm)),he⟩

private theorem last_bound (hg : IsGroundState (params N α) u)
    (hr : localTerm u = ((N:ℝ)+2)*(N-α)/(2*α*(N+1))*mass u)
    (hk : Measurable k) (hb : ∀ x, |k x| ≤ 1)
    (ha : weight u k 2 = mass u / ((N:ℝ)+1)) :
    p N α * pair (params N α) u k ≤ diagonal (params N α) u k +
      2/((N:ℝ)+1)^2 * mass u := by
  have hα : 0 < α := hg.1.2.1
  have hn : α < (N:ℝ) := hg.1.2.2.1
  have hu : admissible u := ⟨hg.isSolution.1.1,hg.isSolution.1.2,hg.isSolution.2.2.1⟩
  obtain ⟨hM,hL⟩ := positive_moments hu
  let d := weight u k (q N)
  let t := 1-((N:ℝ)+2)*d/localTerm u
  have he : d = (1-t)*((N:ℝ)-α)/(2*α*(N+1))*mass u := by
    unfold t
    field_simp
    rw [hr]
    field_simp
    ring
  have hi : Integrable (fun x => |u x|^(2:ℝ)) volume := by
    simpa only [Real.rpow_two] using mass_integrable hu
  obtain ⟨h₁,h₂⟩ := shift_weight hi hk hb t
  obtain ⟨h₃,h₄⟩ := shift_weight (moment_integrable hu) hk hb t
  rw [ha] at h₁ h₂
  simp only [Real.rpow_two] at h₁ h₂
  let j : Profile N := fun x => k x + t
  have hj : Measurable j := hk.add_const t
  have hbd (x) : |j x| ≤ 1+|t| :=
    (abs_add_le _ _).trans (add_le_add (hb x) le_rfl)
  have hvar := second_variation hg hj.aestronglyMeasurable hbd
  have hpair : pair (params N α) u j = pair (params N α) u k +
      2*t*(mass u/((N:ℝ)+1)+d) + t^2*interaction α u := by
    have hl : linear (params N α) u k = mass u/((N:ℝ)+1)+d := congrArg (· + d) ha
    rw [show pair (params N α) u j = _ from shift_pair (P := params N α) hg hk hb t,hl]
    rfl
  have hlin : linear (params N α) u j = mass u/((N:ℝ)+1)+d+t*interaction α u := by
    have hD : interaction α u = mass u + localTerm u := hg.isSolution.nehari hg.1
    change weight u j 2 + weight u j (q N) = _
    rw [hD,h₁,h₃]
    unfold d mass localTerm
    ring
  have hdiag : diagonal (params N α) u j = diagonal (params N α) u k +
      (2-p N α)*(2*t*(mass u/((N:ℝ)+1)) + t^2*mass u) +
      (q N-p N α)*(2*t*d+t^2*localTerm u) := by
    change (2-p N α)*weight u (j*j) 2 + (q N-p N α)*weight u (j*j) (q N) =
      ((2-p N α)*weight u (k*k) 2 + (q N-p N α)*weight u (k*k) (q N)) + _ + _
    rw [h₂,h₄]
    unfold d mass localTerm
    ring
  rw [hpair,hlin,hdiag] at hvar
  exact trace_scalar hα hn hM hr
    (show interaction α u = mass u + localTerm u from hg.isSolution.nehari hg.1) he hvar

private theorem trace_const (hg : IsGroundState (params N α) u)
    (hr : localTerm u = ((N:ℝ)+2)*(N-α)/(2*α*(N+1))*mass u) :
    (2-p N α)*mass u + (q N-p N α)*localTerm u + 2/((N:ℝ)+1)^2*mass u =
      p N α*(traceBound N α * interaction α u) := by
  have ha : 0 < α := hg.1.2.1
  have hn : α < (N:ℝ) := hg.1.2.2.1
  rw [show interaction α u = mass u + localTerm u from hg.isSolution.nehari hg.1,hr]
  unfold p q traceBound
  field_simp
  ring

/-- Trace of the second variation along all stereographic coordinates,
with a constant shift in the axial direction. -/
theorem trace_upper (hg : IsGroundState (params N α) u) (hc : centered u)
    (hr : localTerm u = ((N:ℝ)+2)*(N-α)/(2*α*(N+1))*mass u)
    {b : ℝ} (hb : 0 < b) (he : axialMoment b u = meanPole N * mass u) :
    (∑ i, pair (params N α) u (axisCoord N b i)) ≤ traceBound N α * interaction α u := by
  let P := params N α
  let z := axisCoord N b
  have hu : admissible u := ⟨hg.isSolution.1.1,hg.isSolution.1.2,hg.isSolution.2.2.1⟩
  have hi : Integrable (fun x => |u x|^(2:ℝ)) volume := by
    simpa only [Real.rpow_two] using mass_integrable hu
  have hdiag : (∑ i, diagonal P u (z i)) =
      (2-p N α)*mass u + (q N-p N α)*localTerm u := by
    change (∑ i, ((2-p N α)*weight u (z i * z i) 2 + (q N-p N α)*weight u (z i * z i) (q N))) = _
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      sum_weight b hi,sum_weight b (moment_integrable hu)]
    simp only [Real.rpow_two]
    rfl
  have ho (i : Fin N) : p N α * pair P u (z i.castSucc) ≤ diagonal P u (z i.castSucc) := by
    have h := second_variation (P := P) hg (axis_meas b i.castSucc).aestronglyMeasurable
      (axis_bd b i.castSucc)
    have hl : linear P u (axisCoord N b i.castSucc) = 0 := by
      exact (congrArg₂ (· + ·) (odd_weight hc b 2 i) (odd_weight hc b (q N) i)).trans (zero_add _)
    rw [hl,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,add_zero] at h
    exact h
  have he' : weight u (z (Fin.last N)) 2 = mass u / ((N:ℝ)+1) := by
    have hz : z (Fin.last N) = pole N b := funext (pole_stereo hb)
    rw [hz,weight]
    simp_rw [Real.rpow_two]
    exact he.trans (by unfold meanPole; ring)
  have hh := last_bound hg hr (axis_meas b (Fin.last N)) (axis_bd b (Fin.last N)) he'
  apply le_of_mul_le_mul_left _ (show 0 < p N α from hg.1.p_pos)
  rw [← trace_const hg hr,← hdiag,Finset.mul_sum,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  rw [add_assoc]
  exact add_le_add (Finset.sum_le_sum (fun i _ => ho i)) hh

end TfcOptimizer
