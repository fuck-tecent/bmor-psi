import Conjectures.Tfc.Tf036.Rays

namespace Tf036Proof

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}

def src {N : ℕ} (p : ℝ) (u : Profile N) := absPow p u

def centered {N : ℕ} (u : Profile N) : Prop :=
  ∃ F : ℝ → ℝ, AntitoneOn F (Ici 0) ∧ ∀ᵐ x ∂volume, u x = F ‖x‖

structure Bounds {N : ℕ} (α p q L : ℝ) (u : Profile N) : Prop where
  int : Integrable (src p u) volume
  mass : 1/L ≤ ∫ x, src p u x
  mass_le : (∫ x, src p u x) ≤ L
  local_le : (∫ x, |u x|^2) + (∫ x, |u x|^q) ≤ L
  lower : ∀ᵐ x ∂volume, 1/L ≤ (src p u x)^(2/p-1) * (1+‖x‖)^((N:ℝ)-α)
  upper : ∀ᵐ x ∂volume, (src p u x)^(2/p-1) * (1+‖x‖)^((N:ℝ)-α) ≤ L
  center : ∀ᵐ x ∂volume, ‖x‖ < 1/L → 1/L ≤ (src p u x)^(q/p-1)
  cap : ∀ᵐ x ∂volume, src p u x ≤ L

def Uniform (N : ℕ) (α : ℝ) : Prop :=
  ∃ L d Q : ℝ, 1 ≤ L ∧ 0 < d ∧ d < 1-α/(N:ℝ) ∧ 4 < Q ∧
    ∀ p q : ℝ, 2-d < p → p < 2 → Q < q →
      ∀ u : Profile N, IsGroundState ⟨N,α,p,q⟩ u → centered u → Bounds α p q L u

end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036

variable {N : ℕ}

def charge (p q : ℝ) (f : Profile N) := localLq (2/p) f / 2 + localLq (q/p) f / q

def act (α : ℝ) (f : Profile N) := pairEnergy (rieszKernel N α) f f

def unit (p : ℝ) (u : Profile N) :=
  dilate ((∫ x, src p u x)^(-(N:ℝ)⁻¹)) (src p u)

def Candidate (p q : ℝ) (f : Profile N) : Prop :=
  NonnegativeAE f ∧ MemLp f (ENNReal.ofReal (2/p)) volume ∧
    MemLp f (ENNReal.ofReal (q/p)) volume ∧ ¬(f =ᵐ[volume] fun _ => 0)

def Key (N : ℕ) (α p q : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧
    (∀ {f : Profile N}, Candidate p q f → act α f ≤ M * (charge p q f)^(1+α/(N:ℝ))) ∧
    (∀ {u : Profile N} {L : ℝ}, 1 ≤ L → IsGroundState ⟨N,α,p,q⟩ u → Bounds α p q L u →
      act α (unit p u) = M * (charge p q (unit p u))^(1+α/(N:ℝ)) ∧
      M * (charge p q (unit p u))^(α/(N:ℝ)) ≤ 2*p*L)

def Single (N : ℕ) (α : ℝ) : Prop :=
  ∃ d Q : ℝ, 0 < d ∧ d < 1-α/(N:ℝ) ∧ 4 < Q ∧
    ∀ p q : ℝ, 2-d < p → p < 2 → Q < q →
      ∀ u v : Profile N, IsGroundState ⟨N,α,p,q⟩ u → centered u →
        IsGroundState ⟨N,α,p,q⟩ v → centered v → u =ᵐ[volume] v


end Height036
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
namespace Height036
variable {N : ℕ} {α a b c d : ℝ}

def atomAct (N : ℕ) (α a b : ℝ) :=
  pairEnergy (rieszKernel N α) (Height033.unitBall N a) (Height033.unitBall N b)

end Height036
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
namespace Height036
variable {N : ℕ} {α a b c d : ℝ}

lemma atomBounds (N : ℕ) (ha : 0 < a) (x : Space N) :
    0 ≤ unitBall N a x ∧ unitBall N a x ≤ a := by
  rw [ub_eq]
  exact ⟨mul_nonneg ha.le (pin_bounds _ _).1,
    mul_le_of_le_one_right ha.le (pin_bounds _ _).2⟩

lemma atomLp (N : ℕ) (a : ℝ) (p : ℝ≥0∞) : MemLp (unitBall N a) p (lebesgue N) := by
  change MemLp ((disk N a).indicator (fun _ => a)) p volume
  exact memLp_indicator_const p measurableSet_ball.nullMeasurableSet a
    (Or.inr measure_ball_lt_top.ne)

theorem atom_pair_int (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N)
    (ha : 0 < a) (hb : 0 < b) :
    Integrable (pairIntegrand (rieszKernel N α) (unitBall N a) (unitBall N b))
      ((lebesgue N).prod (lebesgue N)) := by
  let f := unitBall N a + unitBall N b
  have hn : NonnegativeAE f := Eventually.of_forall fun x => by
    exact add_nonneg (atomBounds N ha x).1 (atomBounds N hb x).1
  have hL (p : ℝ≥0∞) : MemLp f p (lebesgue N) := (atomLp N a p).add (atomLp N b p)
  apply (riesz_pair_integrable_of_memLp_one_two hN hα hαN hn (hL 1) (hL 2)).mono'
  · exact ((((ub_meas N a).comp measurable_fst).mul ((rieszKernel_measurable N α).comp
      (measurable_fst.sub measurable_snd))).mul
      ((ub_meas N b).comp measurable_snd)).aestronglyMeasurable
  · refine Eventually.of_forall fun p => ?_
    have hk := rieszKernel_nonneg hα hαN (p.1-p.2)
    have h₁ := (atomBounds N ha p.1).1
    have h₂ := (atomBounds N hb p.2).1
    dsimp only [f,pairIntegrand,Pi.add_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg h₁ hk) h₂)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (atomBounds N hb p.1).1) hk)
      (le_add_of_nonneg_left (atomBounds N ha p.2).1) h₂
      (mul_nonneg (add_nonneg h₁ (atomBounds N hb p.1).1) hk)

def atomField (N : ℕ) (α a : ℝ) (y z : Space N) :=
  rieszKernel N α z * unitBall N a (y-z)

def atomRow (N : ℕ) (α a b : ℝ) (y : Space N) :=
  b * ∫ z, atomField N α a y z

lemma atomField_int (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N)
    (ha : 0 < a) (y : Space N) : Integrable (atomField N α a y) (lebesgue N) := by
  have hs : HasCompactSupport (unitBall N a) :=
    HasCompactSupport.intro (isCompact_closedBall (0:Space N) (rad N a))
      (fun x hx => indicator_of_notMem (show x ∉ disk N a from
        fun h => hx (ball_subset_closedBall h)) _)
  have hb : ∀ᵐ x ∂lebesgue N, ‖unitBall N a x‖ ≤ a := by
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (atomBounds N ha x).1]
    exact (atomBounds N ha x).2
  have hi : Integrable (fun x => rieszKernel N α (y-x) * unitBall N a x) volume :=
    rieszKernel_convolution_integrable_of_bounded_compact_density hN hα hαN
      (ub_meas N a).aestronglyMeasurable hs hb y
  exact (hi.comp_sub_left y).congr (Eventually.of_forall fun x => by simp [atomField])

lemma atomInner (N : ℕ) (α a b : ℝ) (y : Space N) :
    (∫ x, pairIntegrand (rieszKernel N α) (unitBall N a) (unitBall N b) (x,y)) =
      (disk N b).indicator (atomRow N α a b) y := by
  rw [← integral_sub_left_eq_self _ volume y]
  by_cases hy : y ∈ disk N b
  · have he : unitBall N b y = b := indicator_of_mem hy _
    rw [indicator_of_mem hy,atomRow,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    simp only [pairIntegrand,show y-z-y = -z by abel,rieszKernel_neg,he,atomField]
    ring
  · have he : unitBall N b y = 0 := indicator_of_notMem hy _
    simp only [pairIntegrand,he,mul_zero,integral_zero,indicator_of_notMem hy]

lemma atomRow_spec (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N)
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (atomRow N α a b) (disk N b) volume ∧
    atomAct N α a b = ∫ y in disk N b, atomRow N α a b y := by
  let : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hi := atom_pair_int hN hα hαN ha hb
  have hm : MeasurableSet (disk N b) := measurableSet_ball
  have he := Eventually.of_forall (f:=ae (volume : Measure (Space N))) (atomInner N α a b)
  constructor
  · rw [← integrable_indicator_iff hm]
    exact hi.integral_prod_right.congr he
  · rw [atomAct,pairEnergy,integral_prod_symm _ hi,← integral_indicator hm]
    exact integral_congr_ae he

end Height036
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
namespace Height036
variable {N : ℕ} {α a b c d : ℝ}

def atomDist (N : ℕ) (α a b : ℝ) (x : Space N) (θ : UnitSphere N) :=
  backwardRayDistance (rad N a) (rad N b • x) θ ^ α

def atomTerm (N : ℕ) (α a b : ℝ) (x : Space N) (θ : UnitSphere N) :=
  (rad N b ^ N * b * (rieszConstant N α * a / α)) *
    ((atomDist N α a b x θ + atomDist N α a b x (antipodalSphere N θ))/2)

def atomScaled (N : ℕ) (α a b : ℝ) (x : Space N) :=
  rad N b ^ N * atomRow N α a b (rad N b • x)

lemma atom_dist_int (N : ℕ) (hα : 0 < α) (a b : ℝ) (x : Space N) :
    Integrable (atomDist N α a b x) (angularMeasure N) ∧
    Integrable (fun θ => atomDist N α a b x (antipodalSphere N θ)) (angularMeasure N) := by
  let : IsFiniteMeasure (angularMeasure N) := by unfold angularMeasure lebesgue; infer_instance
  have h : Continuous (atomDist N α a b x) :=
    (Real.continuous_rpow_const hα.le).comp (backwardRayDistance_continuous _ _)
  exact ⟨h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (h.comp (antipodalSphere N).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)⟩

lemma atom_term_int (N : ℕ) (hα : 0 < α) (a b : ℝ) (x : Space N) :
    Integrable (atomTerm N α a b x) (angularMeasure N) := by
  obtain ⟨hi,hj⟩ := atom_dist_int N hα a b x
  exact ((hi.add hj).div_const _).const_mul _

lemma atom_ray (hN : 1 ≤ N) (hα : 0 < α) (ha : 0 < a)
    {y : Space N} (hy : ‖y‖ < rad N a) (θ : UnitSphere N) :
    (∫ r in Ioi (0 : ℝ), r^(N-1)*atomField N α a y (r • θ.1)) =
      (rieszConstant N α*a/α) * (backwardRayDistance (rad N a) y θ)^α := by
  let d := backwardRayDistance (rad N a) y θ
  have hd : 0 < d := backwardRayDistance_pos (rad_pos N ha) hy θ
  calc
    _ = ∫ r in Ioi (0:ℝ), (Ioo 0 d).indicator
        (fun r : ℝ => (rieszConstant N α*a) * r^(α-1)) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hp : 0 < r := hr
      have hn := norm_positive_smul_sphere θ hp
      have hb := norm_sub_smul_lt_radius_iff (rad_pos N ha) hy θ hp.le
      have hm : y-r • θ.1 ∈ disk N a ↔ r ∈ Ioo 0 d := by
        simp only [disk,Metric.mem_ball,dist_zero_right,hb,mem_Ioo,hp,true_and,d]
      change r^(N-1) * (rieszKernel N α (r • θ.1) *
        (disk N a).indicator (fun _ => a) (y-r • θ.1)) = _
      by_cases h : r ∈ Ioo 0 d
      · have hne : r • θ.1 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hp.ne')
        simp only [indicator_of_mem h,indicator_of_mem (hm.mpr h),rieszKernel,
          rieszKernelWithOrigin,ite_eq_right hne,hn]
        have he : r^(N-1) * r^(α-(N:ℝ)) = r^(α-1) := by
          rw [← Real.rpow_natCast,Nat.cast_sub hN,Nat.cast_one,← Real.rpow_add hp]
          congr 1
          ring
        rw [← he]
        ring
      · simp only [indicator_of_notMem h,indicator_of_notMem (mt hm.mp h),mul_zero]
    _ = (rieszConstant N α*a) * ∫ r in Ioo 0 d, r^(α-1) := by
      rw [setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr
        (show Ioo 0 d ⊆ Ioi (0:ℝ) from fun _ h => h.1),integral_const_mul]
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hd.le,
        integral_rpow (Or.inl (by linarith : -1 < α-1)),sub_add_cancel,
        Real.zero_rpow hα.ne',sub_zero]
      dsimp only [d]
      ring

lemma atomScaled_terms (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N)
    (ha : 0 < a) (hb : a ≤ b) {x : Space N} (hx : x ∈ Metric.ball (0:Space N) 1) :
    atomScaled N α a b x = ∫ θ, atomTerm N α a b x θ ∂angularMeasure N := by
  have hp := rad_pos N (ha.trans_le hb)
  have hy : ‖rad N b • x‖ < rad N a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_lt_of_lt_one_right hp (by simpa only [Metric.mem_ball,dist_zero_right] using hx)).trans_le
      (rad_anti N ha hb)
  have hI : (∫ z, atomField N α a (rad N b • x) z) =
      (rieszConstant N α*a/α) * ∫ θ, atomDist N α a b x θ ∂angularMeasure N := by
    refine (integral_eq_angular_polar hN (atomField_int hN hα hαN ha _)).trans ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (atom_ray hN hα ha hy))
  obtain ⟨hi,hj⟩ := atom_dist_int N hα a b x
  have hinv : (∫ θ, atomDist N α a b x (antipodalSphere N θ) ∂angularMeasure N) =
      ∫ θ, atomDist N α a b x θ ∂angularMeasure N :=
    NewtonAngular.angular_integral_comp
      (LinearIsometryEquiv.neg ℝ : Space N ≃ₗᵢ[ℝ] Space N) (atomDist N α a b x)
  unfold atomScaled atomRow atomTerm
  rw [hI,integral_const_mul,integral_div,integral_add hi hj,hinv]
  ring

end Height036
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
namespace Height036
variable {N : ℕ} {α a b c d : ℝ}

def atomFactor (N : ℕ) (α : ℝ) :=
  rieszConstant N α / α / unitVolume N / (unitVolume N)^(α/N)

lemma atomFactor_pos (hα : 0 < α) (hαN : α < N) : 0 < atomFactor N α := by
  have hC := rieszConstant_pos hα hαN
  have hV := unitVolume_pos N
  unfold atomFactor
  positivity

lemma rad_ratio (N : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (b/a)^(-(2*(N:ℝ)⁻¹)) = (rad N b / rad N a)^2 := by
  have hV := unitVolume_pos N
  have hp := div_pos hb ha
  rw [rad,rad,volumeRadius,volumeRadius,ENNReal.toReal_ofReal (inv_pos.mpr ha).le,
    ENNReal.toReal_ofReal (inv_pos.mpr hb).le,← Real.div_rpow (by positivity) (by positivity)]
  rw [show b⁻¹ / unitVolume N / (a⁻¹ / unitVolume N) = (b/a)⁻¹ by field_simp,
    Real.inv_rpow hp.le,← Real.rpow_neg hp.le,← Real.rpow_mul_natCast hp.le]
  congr 1
  push_cast
  ring

lemma rad_factor (N : ℕ) (α : ℝ) (ha : 0 < a) :
    a * (rad N a)^α = a^(beta N α) / (unitVolume N)^(α/N) := by
  have hV := unitVolume_pos N
  rw [rad,volumeRadius,ENNReal.toReal_ofReal (inv_pos.mpr ha).le,
    ← Real.rpow_mul (by positivity),show (N:ℝ)⁻¹ * α = α/N by ring,
    Real.div_rpow (inv_pos.mpr ha).le hV.le,Real.inv_rpow ha.le,beta,
    Real.rpow_sub ha,Real.rpow_one]
  ring

lemma atom_distance_scale {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (x : Space N) (θ : UnitSphere N) :
    backwardRayDistance R (S • x) θ = R *
      (Real.sqrt (1 - (‖x‖^2-⟪x,θ.1⟫^2)*(S/R)^2) + ⟪x,θ.1⟫*(S/R)) := by
  rw [backwardRayDistance,real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos hS,
    show (S*⟪x,θ.1⟫)^2+R^2-(S*‖x‖)^2 =
      R^2*(1-(‖x‖^2-⟪x,θ.1⟫^2)*(S/R)^2) by field_simp; ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hR.le]
  field_simp
  ring

lemma atomDist_eq (α : ℝ) (ha : 0 < a) (hb : a ≤ b)
    {x : Space N} (hx : x ∈ Metric.ball (0:Space N) 1) (θ : UnitSphere N) :
    atomDist N α a b x θ = (rad N a)^α *
      (Real.sqrt (1 - (‖x‖^2-⟪x,θ.1⟫^2)*(rad N b/rad N a)^2) +
        ⟪x,θ.1⟫*(rad N b/rad N a))^α := by
  have hR := rad_pos N ha
  have hS := rad_pos N (ha.trans_le hb)
  have hy : ‖rad N b • x‖ < rad N a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hS]
    exact (mul_lt_of_lt_one_right hS (by simpa only [Metric.mem_ball,dist_zero_right] using hx)).trans_le
      (rad_anti N ha hb)
  have ht := backwardRayDistance_pos hR hy θ
  rw [atom_distance_scale hR hS] at ht
  rw [atomDist,atom_distance_scale hR hS,Real.mul_rpow hR.le
    (pos_of_mul_pos_right ht hR.le).le]

lemma atomTerm_eq (hN : 1 ≤ N) (α : ℝ) (ha : 0 < a) (hb : a ≤ b)
    {x : Space N} (hx : x ∈ Metric.ball (0:Space N) 1) (θ : UnitSphere N) :
    atomTerm N α a b x θ = atomFactor N α *
      angle N α (‖x‖^2) (⟪x,θ.1⟫) a b := by
  have hp := ha.trans_le hb
  have hv := unitVolume_pos N
  have hR := rad_pos N ha
  have hS := rad_pos N hp
  rw [atomTerm,atomDist_eq α ha hb hx θ,atomDist_eq α ha hb hx (antipodalSphere N θ),
    antipodalSphere_coe,inner_neg_right,neg_sq,neg_mul,← sub_eq_add_neg,
    angle,rad_ratio N ha hp]
  rw [Real.sqrt_sq (div_pos hS hR).le,rad_pow hN hp,atomFactor,
    ← mul_add,← mul_div_assoc,← mul_assoc]
  have h₁ : b⁻¹ / unitVolume N * b * (rieszConstant N α*a/α) * (rad N a)^α =
      rieszConstant N α / α / unitVolume N / unitVolume N^(α/N) * a^(beta N α) := by
    calc
      _ = rieszConstant N α / α / unitVolume N * (a*(rad N a)^α) := by
        rw [show b⁻¹ / unitVolume N * b = (unitVolume N)⁻¹ by field_simp]
        ring
      _ = _ := by rw [rad_factor N α ha]; ring
  rw [h₁]
  ring

end Height036
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
namespace Height036
variable {N : ℕ} {α a b c d : ℝ}

lemma atomScaled_spec (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N)
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (atomScaled N α a b) (Metric.ball (0:Space N) 1) volume ∧
    atomAct N α a b = ∫ x in Metric.ball (0:Space N) 1, atomScaled N α a b x := by
  obtain ⟨hi,he⟩ := atomRow_spec hN hα hαN ha hb
  have hS := rad_pos N hb
  let D := (disk N b).indicator (atomRow N α a b)
  have hm : MeasurableSet (disk N b) := measurableSet_ball
  have hD : Integrable D volume := hi.integrable_indicator hm
  have heq : (Metric.ball (0:Space N) 1).indicator (atomScaled N α a b) =
      fun x => rad N b ^ N * D (rad N b • x) := by
    funext x
    have hmem : rad N b • x ∈ disk N b ↔ x ∈ Metric.ball (0:Space N) 1 := by
      simp only [disk,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hS]
      exact mul_lt_iff_lt_one_right hS
    by_cases hx : x ∈ Metric.ball (0:Space N) 1
    · simp only [D,indicator_of_mem hx,indicator_of_mem (hmem.mpr hx),atomScaled]
    · simp only [D,indicator_of_notMem hx,indicator_of_notMem (mt hmem.mp hx),mul_zero]
  constructor
  · rw [← integrable_indicator_iff measurableSet_ball,heq]
    exact (hD.comp_smul hS.ne').const_mul _
  · rw [he,← integral_indicator hm,← integral_indicator measurableSet_ball,heq,
      integral_const_mul,Measure.integral_comp_smul volume D,finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hS _)),smul_eq_mul]
    change (∫ x, D x) = _
    field_simp

def angleLaw (N : ℕ) (α : ℝ) : Prop :=
  ∀ {g h a b c d : ℝ}, 0 ≤ g → g < 1 → h^2 ≤ g → 0 < a → 0 < c → a ≤ b → c ≤ d →
    (angle N α g h a b + angle N α g h c d)/2 +
      (if g ≤ 1/2 then angleCoeff N α * gap N α a c else 0) ≤
    angle N α g h ((a+c)/2) ((b+d)/2)

lemma anglePrice_pos (hα : 0 < α) (hαN : α < N) : 0 < angleCoeff N α := by
  have h₀ := hα.trans hαN
  have h₁ : 0 < 1 - α/N := sub_pos.mpr ((div_lt_one h₀).mpr hαN)
  unfold angleCoeff beta
  positivity

lemma gap_nonneg36 (N : ℕ) (α : ℝ) (ha : 0 < a) (hc : 0 < c) :
    0 ≤ gap N α a c := by unfold gap; positivity

lemma tinyBall_pos (N : ℕ) : 0 < volume.real (Metric.ball (0:Space N) (1/2)) :=
  ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne

end Height036
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
namespace Height036
variable {N : ℕ} {α a b c d : ℝ}

def atomEarn (N : ℕ) (α a c : ℝ) : Profile N :=
  (Metric.ball (0:Space N) (1/2)).indicator
    (fun _ => atomFactor N α * (angleCoeff N α * gap N α a c))

lemma atomEarn_le (hα : 0 < α) (hαN : α < N) (ha : 0 < a) (hc : 0 < c)
    (x : Space N) : atomEarn N α a c x ≤ atomFactor N α *
      (if ‖x‖^2 ≤ 1/2 then angleCoeff N α * gap N α a c else 0) := by
  have hp := atomFactor_pos hα hαN
  have hq := anglePrice_pos hα hαN
  have hg := gap_nonneg36 N α ha hc
  unfold atomEarn
  by_cases hx : x ∈ Metric.ball (0:Space N) (1/2)
  · rw [indicator_of_mem hx]
    rw [Metric.mem_ball,dist_zero_right] at hx
    rw [ite_eq_left (show ‖x‖^2 ≤ 1/2 by
      linarith only [pow_le_pow_left₀ (norm_nonneg x) hx.le 2])]
  · rw [indicator_of_notMem hx]
    split <;> positivity

lemma atomTerm_mid (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N) (hl : angleLaw N α)
    (ha : 0 < a) (hc : 0 < c) (hb : a ≤ b) (hd : c ≤ d)
    {x : Space N} (hx : x ∈ Metric.ball (0:Space N) 1) (θ : UnitSphere N) :
    (atomTerm N α a b x θ + atomTerm N α c d x θ)/2 + atomEarn N α a c x ≤
      atomTerm N α ((a+c)/2) ((b+d)/2) x θ := by
  have hsq : ‖x‖^2 < 1 := by
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact pow_lt_one₀ (norm_nonneg _) hx (by decide)
  have hi : ⟪x,θ.1⟫^2 ≤ ‖x‖^2 := by
    apply sq_le_sq.mpr
    simpa only [unitSphere_norm,mul_one,abs_norm] using abs_real_inner_le_norm x θ.1
  have h := mul_le_mul_of_nonneg_left (hl (sq_nonneg _) hsq hi ha hc hb hd)
    (atomFactor_pos hα hαN).le
  rw [atomTerm_eq hN α ha hb hx,atomTerm_eq hN α hc hd hx,
    atomTerm_eq hN α (show 0 < (a+c)/2 by positivity) (by linarith) hx]
  linarith only [h,atomEarn_le hα hαN ha hc x]

lemma atomScaled_mid (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N) (hl : angleLaw N α)
    (ha : 0 < a) (hc : 0 < c) (hb : a ≤ b) (hd : c ≤ d)
    {x : Space N} (hx : x ∈ Metric.ball (0:Space N) 1) :
    (atomScaled N α a b x + atomScaled N α c d x)/2 +
      sphereCoefficient N * atomEarn N α a c x ≤ atomScaled N α ((a+c)/2) ((b+d)/2) x := by
  let : IsFiniteMeasure (angularMeasure N) := by unfold angularMeasure lebesgue; infer_instance
  have hi := atom_term_int N hα a b x
  have hj := atom_term_int N hα c d x
  have hk := atom_term_int N hα ((a+c)/2) ((b+d)/2) x
  have hcst : Integrable (fun _ : UnitSphere N => atomEarn N α a c x) (angularMeasure N) :=
    integrable_const _
  have hm := integral_mono (((hi.add hj).div_const 2).add hcst) hk
    (fun θ => atomTerm_mid hN hα hαN hl ha hc hb hd hx θ)
  rw [atomScaled_terms hN hα hαN ha hb hx,atomScaled_terms hN hα hαN hc hd hx,
    atomScaled_terms hN hα hαN (show 0 < (a+c)/2 by positivity) (by linarith) hx]
  change (∫ θ, (atomTerm N α a b x + atomTerm N α c d x) θ / 2 + atomEarn N α a c x
    ∂angularMeasure N) ≤ _ at hm
  rw [integral_add ((hi.add hj).div_const 2) hcst,integral_div,
    integral_const,smul_eq_mul,angularMeasure_mass_allN hN] at hm
  simpa only [Pi.add_apply,integral_add hi hj] using hm

lemma atomEarn_mass (N : ℕ) (α a c : ℝ) :
    IntegrableOn (atomEarn N α a c) (Metric.ball (0:Space N) 1) volume ∧
    (∫ x in Metric.ball (0:Space N) 1, atomEarn N α a c x) =
      volume.real (Metric.ball (0:Space N) (1/2)) *
        (atomFactor N α * (angleCoeff N α * gap N α a c)) := by
  unfold atomEarn
  constructor
  · have hi : IntegrableOn (fun _ : Space N => atomFactor N α *
        (angleCoeff N α * gap N α a c)) (Metric.ball (0:Space N) (1/2)) volume :=
      integrableOn_const measure_ball_lt_top.ne
    exact (hi.integrable_indicator measurableSet_ball).integrableOn
  · rw [setIntegral_indicator measurableSet_ball,inter_eq_right.mpr
      (Metric.ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1)),setIntegral_const,smul_eq_mul]

theorem atom_mid_of_law (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N) (hl : angleLaw N α) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a b c d : ℝ}, 0 < a → 0 < c → a ≤ b → c ≤ d →
      (atomAct N α a b + atomAct N α c d)/2 + K*gap N α a c ≤
      atomAct N α ((a+c)/2) ((b+d)/2) := by
  have hS := sphereCoefficient_pos hN
  have hV := tinyBall_pos N
  have hF := atomFactor_pos hα hαN
  have hA := anglePrice_pos hα hαN
  refine ⟨sphereCoefficient N * volume.real (Metric.ball (0:Space N) (1/2)) *
    atomFactor N α * angleCoeff N α,by positivity,?_⟩
  intro a b c d ha hc hb hd
  have hp := ha.trans_le hb
  have hq := hc.trans_le hd
  obtain ⟨hi,ei⟩ := atomScaled_spec hN hα hαN ha hp
  obtain ⟨hj,ej⟩ := atomScaled_spec hN hα hαN hc hq
  obtain ⟨hk,ek⟩ := atomScaled_spec hN hα hαN (show 0 < (a+c)/2 by positivity)
    (show 0 < (b+d)/2 by positivity)
  obtain ⟨hn,en⟩ := atomEarn_mass N α a c
  have hm := setIntegral_mono_on (((hi.add hj).div_const 2).add (hn.const_mul (sphereCoefficient N)))
    hk measurableSet_ball (fun _ hx => atomScaled_mid hN hα hαN hl ha hc hb hd hx)
  change (∫ x in Metric.ball (0:Space N) 1,
    (atomScaled N α a b + atomScaled N α c d) x / 2 +
    sphereCoefficient N * atomEarn N α a c x) ≤ _ at hm
  rw [integral_add ((hi.add hj).div_const 2) (hn.const_mul (sphereCoefficient N)),integral_div,integral_const_mul,
    en] at hm
  simp only [Pi.add_apply,integral_add hi hj] at hm
  rw [ei,ej,ek]
  linarith only [hm]

end Height036
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
namespace Height036
variable {N : ℕ} {α a b c d : ℝ}
variable {A B : ℝ → ℝ}

abbrev tile : Measure (ℝ × ℝ) := (seg 1).prod (seg 1)

lemma on_tile : ∀ᵐ p ∂tile, p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 := by
  unfold tile seg
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

def tileAct (N : ℕ) (α : ℝ) (A : ℝ → ℝ) (p : ℝ × ℝ) :=
  atomAct N α (A p.1) (A p.2)

lemma layer_pair_int (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N) (h : Ladder A) :
    Integrable (pairIntegrand (rieszKernel N α) (layer N A) (layer N A))
      ((lebesgue N).prod (lebesgue N)) :=
  riesz_pair_integrable_of_memLp_one_two hN hα hαN
    (Eventually.of_forall fun x => h.nonneg x)
    (memLp_one_iff_integrable.mpr (h.mass hN).1) (h.l2 hN)

lemma tileAct_spec (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N) (h : Ladder A) :
    Integrable (tileAct N α A) tile ∧
    (∫ p, tileAct N α A p ∂tile) = act α (layer N A) := by
  let : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  let ν := (lebesgue N).prod (lebesgue N)
  let F := fun (p : ℝ × ℝ) (z : Space N × Space N) =>
    pairIntegrand (rieszKernel N α) (unitBall N (A p.1)) (unitBall N (A p.2)) z
  have hm : Measurable (uncurry F) :=
    ((atom_meas (h.meas.comp (measurable_fst.comp measurable_fst))
      (measurable_fst.comp measurable_snd)).mul ((rieszKernel_measurable N α).comp
        ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))).mul
      (atom_meas (h.meas.comp (measurable_snd.comp measurable_fst))
        (measurable_snd.comp measurable_snd))
  have hn (p : ℝ × ℝ) (hp : p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1)
      (z : Space N × Space N) : 0 ≤ F p z :=
    mul_nonneg (mul_nonneg (atom_bounds N (h.pos _ hp.1) _).1 (rieszKernel_nonneg hα hαN _))
      (atom_bounds N (h.pos _ hp.2) _).1
  have hp : ∀ᵐ p ∂tile, Integrable (F p) ν ∧ (∀ᵐ z ∂ν, 0 ≤ F p z) ∧
      (∫ z, F p z ∂ν) = tileAct N α A p := by
    filter_upwards [on_tile] with p hp
    exact ⟨atom_pair_int hN hα hαN (h.pos _ hp.1) (h.pos _ hp.2),.of_forall (hn p hp),rfl⟩
  have hz : ∀ᵐ z ∂ν, Integrable (fun p => F p z) tile ∧
      (∀ᵐ p ∂tile, 0 ≤ F p z) ∧ (∫ p, F p z ∂tile) =
        pairIntegrand (rieszKernel N α) (layer N A) (layer N A) z := by
    refine Eventually.of_forall fun z => ?_
    refine ⟨((h.point_int z.1).mul_const (rieszKernel N α (z.1-z.2))).mul_prod
      (h.point_int z.2),on_tile.mono fun p hp => hn p hp z,?_⟩
    unfold F pairIntegrand layer
    rw [integral_prod_mul (fun s => unitBall N (A s) z.1 * rieszKernel N α (z.1-z.2))
      (fun s => unitBall N (A s) z.2),integral_mul_const]
  obtain ⟨hi,he⟩ := nn_fubini hm hp hz
  have hj := hi.mpr (layer_pair_int hN hα hαN h)
  exact ⟨hj,he hj⟩

def tileGap (N : ℕ) (α : ℝ) (A B : ℝ → ℝ) (p : ℝ × ℝ) :=
  if p.1 < p.2 then gap N α (A p.1) (B p.1) else 0

lemma tileGap_meas (N : ℕ) (α : ℝ) (h : Ladder A) (g : Ladder B) :
    Measurable (tileGap N α A B) := by
  unfold tileGap gap
  have hm := h.meas
  have hn := g.meas
  apply Measurable.ite (measurableSet_lt measurable_fst measurable_snd) _ measurable_const
  fun_prop

lemma tileGap_nn (N : ℕ) (α : ℝ) (h : Ladder A) (g : Ladder B) :
    0 ≤ᵐ[tile] tileGap N α A B := by
  filter_upwards [on_tile] with p hp
  change 0 ≤ tileGap N α A B p
  unfold tileGap
  split
  · exact gap_nonneg36 _ _ (h.pos _ hp.1) (g.pos _ hp.1)
  · exact le_rfl

lemma tileGap_row (N : ℕ) (α : ℝ) (A B : ℝ → ℝ) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (∫ t, tileGap N α A B (s,t) ∂seg 1) = (1-s)*gap N α (A s) (B s) := by
  change (∫ t in Ioo (0:ℝ) 1, (Ioi s).indicator (fun _ => gap N α (A s) (B s)) t) = _
  have he : Ioo (0:ℝ) 1 ∩ Ioi s = Ioo s 1 := by
    ext x
    exact ⟨fun hx => ⟨hx.2,hx.1.2⟩,fun hx => ⟨⟨hs.1.trans hx.1,hx.2⟩,hx.1⟩⟩
  rw [setIntegral_indicator measurableSet_Ioi,he,setIntegral_const,Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr hs.2.le),smul_eq_mul]

end Height036
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
namespace Height036
variable {N : ℕ} {α a b c d : ℝ}

lemma angleLaw_sound (hN : 2 ≤ N) (hα : 0 < α) (hα' : α ≤ 1) :
    angleLaw N α :=
  fun hg hg' hh ha hc hb hd => angle_mid hN hα hα' hg hg' hh ha hc hb hd

theorem atom_mid (hN : 2 ≤ N) (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a b c d : ℝ}, 0 < a → 0 < c → a ≤ b → c ≤ d →
      (atomAct N α a b + atomAct N α c d)/2 + K*gap N α a c ≤
      atomAct N α ((a+c)/2) ((b+d)/2) := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact atom_mid_of_law (by omega) hα (by linarith) (angleLaw_sound hN hα hα')

end Height036
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
namespace Height036
variable {N : ℕ} {α a b c d : ℝ}
variable {A B : ℝ → ℝ}

lemma atomAct_swap (N : ℕ) (α a b : ℝ) : atomAct N α a b = atomAct N α b a :=
  pairEnergy_even_swap (rieszKernel_neg N α) _ _

lemma tile_mid (hN : 2 ≤ N) (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {A B : ℝ → ℝ}, Ladder A → Ladder B →
      ∀ᵐ p ∂tile, (tileAct N α A p + tileAct N α B p)/2 + K*tileGap N α A B p ≤
        tileAct N α (blend A B) p := by
  obtain ⟨K,hK,hle⟩ := atom_mid hN hα hα'
  refine ⟨K,hK,?_⟩
  intro A B h g
  filter_upwards [on_tile] with p hp
  unfold tileAct tileGap blend
  rcases lt_or_ge p.1 p.2 with hs|hs
  · rw [ite_eq_left hs]
    exact hle (h.pos _ hp.1) (g.pos _ hp.1) (h.mono hp.1 hp.2 hs.le) (g.mono hp.1 hp.2 hs.le)
  · rw [ite_eq_right (not_lt.mpr hs),mul_zero,add_zero,
      atomAct_swap N α (A p.1),atomAct_swap N α (B p.1),atomAct_swap N α ((A p.1+B p.1)/2)]
    exact (le_add_of_nonneg_right (mul_nonneg hK.le
      (gap_nonneg36 N α (h.pos _ hp.2) (g.pos _ hp.2)))).trans
        (hle (h.pos _ hp.2) (g.pos _ hp.2) (h.mono hp.2 hp.1 hs) (g.mono hp.2 hp.1 hs))

lemma layer_mid_joint (hN : 2 ≤ N) (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {A B : ℝ → ℝ}, Ladder A → Ladder B →
      Integrable (fun s => (1-s)*gap N α (A s) (B s)) (seg 1) ∧
      (act α (layer N A) + act α (layer N B))/2 + K*energy N α A B ≤
        act α (layer N (blend A B)) := by
  obtain ⟨K,hK,hle⟩ := tile_mid hN hα hα'
  refine ⟨K,hK,?_⟩
  intro A B h g
  have h₀ : 1 ≤ N := by omega
  have hαN : α < N := by
    have h₂ : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨hi,ei⟩ := tileAct_spec h₀ hα hαN h
  obtain ⟨hj,ej⟩ := tileAct_spec h₀ hα hαN g
  obtain ⟨hk,ek⟩ := tileAct_spec h₀ hα hαN (h.mid g)
  have hd : Integrable (tileGap N α A B) tile := by
    apply ((hk.sub ((hi.add hj).div_const 2)).div_const K).mono'
      (tileGap_meas N α h g).aestronglyMeasurable
    filter_upwards [hle h g,tileGap_nn N α h g] with p hp hn
    rw [Real.norm_of_nonneg hn,le_div_iff₀ hK,mul_comm]
    exact le_sub_iff_add_le'.mpr hp
  have he : (fun s => ∫ t, tileGap N α A B (s,t) ∂seg 1) =ᵐ[seg 1]
      (fun s => (1-s)*gap N α (A s) (B s)) :=
    on_seg.mono fun _ hs => tileGap_row N α A B hs
  have heq : (∫ p, tileGap N α A B p ∂tile) = energy N α A B :=
    (integral_prod _ hd).trans (integral_congr_ae he)
  refine ⟨hd.integral_prod_left.congr he,?_⟩
  have hm := integral_mono_ae (((hi.add hj).div_const 2).add (hd.const_mul K)) hk (hle h g)
  change (∫ p, (tileAct N α A + tileAct N α B) p / 2 + K*tileGap N α A B p ∂tile) ≤ _ at hm
  rw [integral_add ((hi.add hj).div_const 2) (hd.const_mul K),integral_div,integral_const_mul,
    heq,ek] at hm
  simpa only [Pi.add_apply,integral_add hi hj,ei,ej] using hm

theorem layer_mid (hN : 2 ≤ N) (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {A B : ℝ → ℝ}, Ladder A → Ladder B →
      (act α (layer N A) + act α (layer N B))/2 + K*energy N α A B ≤
        act α (layer N (blend A B)) := by
  obtain ⟨K,hK,h⟩ := layer_mid_joint hN hα hα'
  exact ⟨K,hK,fun ha hb => (h ha hb).2⟩

theorem layer_gap_integrable (hN : 2 ≤ N) (hα : 0 < α) (hα' : α ≤ 1)
    (ha : Ladder A) (hb : Ladder B) :
    Integrable (fun s => (1-s)*gap N α (A s) (B s)) (seg 1) := by
  obtain ⟨_,_,h⟩ := layer_mid_joint hN hα hα'
  exact (h ha hb).1

end Height036
end
end

end Tf036Proof
