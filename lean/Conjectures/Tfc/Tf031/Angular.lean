import Conjectures.Tfc.Tf031.Existence

namespace Tf031Proof

section
noncomputable section
namespace Height036

def beta (N : ℕ) (α : ℝ) := 1 - α/(N:ℝ)

def gap (N : ℕ) (α a c : ℝ) := (a-c)^2 / (a+c)^(1+α/(N:ℝ))

def angle (N : ℕ) (α g h a b : ℝ) :=
  let w := (b/a)^(-(2*(N:ℝ)⁻¹))
  let d := Real.sqrt (1 - (g-h^2)*w)
  a^(beta N α) * ((d + h*Real.sqrt w)^α + (d - h*Real.sqrt w)^α) / 2

def angleCoeff (N : ℕ) (α : ℝ) := beta N α * (α/(N:ℝ)) / 4096

end Height036
end
end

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

namespace Height033

def unitBall (N : ℕ) (u : ℝ) : Profile N :=
  (Metric.ball (0 : Space N) (volumeRadius N (ENNReal.ofReal u⁻¹))).indicator (fun _ => u)

def cross (N : ℕ) (u v : ℝ) (z : Space N) :=
  ∫ x, unitBall N u x * unitBall N v (x-z)

def nearPair (N : ℕ) (u v : ℝ) (z : Space N) :=
  criticalNearKernel N 0 z * (min u v - cross N u v z)

def farPair (N : ℕ) (u v : ℝ) (z : Space N) :=
  criticalFarKernel N 0 z * cross N u v z

def bal (N : ℕ) (u v : ℝ) :=
  (∫ z, farPair N u v z) - ∫ z, nearPair N u v z

end Height033
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height033.Pair

variable {N : ℕ} {u v : ℝ}


def rad (N : ℕ) (u : ℝ) := volumeRadius N (ENNReal.ofReal u⁻¹)
def disk (N : ℕ) (u : ℝ) := Metric.ball (0 : Space N) (rad N u)

lemma rad_pos (N : ℕ) (hu : 0 < u) : 0 < rad N u :=
  volumeRadius_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hu)).ne' ENNReal.ofReal_ne_top

lemma rad_pow (hN : 1 ≤ N) (hu : 0 < u) : rad N u ^ N = u⁻¹ / unitVolume N := by
  rw [rad, volumeRadius_pow hN (ENNReal.ofReal_pos.mpr (inv_pos.mpr hu)).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (inv_nonneg.mpr hu.le)]

lemma rad_anti (N : ℕ) (hu : 0 < u) (huv : u ≤ v) : rad N v ≤ rad N u := by
  have hv := hu.trans_le huv
  unfold rad volumeRadius
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hv.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hu.le)]
  have hC := unitVolume_pos N
  exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
    (by simpa only [one_div] using one_div_le_one_div_of_le hu huv)
    hC.le) (by positivity)

lemma disk_vol (hN : 1 ≤ N) (hu : 0 < u) : volume.real (disk N u) = u⁻¹ := by
  change (lebesgue N (Metric.ball 0 (volumeRadius N (ENNReal.ofReal u⁻¹)))).toReal = _
  rw [volumeRadius_ball_measure hN ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hu.le)]

lemma ub_even (x : Space N) : unitBall N u (-x) = unitBall N u x := by
  simp [unitBall, Set.indicator, Metric.mem_ball]

lemma ub_meas (N : ℕ) (u : ℝ) : Measurable (unitBall N u) :=
  measurable_const.indicator measurableSet_ball

lemma ub_eq (x : Space N) : unitBall N u x = u * ballIndicator N (rad N u) x := by
  by_cases hx : x ∈ disk N u
  · change (disk N u).indicator (fun _ => u) x = u * (disk N u).indicator (fun _ => (1:ℝ)) x
    simp [hx]
  · change (disk N u).indicator (fun _ => u) x = u * (disk N u).indicator (fun _ => (1:ℝ)) x
    simp [hx]

lemma cross_meas (N : ℕ) (u v : ℝ) : Measurable (cross N u v) := by
  have h : Measurable (uncurry (fun z x : Space N =>
      unitBall N u x * unitBall N v (x-z))) :=
    ((ub_meas N u).comp measurable_snd).mul ((ub_meas N v).comp
      (measurable_snd.sub measurable_fst))
  exact h.stronglyMeasurable.integral_prod_right.measurable

lemma cross_comm (z : Space N) : cross N u v z = cross N v u z := by
  unfold cross
  rw [← integral_sub_left_eq_self (fun x => unitBall N u x * unitBall N v (x-z)) volume z]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [show z - x - z = -x by abel, ← neg_sub x z, ub_even, ub_even, mul_comm]

lemma cross_row (z : Space N) :
    cross N u v z = u * v * ∫ y in disk N v, ballIndicator N (rad N u) (y-z) := by
  rw [cross_comm]
  unfold cross
  rw [← integral_indicator (show MeasurableSet (disk N v) from measurableSet_ball),
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [ub_eq (u:=u)]
  change (disk N v).indicator (fun _ => v) y * _ = _
  by_cases hy : y ∈ disk N v
  · rw [indicator_of_mem hy, indicator_of_mem hy]; ring
  · rw [indicator_of_notMem hy, indicator_of_notMem hy]; ring

lemma pin_bounds (R : ℝ) (x : Space N) :
    0 ≤ ballIndicator N R x ∧ ballIndicator N R x ≤ 1 := by
  by_cases hx : x ∈ Metric.ball (0 : Space N) R <;> simp [ballIndicator, hx]

lemma pin_int (R : ℝ) (z : Space N) :
    IntegrableOn (fun y => ballIndicator N R (y-z)) (disk N v) volume := by
  apply (integrableOn_const (C := (1 : ℝ)) (μ := (volume : Measure (Space N)))
    (s := disk N v) measure_ball_lt_top.ne).mono'
  · exact ((measurable_const.indicator measurableSet_ball).comp
      (measurable_id.sub measurable_const)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (pin_bounds R (y-z)).1]
    exact (pin_bounds R (y-z)).2

lemma cross_bounds (hN : 1 ≤ N) (hu : 0 < u) (hv : 0 < v) (z : Space N) :
    0 ≤ cross N u v z ∧ cross N u v z ≤ u := by
  rw [cross_row]
  refine ⟨mul_nonneg (by positivity) (integral_nonneg fun y => (pin_bounds _ _).1), ?_⟩
  calc
    _ ≤ u * v * ∫ _y in disk N v, (1:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact integral_mono (pin_int _ _) (integrableOn_const measure_ball_lt_top.ne)
        (fun y => (pin_bounds _ _).2)
    _ = u := by rw [setIntegral_const, smul_eq_mul, disk_vol hN hv]; field_simp

end Height033.Pair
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
open Height036
namespace Height035
variable {N : ℕ} {α a b c d : ℝ}

def F (N : ℕ) (α w : ℝ) := atomAct N α 1 (w ^ (-(N:ℝ)/2))

end Height035
end
end

section
-- AngularDefs

noncomputable section
open MeasureTheory Set Metric
namespace TF035Angular

abbrev X (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev S (N : ℕ) := sphere (0 : X N) 1
def σ (N : ℕ) : Measure (S N) := Measure.toSphere (volume : Measure (X N))

def Expand : Prop :=
  ∀ (N : ℕ) (α : ℝ), 1 ≤ N → 0 < α → α < min 2 (N:ℝ) →
  ∃ c : ℕ → ℝ, 0 < c 0 ∧ (∀ j, 0 ≤ c j) ∧
    ∀ e : X N, ‖e‖ = 1 → ∀ r ∈ Ico (0:ℝ) 1,
      HasSum (fun j => c j * r ^ (2*j))
        (∫ θ : S N, ‖e - r • (θ : X N)‖ ^ (α - (N:ℝ)) ∂σ N)

end TF035Angular
end

-- AngularSphere

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace Pointwise
namespace TF035Angular

variable {N : ℕ}

instance sphere_finite : IsFiniteMeasure (σ N) := by unfold σ; infer_instance
instance sphere_compact : CompactSpace (S N) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

lemma sphere_mass (hN : 1 ≤ N) : 0 < (σ N).real univ := by
  rw [σ,Measure.toSphere_real_apply_univ]
  simp only [X,finrank_euclideanSpace_fin]
  exact mul_pos (Nat.cast_pos.mpr hN) (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne)

lemma unit (θ : S N) : ‖(θ : X N)‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using θ.property

def rotate (L : X N ≃ₗᵢ[ℝ] X N) : S N ≃ₜ S N :=
  L.toHomeomorph.subtype (p:=fun x => x ∈ sphere 0 1) (q:=fun x => x ∈ sphere 0 1)
    (fun x => by simp)

lemma rotate_apply (L : X N ≃ₗᵢ[ℝ] X N) (θ : S N) :
    (rotate L θ : X N) = L (θ : X N) := rfl

lemma rotate_preserving (L : X N ≃ₗᵢ[ℝ] X N) : MeasurePreserving (rotate L) (σ N) (σ N) := by
  refine ⟨(rotate L).measurable,?_⟩
  ext A hA
  have hcone :
      (Ioo (0:ℝ) 1 • (Subtype.val '' (rotate L ⁻¹' A))) =
        L ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' A)) := by
    ext x
    rw [mem_preimage,Set.mem_smul,Set.mem_smul]
    constructor
    · rintro ⟨r,hr,_,⟨θ,hθ,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨rotate L θ,hθ,rfl⟩,(map_smul L r (θ : X N)).symm⟩
    · rintro ⟨r,hr,_,⟨θ,hθ,rfl⟩,he⟩
      refine ⟨r,hr,_,⟨(rotate L).symm θ,?_,rfl⟩,?_⟩
      · rw [mem_preimage,Homeomorph.apply_symm_apply]
        exact hθ
      · apply L.injective
        rw [map_smul,← rotate_apply,Homeomorph.apply_symm_apply,he]
  rw [Measure.map_apply (rotate L).measurable hA,σ,Measure.toSphere_apply' _ hA,
    Measure.toSphere_apply' _ ((rotate L).measurable hA),hcone,
    L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding]

lemma odd_sphere {x u : X N} (hxu : ⟪x,u⟫_ℝ = 0) (g : ℝ → ℝ) :
    (∫ θ : S N, ⟪u,(θ : X N)⟫_ℝ * g ⟪x,(θ : X N)⟫_ℝ ∂σ N) = 0 := by
  let L := (ℝ ∙ x).reflection
  have hx : L x = x := Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hu : L u = -u := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hxu)
  let f := fun θ : S N => ⟪u,(θ : X N)⟫_ℝ * g ⟪x,(θ : X N)⟫_ℝ
  have h (θ : S N) : f (rotate L θ) = -f θ := by
    have he := L.inner_map_map x (θ : X N)
    have hh := L.inner_map_map u (θ : X N)
    rw [hx] at he
    rw [hu,inner_neg_left,neg_eq_iff_eq_neg] at hh
    simp only [f,rotate_apply,he,hh,neg_mul]
  have he := (rotate_preserving L).integral_comp (rotate L).measurableEmbedding f
  simp_rw [h,integral_neg] at he
  change (∫ θ, f θ ∂σ N) = 0
  linarith


lemma integrable_sphere {f : S N → ℝ} (hf : Continuous f) : Integrable f (σ N) :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

lemma derive_sphere {F G D : ℝ → S N → ℝ} {x : ℝ}
    (hd : Continuous (Function.uncurry D)) (hp : ∀ θ, 0 < D x θ)
    (hf : ContinuousOn (Function.uncurry F) {p | 0 < D p.1 p.2})
    (hg : ContinuousOn (Function.uncurry G) {p | 0 < D p.1 p.2})
    (hder : ∀ t θ, 0 < D t θ → HasDerivAt (fun r => F r θ) (G t θ) t) :
    HasDerivAt (fun r => ∫ θ, F r θ ∂σ N) (∫ θ, G x θ ∂σ N) x := by
  let U : Set (ℝ × S N) := {p | 0 < D p.1 p.2}
  have ho : IsOpen U := isOpen_lt continuous_const hd
  obtain ⟨u,v,hu,-,hu',hv',huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=x)) (isCompact_univ (X:=S N)) ho
      (by rintro ⟨t,θ⟩ ⟨ht,-⟩; change t = x at ht; subst t; exact hp θ)
  have hx := hu.mem_nhds (hu' (mem_singleton x))
  obtain ⟨ε,hε,hε'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hx
  have hsub : closedBall x ε ×ˢ (univ : Set (S N)) ⊆ U :=
    fun _ h => huv ⟨hε' h.1, hv' h.2⟩
  obtain ⟨B,hB⟩ := ((isCompact_closedBall x ε).prod (isCompact_univ (X:=S N))).exists_bound_of_continuousOn
    (hg.mono hsub)
  have hc t (ht : t ∈ u) : Continuous (F t) := hf.comp_continuous
    (show Continuous (fun θ : S N => (t,θ)) from continuous_const.prodMk continuous_id)
    (fun θ => huv ⟨ht,hv' (mem_univ θ)⟩)
  have hc' : Continuous (G x) := hg.comp_continuous
    (show Continuous (fun θ : S N => (x,θ)) from continuous_const.prodMk continuous_id)
    (fun θ => hp θ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G)
    (closedBall_mem_nhds x hε) (Eventually.mono hx (fun t ht => (hc t ht).aestronglyMeasurable))
    (integrable_sphere (hc x (mem_of_mem_nhds hx))) hc'.aestronglyMeasurable
    (Eventually.of_forall fun θ t ht => hB (t,θ) ⟨ht,mem_univ _⟩) (integrable_const B)
    (Eventually.of_forall fun θ t ht => hder t θ (hsub (a:=(t,θ)) ⟨ht,mem_univ θ⟩))).2

end TF035Angular
end

-- AngularTangent

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace TF035Angular

variable {N : ℕ} {e u : X N} {r b : ℝ}

def cosine (e : X N) (θ : S N) : ℝ := ⟪e,(θ : X N)⟫_ℝ

lemma cosine_cont (e : X N) : Continuous (cosine e) :=
  continuous_const.inner continuous_subtype_val

def den (r z : ℝ) := 1 - 2*r*z + r^2

lemma den_norm (he : ‖e‖ = 1) (θ : S N) (r : ℝ) :
    den r (cosine e θ) = ‖e - r • (θ:X N)‖^2 := by
  rw [norm_sub_sq_real,he,norm_smul,unit,Real.norm_eq_abs,mul_one,sq_abs,
    real_inner_smul_right]
  unfold den cosine
  ring

lemma den_pos (he : ‖e‖ = 1) (hr : |r| < 1) (θ : S N) : 0 < den r (cosine e θ) := by
  rw [den_norm he]
  apply sq_pos_of_pos
  rw [norm_pos_iff,sub_ne_zero]
  intro h
  rw [h,norm_smul,unit,mul_one,Real.norm_eq_abs] at he
  exact hr.ne he

lemma power_cont (he : ‖e‖ = 1) (hr : |r| < 1) (p : ℝ) :
    Continuous (fun θ => den r (cosine e θ) ^ p) :=
  (show Continuous (fun θ => den r (cosine e θ)) by unfold den; unfold cosine; fun_prop).rpow_const
    (fun θ => Or.inl (den_pos he hr θ).ne')

def F (e : X N) (b r : ℝ) :=
  ∫ θ, den r (cosine e θ) ^ (-b) ∂σ N

def G (e : X N) (b r : ℝ) :=
  ∫ θ, cosine e θ * den r (cosine e θ) ^ (-b) ∂σ N

lemma tangent_odd (he : ‖e‖ = 1) (hu : ⟪e,u⟫_ℝ = 0) (b r t : ℝ) :
    (∫ θ, (cosine u θ - t * (‖u‖^2 * cosine e θ)) *
      den r (cosine e θ + t * cosine u θ) ^ (-b) ∂σ N) = 0 := by
  have h : ⟪e + t • u,u - (t*‖u‖^2) • e⟫_ℝ = 0 := by
    rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm e u,hu,he]
    ring
  refine Eq.trans ?_ (odd_sphere h (fun z => den r z ^ (-b)))
  apply integral_congr_ae
  filter_upwards with θ
  simp only [cosine,inner_sub_left,inner_add_left,real_inner_smul_left,mul_assoc]

lemma tangent_balance (he : ‖e‖ = 1) (hr : |r| < 1) (hu : ⟪e,u⟫_ℝ = 0) (b : ℝ) :
    ‖u‖^2 * G e b r =
      2*b*r * ∫ θ, (cosine u θ)^2 * den r (cosine e θ)^(-b-1) ∂σ N := by
  let D := fun (t : ℝ) (θ : S N) => den r (cosine e θ + t * cosine u θ)
  let L := fun (t : ℝ) (θ : S N) => cosine u θ - t * (‖u‖^2 * cosine e θ)
  let A := fun (t : ℝ) (θ : S N) => L t θ * D t θ ^ (-b)
  let B := fun (t : ℝ) (θ : S N) => (-(‖u‖^2 * cosine e θ)) * D t θ ^ (-b) +
    L t θ * ((-(2*r*cosine u θ)) * -b * D t θ ^ (-b-1))
  have hd : Continuous (Function.uncurry D) := by unfold D den Function.uncurry; unfold cosine; fun_prop
  have hc (p : ℝ) : ContinuousOn (fun x : ℝ × S N => D x.1 x.2 ^ p) {x | 0 < D x.1 x.2} :=
    hd.continuousOn.rpow_const (fun _ h => Or.inl (ne_of_gt h))
  have hf : ContinuousOn (Function.uncurry A) {x | 0 < D x.1 x.2} :=
    (show Continuous (Function.uncurry L) by unfold L Function.uncurry; unfold cosine; fun_prop).continuousOn.mul (hc _)
  have hg : ContinuousOn (Function.uncurry B) {x | 0 < D x.1 x.2} := by
    unfold B Function.uncurry
    exact ((show Continuous (fun x : ℝ × S N => -(‖u‖^2 * cosine e x.2)) by
      unfold cosine; fun_prop).continuousOn.mul (hc _)).add
      ((show Continuous (Function.uncurry L) by unfold L Function.uncurry; unfold cosine; fun_prop).continuousOn.mul
        ((show Continuous (fun x : ℝ × S N => -(2*r*cosine u x.2) * -b) by unfold cosine; fun_prop).continuousOn.mul
          (hc _)))
  have hder (t : ℝ) (θ : S N) (hpos : 0 < D t θ) :
      HasDerivAt (fun x => A x θ) (B t θ) t := by
    have hl : HasDerivAt (fun x => L x θ) (-(‖u‖^2 * cosine e θ)) t := by
      simpa only [one_mul] using
        (((hasDerivAt_id' t).mul_const (‖u‖^2 * cosine e θ)).const_sub (cosine u θ))
    have hD : HasDerivAt (fun x => D x θ) (-(2*r*cosine u θ)) t := by
      simpa only [D,den,one_mul] using
        (((((hasDerivAt_id' t).mul_const (cosine u θ)).const_add (cosine e θ)).const_mul
          (2*r)).const_sub 1).add_const (r^2)
    exact hl.mul (hD.rpow_const (p := -b) (Or.inl hpos.ne'))
  have h := derive_sphere (x:=0) hd (fun θ => by simpa [D] using den_pos he hr θ) hf hg hder
  have hz : (∫ θ, B 0 θ ∂σ N) = 0 := by
    have heq : (fun t => ∫ θ, A t θ ∂σ N) = fun _ => (0:ℝ) := funext (tangent_odd he hu b r)
    rw [heq] at h
    exact h.unique (hasDerivAt_const 0 0)
  have hi : Integrable (fun θ => cosine e θ * den r (cosine e θ)^(-b)) (σ N) := integrable_sphere ((cosine_cont e).mul (power_cont he hr (-b)))
  have hj : Integrable (fun θ => (cosine u θ)^2 * den r (cosine e θ)^(-b-1)) (σ N) := integrable_sphere (((cosine_cont u).pow 2).mul (power_cont he hr (-b-1)))
  have heq (θ) : B 0 θ =
      -(‖u‖^2) * (cosine e θ * den r (cosine e θ)^(-b)) +
       (2*b*r) * ((cosine u θ)^2 * den r (cosine e θ)^(-b-1)) := by
    simp only [B,L,D,zero_mul,add_zero,sub_zero]
    ring
  simp_rw [heq] at hz
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul] at hz
  unfold G
  linarith

end TF035Angular
end

-- AngularParts

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace TF035Angular

variable {N : ℕ} {e : X N} {r b : ℝ}

def tangent (e : X N) (i : Fin N) : X N := EuclideanSpace.single i 1 - (e i) • e

lemma orth_tan (he : ‖e‖ = 1) (i : Fin N) : ⟪e,tangent e i⟫_ℝ = 0 := by
  rw [tangent,real_inner_comm,inner_sub_left,real_inner_smul_left,
    EuclideanSpace.inner_single_left,real_inner_self_eq_norm_sq,he]
  simp

lemma norm_tan (he : ‖e‖ = 1) (i : Fin N) :
    ‖tangent e i‖^2 = 1 - e i ^2 := by
  rw [← real_inner_self_eq_norm_sq]
  have h := orth_tan he i
  calc
    _ = ⟪EuclideanSpace.single i (1:ℝ),tangent e i⟫_ℝ -
        e i * ⟪e,tangent e i⟫_ℝ := by rw [← real_inner_smul_left,← inner_sub_left]; rfl
    _ = _ := by
      rw [h,EuclideanSpace.inner_single_left]
      simp [tangent,pow_two]

lemma sum_sq (x : X N) : ∑ i, x i ^ 2 = ‖x‖^2 := by
  simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]

lemma sum_norm_tan (he : ‖e‖ = 1) : ∑ i, ‖tangent e i‖^2 = (N:ℝ)-1 := by
  simp only [norm_tan he,Finset.sum_sub_distrib,sum_sq,he]
  simp

lemma sum_cos_tan (he : ‖e‖ = 1) (θ : S N) :
    ∑ i, (cosine (tangent e i) θ)^2 = 1 - (cosine e θ)^2 := by
  have hx (i) : cosine (tangent e i) θ = (θ:X N) i - e i * cosine e θ := by
    simp [cosine,tangent,inner_sub_left,real_inner_smul_left,EuclideanSpace.inner_single_left]
  have hh : ∑ i, e i * (θ:X N) i = cosine e θ := by
    simp [cosine,PiLp.inner_apply,mul_comm]
  have heq (i) : (cosine (tangent e i) θ)^2 = (θ:X N) i ^ 2 -
      (2 * cosine e θ) * (e i * (θ:X N) i) + (cosine e θ)^2 * (e i)^2 := by rw [hx]; ring
  simp only [heq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,sum_sq,unit,he,hh]
  ring

lemma spherical_parts (he : ‖e‖ = 1) (hr : |r| < 1) (b : ℝ) :
    ((N:ℝ)-1) * G e b r =
      2*b*r * ∫ θ, (1 - cosine e θ ^2) * den r (cosine e θ)^(-b-1) ∂σ N := by
  have hi (i : Fin N) : Integrable (fun θ => (cosine (tangent e i) θ)^2 * den r (cosine e θ)^(-b-1)) (σ N) := integrable_sphere
    (((cosine_cont (tangent e i)).pow 2).mul (power_cont he hr (-b-1)))
  rw [← sum_norm_tan he,Finset.sum_mul]
  simp_rw [tangent_balance he hr (orth_tan he _) b,← sum_cos_tan he,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum]

end TF035Angular
end

-- AngularODE

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace TF035Angular

variable {N : ℕ} {e : X N} {r b : ℝ}

def moment (e : X N) (b r : ℝ) (p : ℝ → ℝ) :=
  ∫ θ, p (cosine e θ) * den r (cosine e θ) ^ (-b-1) ∂σ N

lemma moment_linear (he : ‖e‖ = 1) (hr : |r| < 1)
    {p f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {c d : ℝ} (h : ∀ z, p z = c*f z + d*g z) :
    moment e b r p = c * moment e b r f + d * moment e b r g := by
  have hi (u : ℝ → ℝ) (hu : Continuous u) :
      Integrable (fun θ => u (cosine e θ) * den r (cosine e θ)^(-b-1)) (σ N) :=
    integrable_sphere ((hu.comp (cosine_cont e)).mul (power_cont he hr _))
  unfold moment
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi f hf).const_mul c) ((hi g hg).const_mul d)]
  exact integral_congr_ae (Eventually.of_forall fun θ => by dsimp only; rw [h]; ring)

lemma derive_weight (he : ‖e‖ = 1) (hr : |r| < 1)
    {p : ℝ → ℝ} (hp : Continuous p) (b : ℝ) :
    HasDerivAt (fun t => ∫ θ, p (cosine e θ) * den t (cosine e θ)^(-b) ∂σ N)
      (moment e b r (fun z => p z * (2*b*(z-r)))) r := by
  let D := fun (t : ℝ) (θ : S N) => den t (cosine e θ)
  let A := fun (t : ℝ) (θ : S N) => p (cosine e θ) * D t θ^(-b)
  let B := fun (t : ℝ) (θ : S N) => p (cosine e θ) * (2*b*(cosine e θ-t)) * D t θ^(-b-1)
  have hd : Continuous (Function.uncurry D) := by unfold D den Function.uncurry cosine; fun_prop
  have hc (s : ℝ) : ContinuousOn (fun x : ℝ × S N => D x.1 x.2 ^ s) {x | 0 < D x.1 x.2} :=
    hd.continuousOn.rpow_const (fun _ h => Or.inl (ne_of_gt h))
  refine derive_sphere (F:=A) (G:=B) hd (den_pos he hr)
    ((show Continuous (fun x : ℝ × S N => p (cosine e x.2)) by unfold cosine; fun_prop).continuousOn.mul (hc _))
    ((show Continuous (fun x : ℝ × S N =>
      p (cosine e x.2) * (2*b*(cosine e x.2-x.1))) by unfold cosine; fun_prop).continuousOn.mul (hc _)) ?_
  intro t θ ht
  have hD : HasDerivAt (fun s => D s θ) (-(2*cosine e θ)+2*t) t := by
    unfold D den
    convert (((((hasDerivAt_id' t).const_mul 2).mul_const (cosine e θ)).const_sub 1).add
      ((hasDerivAt_id' t).pow 2)) using 1
    norm_num
  convert ((hD.rpow_const (p := -b) (Or.inl ht.ne')).const_mul (p (cosine e θ))) using 1
  unfold B
  ring

lemma move_den (he : ‖e‖ = 1) (hr : |r| < 1) (p : ℝ → ℝ) (b : ℝ) :
    (∫ θ, p (cosine e θ) * den r (cosine e θ)^(-b) ∂σ N) =
      moment e b r (fun z => p z * den r z) := by
  apply integral_congr_ae
  filter_upwards with θ
  rw [mul_assoc,mul_comm (den r (cosine e θ)),← Real.rpow_add_one (den_pos he hr θ).ne',sub_add_cancel]

def AngularLaw (N b : ℝ) (f g : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ u v : ℝ, HasDerivAt f u r ∧ HasDerivAt g v r ∧
    (1-r^2)*u = 2*b*r*f r + 2*(b+1-N)*g r ∧
    r*v+(N-1)*g r = 2*b*r*f r + r^2*u

lemma actual_system (he : ‖e‖ = 1) (hr : |r| < 1) (b : ℝ) :
    AngularLaw N b (F e b) (G e b) r := by
  let A := moment e b r (fun _ => 1)
  let B := moment e b r (fun z => z)
  let C := moment e b r (fun z => z^2)
  have heF : F e b r = (1+r^2)*A + (-(2*r))*B := by
    have h := move_den he hr (fun _ => 1) b
    simp only [one_mul] at h
    rw [F,h]
    exact moment_linear he hr continuous_const (show Continuous (fun z : ℝ => z) from continuous_id) (fun z => by unfold den; ring)
  have heG : G e b r = (1+r^2)*B + (-(2*r))*C := by
    rw [G,move_den he hr (fun z => z) b]
    exact moment_linear he hr (show Continuous (fun z : ℝ => z) from continuous_id) (by fun_prop) (fun z => by unfold den; ring)
  have hpart : ((N:ℝ)-1)*G e b r = 2*b*r*(1*A + (-1)*C) := by
    rw [spherical_parts he hr]
    exact congrArg (2*b*r * ·) (moment_linear (p:=fun z => 1-z^2) he hr continuous_const
      (by fun_prop) (fun z => by ring))
  have hdF : HasDerivAt (F e b) (2*b*B + (-(2*b*r))*A) r := by
    have h := derive_weight he hr (p:=fun _ => 1) continuous_const b
    simp only [one_mul] at h
    have h' : moment e b r (fun z => 2*b*(z-r)) = 2*b*B + (-(2*b*r))*A :=
      moment_linear he hr (show Continuous (fun z : ℝ => z) from continuous_id) continuous_const (fun z => by ring)
    rw [h'] at h
    exact h
  have hdG : HasDerivAt (G e b) (2*b*C + (-(2*b*r))*B) r := by
    have h := derive_weight he hr (p:=fun z => z) (show Continuous (fun z : ℝ => z) from continuous_id) b
    have h' : moment e b r (fun z => z*(2*b*(z-r))) = 2*b*C + (-(2*b*r))*B :=
      moment_linear he hr (by fun_prop) (show Continuous (fun z : ℝ => z) from continuous_id) (fun z => by ring)
    rw [h'] at h
    exact h
  refine ⟨_,_,hdF,hdG,?_,?_⟩
  · linear_combination -2*b*r*heF - 2*b*heG + 2*hpart
  · linear_combination -2*b*r*heF + hpart

end TF035Angular
end

-- AngularUnique

noncomputable section
namespace TF035Angular
open Filter Topology Set Metric

variable {N b : ℝ} {f g F₀ G₀ : ℝ → ℝ} {r : ℝ}

def gauge (N b r : ℝ) := r ^ (N-1) * (1-r^2) ^ (2*b+1-N)
def det (f g F₀ G₀ : ℝ → ℝ) (r : ℝ) := f r * G₀ r - g r * F₀ r

lemma det_law (h : AngularLaw N b f g r) (h' : AngularLaw N b F₀ G₀ r) :
    ∃ w : ℝ, HasDerivAt (det f g F₀ G₀) w r ∧ r*(1-r^2)*w =
      ((4*b+2-2*N)*r^2 - (N-1)*(1-r^2))*det f g F₀ G₀ r := by
  obtain ⟨u,v,hu,hv,h1,h2⟩ := h
  obtain ⟨U,V,hU,hV,H1,H2⟩ := h'
  refine ⟨_,(hu.mul hV).sub (hv.mul hU),?_⟩
  unfold det
  linear_combination (r*G₀ r-r^2*F₀ r)*h1 - (1-r^2)*F₀ r*h2 +
    (r^2*f r-r*g r)*H1 + (1-r^2)*f r*H2

lemma den_r_pos (hr : 0 ≤ r) (h1 : r < 1) : 0 < 1-r^2 := by nlinarith

lemma gauge_cont (hN : 1 ≤ N) (hr : 0 ≤ r) (h1 : r < 1) :
    ContinuousAt (gauge N b) r :=
  (continuousAt_id.rpow_const (Or.inr (sub_nonneg.mpr hN))).mul
    ((show ContinuousAt (fun x : ℝ => 1-x^2) r by fun_prop).rpow_const
      (Or.inl (den_r_pos hr h1).ne'))

lemma gauge_law (hr : 0 < r) (h1 : r < 1) (N b : ℝ) :
    ∃ w : ℝ, HasDerivAt (gauge N b) w r ∧ r*(1-r^2)*w =
      ((N-1)*(1-r^2) - (4*b+2-2*N)*r^2)*gauge N b r := by
  have hd : HasDerivAt (fun x : ℝ => 1-x^2) (-(2*r)) r := by
    convert (((hasDerivAt_id' r).pow 2).const_sub 1) using 1
    norm_num
  have hp := den_r_pos hr.le h1
  refine ⟨_,(Real.hasDerivAt_rpow_const (p:=N-1) (Or.inl hr.ne')).mul
    (hd.rpow_const (p:=2*b+1-N) (Or.inl hp.ne')),?_⟩
  unfold gauge
  rw [Real.rpow_sub_one hr.ne',Real.rpow_sub_one hp.ne']
  field_simp
  ring

lemma det_const (h : AngularLaw N b f g r) (h' : AngularLaw N b F₀ G₀ r)
    (hr : 0 < r) (h1 : r < 1) :
    HasDerivAt (fun x => gauge N b x * det f g F₀ G₀ x) 0 r := by
  obtain ⟨w,hw,he⟩ := det_law h h'
  obtain ⟨z,hz,he'⟩ := gauge_law hr h1 N b
  convert hz.mul hw using 1
  apply mul_left_cancel₀ (mul_pos hr (den_r_pos hr.le h1)).ne'
  linear_combination -(gauge N b r)*he - (det f g F₀ G₀ r)*he'

lemma zero_derivative {u : ℝ → ℝ} (hr : 0 ≤ r) (h1 : r < 1)
    (hc : ∀ x ∈ Ico (0:ℝ) 1, ContinuousAt u x)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u 0 x) : u r = u 0 := by
  rcases hr.eq_or_lt with h|h
  · rw [h]
  obtain ⟨x,-,hx⟩ := exists_hasDerivAt_eq_slope u (fun _ => 0) h
    (fun y hy => (hc y ⟨hy.1,hy.2.trans_lt h1⟩).continuousWithinAt)
    (fun y hy => hd y ⟨hy.1,hy.2.trans h1⟩)
  rw [sub_zero,eq_div_iff h.ne',zero_mul] at hx
  exact sub_eq_zero.mp hx.symm

lemma zero_det (hN : 1 ≤ N)
    (h : ∀ r ∈ Ico (0:ℝ) 1, AngularLaw N b f g r)
    (h' : ∀ r ∈ Ico (0:ℝ) 1, AngularLaw N b F₀ G₀ r)
    (hg : g 0 = 0) (hG : G₀ 0 = 0)
    (hr : 0 ≤ r) (h1 : r < 1) : det f g F₀ G₀ r = 0 := by
  have hc : ∀ x ∈ Ico (0:ℝ) 1, ContinuousAt (fun t => gauge N b t * det f g F₀ G₀ t) x := by
    intro x hx
    obtain ⟨_,hder,_⟩ := det_law (h x hx) (h' x hx)
    exact (gauge_cont hN hx.1 hx.2).mul hder.continuousAt
  have he := zero_derivative hr h1 hc (fun x hx =>
    det_const (h x ⟨hx.1.le,hx.2⟩) (h' x ⟨hx.1.le,hx.2⟩) hx.1 hx.2)
  have hz : det f g F₀ G₀ 0 = 0 := by simp [det,hg,hG]
  by_cases hr' : r = 0
  · rwa [hr']
  have hp : 0 < gauge N b r := mul_pos (Real.rpow_pos_of_pos (lt_of_le_of_ne hr (Ne.symm hr')) _)
    (Real.rpow_pos_of_pos (den_r_pos hr h1) _)
  simp only [hz,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hp.ne'

theorem system_unique (hN : 1 ≤ N)
    (h : ∀ r ∈ Ico (0:ℝ) 1, AngularLaw N b f g r)
    (h' : ∀ r ∈ Ico (0:ℝ) 1, AngularLaw N b F₀ G₀ r)
    (hg : g 0 = 0) (hG : G₀ 0 = 0) (h0 : f 0 = F₀ 0)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, 0 < F₀ r)
    (hr : 0 ≤ r) (h1 : r < 1) : f r = F₀ r := by
  have hc : ∀ x ∈ Ico (0:ℝ) 1, ContinuousAt (f / F₀) x := by
    intro x hx
    obtain ⟨_,_,hf,_⟩ := h x hx
    obtain ⟨_,_,hF,_⟩ := h' x hx
    exact hf.continuousAt.div hF.continuousAt (hp x hx).ne'
  have hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (f / F₀) 0 x := by
    intro x hx
    have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
    obtain ⟨u,_,hf,_,hu,_⟩ := h x hx'
    obtain ⟨U,_,hF,_,hU,_⟩ := h' x hx'
    have hz := zero_det hN h h' hg hG hx.1.le hx.2
    unfold det at hz
    have he : u*F₀ x - f x*U = 0 := by
      apply mul_left_cancel₀ (den_r_pos hx.1.le hx.2).ne'
      linear_combination F₀ x*hu - f x*hU - 2*(b+1-N)*hz
    convert hf.div hF (hp x hx').ne' using 1
    rw [he,zero_div]
  have he := zero_derivative hr h1 hc hd
  rw [Pi.div_apply,Pi.div_apply,h0,div_self (hp 0 ⟨le_rfl,zero_lt_one⟩).ne'] at he
  exact (div_eq_one_iff_eq (hp r ⟨hr,h1⟩).ne').mp he

end TF035Angular
end

-- AngularSeries

noncomputable section
namespace TF035Angular
open Filter Topology Set Metric

def Good (c : ℕ → ℝ) : Prop :=
  (∀ j, 0 < c j) ∧ Tendsto (fun j => c (j+1)/c j) atTop (𝓝 1)

def series (c : ℕ → ℝ) (x : ℝ) := ∑' j, c j * x^j

def ds (c : ℕ → ℝ) (x : ℝ) := ∑' j : ℕ, c j * (j:ℝ) * x^(j-1)

lemma shifted_ratio (a b : ℝ) :
    Tendsto (fun j : ℕ => ((j:ℝ)+a)/((j:ℝ)+b)) atTop (𝓝 1) := by
  have h := tendsto_atTop_add_const_right atTop b
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).add (h.const_div_atTop (a-b))
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with j hj
  field_simp
  ring

variable {c : ℕ → ℝ} {x : ℝ}

lemma good_diff (hc : Good c) : Good (fun j => c (j+1)*((j:ℝ)+1)) := by
  refine ⟨fun j => mul_pos (hc.1 _) (by positivity),?_⟩
  have h := (hc.2.comp (tendsto_add_atTop_nat 1)).mul (shifted_ratio 2 1)
  rw [one_mul] at h
  apply h.congr
  intro j
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
  rw [mul_div_mul_comm]
  ring_nf

lemma series_summable (hc : Good c) (hx : |x| < 1) :
    Summable (fun j => c j * x^j) := by
  by_cases hx0 : x = 0
  · subst x
    exact (hasSum_single (f:=fun j => c j * (0:ℝ)^j) 0
      (fun j hj => by simp [zero_pow hj])).summable
  apply summable_of_ratio_test_tendsto_lt_one hx
  · exact Eventually.of_forall fun j => mul_ne_zero (hc.1 j).ne' (pow_ne_zero j hx0)
  have h := hc.2.mul (tendsto_const_nhds (x:=|x|))
  rw [one_mul] at h
  apply h.congr
  intro j
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (hc.1 _).le,Real.norm_of_nonneg (hc.1 _).le,
    norm_pow,norm_pow,Real.norm_eq_abs,pow_succ]
  have hn := abs_pos.mpr hx0
  field_simp

lemma ds_summable (hc : Good c) (hx : |x| < 1) :
    Summable (fun j : ℕ => c j * (j:ℝ) * x^(j-1)) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] using series_summable (good_diff hc) hx

lemma series_deriv (hc : Good c) (hx : |x| < 1) :
    HasDerivAt (series c) (ds c x) x := by
  obtain ⟨r,hxr,hr⟩ := exists_between hx
  have hr' := lt_of_le_of_lt (abs_nonneg x) hxr
  refine hasDerivAt_tsum_of_isPreconnected (g:=fun (j : ℕ) (y : ℝ) => c j * y^j)
    (g':=fun (j : ℕ) (y : ℝ) => c j * (j:ℝ) * y^(j-1))
    (ds_summable hc (x:=r) (by rwa [abs_of_pos hr'])) (isOpen_Ioo (a:=-r) (b:=r))
    isPreconnected_Ioo ?_ ?_ (abs_lt.mp hxr) (series_summable hc hx) (abs_lt.mp hxr)
  · intro j y _
    convert (((hasDerivAt_id' y).pow j).const_mul (c j)) using 1
    ring
  · intro j y hy
    rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (hc.1 j).le (Nat.cast_nonneg j)),norm_pow,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hy).le _)
      (mul_nonneg (hc.1 j).le (Nat.cast_nonneg j))

lemma ds_shift (hc : Good c) (hx : |x| < 1) :
    HasSum (fun j : ℕ => c (j+1) * ((j:ℝ)+1) * x^j) (ds c x) := by
  have h := (hasSum_nat_add_iff' 1).mpr (ds_summable hc hx).hasSum
  simpa only [ds,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Finset.sum_range_one,Nat.cast_zero,
    mul_zero,zero_mul,sub_zero] using h

lemma ds_weight (hc : Good c) (hx : |x| < 1) :
    HasSum (fun j : ℕ => c j * (j:ℝ) * x^j) (x * ds c x) := by
  have h := (ds_summable hc hx).hasSum.mul_left x
  have he : (fun j : ℕ => x * (c j * (j:ℝ) * x^(j-1))) = (fun j => c j * (j:ℝ) * x^j) := by
    funext j
    cases j with
    | zero => simp
    | succ j => rw [Nat.succ_sub_one,pow_succ]; ring
  rw [he] at h
  exact h

end TF035Angular
end

-- AngularCoeff

noncomputable section
namespace TF035Angular
open Filter Topology Set

def ratio (N b : ℝ) (j : ℕ) : ℝ := (j+b)/((j:ℝ)+N/2)

def c (N b M : ℝ) : ℕ → ℝ
  | 0 => M
  | j+1 => ratio N b j * (((j:ℝ)+(b+1-N/2))/((j:ℝ)+1)) * c N b M j

def d (N b M : ℝ) (j : ℕ) := ratio N b j * c N b M j

variable {N b M x : ℝ}

lemma ratio_pos (hN : 0 < N) (hb : 0 < b) (j : ℕ) : 0 < ratio N b j :=
  by unfold ratio; positivity

lemma c_pos (hN : 0 < N) (hb : 0 < b) (ha : 0 < b+1-N/2) (hM : 0 < M) (j : ℕ) :
    0 < c N b M j := by
  induction j with
  | zero => exact hM
  | succ j ih =>
    rw [c]
    exact mul_pos (mul_pos (ratio_pos hN hb _) (by positivity)) ih

lemma c_good (hN : 0 < N) (hb : 0 < b) (ha : 0 < b+1-N/2) (hM : 0 < M) : Good (c N b M) := by
  have h := (shifted_ratio b (N/2)).mul (shifted_ratio (b+1-N/2) 1)
  rw [one_mul] at h
  refine ⟨c_pos hN hb ha hM,h.congr ?_⟩
  intro j
  rw [c,mul_div_cancel_right₀ _ (c_pos hN hb ha hM j).ne']
  rfl

lemma d_good (hN : 0 < N) (hb : 0 < b) (ha : 0 < b+1-N/2) (hM : 0 < M) : Good (d N b M) := by
  have hr : Tendsto (ratio N b) atTop (𝓝 1) := shifted_ratio b (N/2)
  have h := ((hr.comp (tendsto_add_atTop_nat 1)).div hr one_ne_zero).mul (c_good hN hb ha hM).2
  rw [div_one,one_mul] at h
  refine ⟨fun j => mul_pos (ratio_pos hN hb _) (c_pos hN hb ha hM _),h.congr ?_⟩
  intro j
  simp only [d,Pi.div_apply,Function.comp_apply]
  ring_nf

lemma recurrence₂ (hN : 0 < N) (b M : ℝ) (j : ℕ) :
    (N+2*j)*d N b M j = 2*(b+j)*c N b M j := by
  unfold d ratio
  have h : 0 < (j:ℝ)+N/2 := by positivity
  field_simp
  ring

lemma recurrence₁ (hN : 0 < N) (b M : ℝ) (j : ℕ) :
    c N b M (j+1) * ((j:ℝ)+1) - c N b M j * j =
      b*c N b M j + (b+1-N)*d N b M j := by
  have he : c N b M (j+1) * ((j:ℝ)+1) = ((j:ℝ)+(b+1-N/2))*d N b M j := by
    rw [c,d]
    field_simp
  rw [he]
  linear_combination (recurrence₂ hN b M j)/2

lemma series_law (hN : 0 < N) (hb : 0 < b) (ha : 0 < b+1-N/2) (hM : 0 < M)
    (hx : |x| < 1) :
    (1-x)*ds (c N b M) x = b*series (c N b M) x + (b+1-N)*series (d N b M) x ∧
    N*series (d N b M) x + 2*(x*ds (d N b M) x) =
      2*b*series (c N b M) x + 2*(x*ds (c N b M) x) := by
  have hc := c_good hN hb ha hM
  have hd := d_good hN hb ha hM
  have hc' : HasSum (fun j => c N b M j * x^j) (series (c N b M) x) :=
    (series_summable hc hx).hasSum
  have hd' : HasSum (fun j => d N b M j * x^j) (series (d N b M) x) :=
    (series_summable hd hx).hasSum
  constructor
  · rw [sub_mul,one_mul]
    apply ((ds_shift hc hx).sub (ds_weight hc hx)).unique
    have h := (hc'.mul_left b).add (hd'.mul_left (b+1-N))
    convert h using 1
    funext j
    linear_combination x^j * recurrence₁ hN b M j
  · apply ((hd'.mul_left N).add ((ds_weight hd hx).mul_left 2)).unique
    have h := (hc'.mul_left (2*b)).add ((ds_weight hc hx).mul_left 2)
    convert h using 1
    funext j
    linear_combination x^j * recurrence₂ hN b M j

def model (N b M r : ℝ) := series (c N b M) (r^2)
def companion (N b M r : ℝ) := r * series (d N b M) (r^2)

lemma model_system (hN : 0 < N) (hb : 0 < b) (ha : 0 < b+1-N/2) (hM : 0 < M)
    (r : ℝ) (hr : |r| < 1) :
    AngularLaw N b (model N b M) (companion N b M) r := by
  have h : |r^2| < 1 := by rw [abs_pow]; nlinarith [abs_nonneg r]
  have hs : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
    convert (hasDerivAt_id' r).pow 2 using 1
    norm_num
  have hf := (series_deriv (c_good hN hb ha hM) h).comp r hs
  have hg := (hasDerivAt_id' r).mul ((series_deriv (d_good hN hb ha hM) h).comp r hs)
  obtain ⟨h1,h2⟩ := series_law hN hb ha hM h
  refine ⟨_,_,hf,hg,?_,?_⟩
  · simp only [model,companion]
    linear_combination 2*r*h1
  · simp only [model,companion,Function.comp_apply]
    linear_combination r*h2

end TF035Angular
end

-- AngularExpansion

noncomputable section
namespace TF035Angular
open Filter Topology Set Metric MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ}

lemma F_zero (e : X N) (b : ℝ) : F e b 0 = (σ N).real univ := by
  simp [F,den,integral_const]

lemma G_zero (e : X N) (b : ℝ) : G e b 0 = 0 := by
  simpa [G,den,cosine] using
    (odd_sphere (x:=(0:X N)) (u:=e) (inner_zero_left _) (fun _ => 1))

lemma model_zero (N b M : ℝ) : model N b M 0 = M := by
  unfold model series
  rw [tsum_eq_single (0:ℕ)]
  · simp [c]
  intro j hj
  simp [zero_pow hj]

lemma model_pos {N b M : ℝ} (hN : 0 < N) (hb : 0 < b) (ha : 0 < b+1-N/2) (hM : 0 < M)
    {r : ℝ} (hr : |r| < 1) : 0 < model N b M r := by
  have h : |r^2| < 1 := by rw [abs_pow]; nlinarith [abs_nonneg r]
  exact (series_summable (c_good hN hb ha hM) h).tsum_pos
    (fun j => mul_nonneg (c_pos hN hb ha hM j).le (pow_nonneg (sq_nonneg _) _))
    0 (by simp [c,hM])

theorem angular_expansion : Expand := by
  intro N α hN hα hα'
  let b := ((N:ℝ)-α)/2
  let M := (σ N).real univ
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  have hb : 0 < b := by unfold b; linarith [(lt_min_iff.mp hα').2]
  have ha : 0 < b+1-(N:ℝ)/2 := by unfold b; linarith [(lt_min_iff.mp hα').1]
  have hM : 0 < M := sphere_mass hN
  refine ⟨c N b M,hM,fun j => (c_pos hn hb ha hM j).le,?_⟩
  intro e he r hr
  have hr' : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have hx : |r^2| < 1 := by rw [abs_pow]; nlinarith [abs_nonneg r]
  have hactual (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : AngularLaw N b (F e b) (G e b) t :=
    actual_system he (by rw [abs_of_nonneg ht.1]; exact ht.2) b
  have hmodel (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : AngularLaw N b (model N b M) (companion N b M) t :=
    model_system hn hb ha hM t (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have heq : F e b r = model N b M r :=
    system_unique h1 hactual hmodel (G_zero e b) (by simp [companion])
      ((F_zero e b).trans (model_zero _ _ M).symm)
      (fun t ht => model_pos hn hb ha hM (by rw [abs_of_nonneg ht.1]; exact ht.2)) hr.1 hr.2
  have hker (θ : S N) : ‖e - r • (θ:X N)‖^(α-(N:ℝ)) = den r (cosine e θ)^(-b) := by
    rw [den_norm he,← Real.rpow_two,← Real.rpow_mul (norm_nonneg _)]
    congr 1
    unfold b
    ring
  simp_rw [hker,pow_mul r 2]
  change HasSum _ (F e b r)
  rw [heq]
  exact (series_summable (c_good hn hb ha hM) hx).hasSum

end TF035Angular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
open Height036
namespace Height035
variable {N : ℕ} {α a b c d : ℝ}

lemma series_shape {f : ℝ → ℝ} {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j)
    (hf : ∀ w ∈ Ioc (0:ℝ) 1, HasSum (fun j => q j * w^j) (f w)) :
    MonotoneOn f (Ioc 0 1) ∧ ConvexOn ℝ (Ioc 0 1) f := by
  constructor
  · intro u hu v hv huv
    exact hasSum_le (fun j =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le huv j) (hq j))
      (hf u hu) (hf v hv)
  · refine ⟨convex_Ioc _ _,?_⟩
    intro u hu v hv p t hp ht hpt
    have hmem := (convex_Ioc (𝕜:=ℝ) 0 1) hu hv hp ht hpt
    simp only [smul_eq_mul] at hmem ⊢
    refine hasSum_le ?_ (hf _ hmem) (((hf u hu).mul_left p).add ((hf v hv).mul_left t))
    intro j
    have hqj := (convexOn_pow (𝕜:=ℝ) j).2
      (mem_Ici.mpr hu.1.le) (mem_Ici.mpr hv.1.le) hp ht hpt
    simp only [smul_eq_mul] at hqj
    rw [mul_left_comm p, mul_left_comm t, ← mul_add]
    exact mul_le_mul_of_nonneg_left hqj (hq j)

def shellAt (N : ℕ) (α : ℝ) (x : Space N) (r w : ℝ) :=
  ∫ θ : UnitSphere N, rieszKernel N α (√w • x-r • θ.1) ∂angularMeasure N

lemma root_norm (x : Space N) {w : ℝ} (hw : w ∈ Ioc (0:ℝ) 1) :
    ‖√w • x‖ ≤ ‖x‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hw.2)

lemma shell_norm {x : Space N} {r : ℝ} (hr : ‖x‖ < r) (hx : x ≠ 0)
    (w : ℝ) (θ : UnitSphere N) :
    ‖√w • x-r • θ.1‖ = r*‖‖x‖⁻¹ • x - (√w * (‖x‖/r)) • θ.1‖ := by
  have h := norm_pos_iff.mpr hx
  have h' := h.trans hr
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg h'.le (norm_nonneg _))).mp
  rw [mul_pow,norm_sub_sq_real,norm_sub_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg w),
    abs_of_pos h',abs_of_pos (inv_pos.mpr h),abs_of_nonneg (mul_nonneg
      (Real.sqrt_nonneg w) (div_pos h h').le),unitSphere_norm,
    real_inner_smul_left,real_inner_smul_right]
  field_simp
  ring

lemma shell_shape (hN : 1 ≤ N) (hα : 0 < α) (hα' : α < 2) (hαN : α < N)
    {x : Space N} {r : ℝ} (hr : ‖x‖ < r) :
    MonotoneOn (shellAt N α x r) (Ioc 0 1) ∧ ConvexOn ℝ (Ioc 0 1) (shellAt N α x r) := by
  by_cases hx : x = 0
  · subst x
    rw [show shellAt N α 0 r = fun _ => shellAt N α 0 r 0 by funext; simp [shellAt]]
    exact ⟨fun _ _ _ _ _ => le_rfl,convexOn_const _ (convex_Ioc _ _)⟩
  have hp := norm_pos_iff.mpr hx
  have hrp := hp.trans hr
  have he : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  obtain ⟨c,_,hc,hs⟩ := TF035Angular.angular_expansion N α hN hα (lt_min hα' hαN)
  let C := rieszConstant N α * r^(α-(N:ℝ))
  have hC : 0 < C := mul_pos (rieszConstant_pos hα hαN) (Real.rpow_pos_of_pos hrp _)
  refine series_shape (q:=fun j => C * (c j * ((‖x‖/r)^2)^j))
    (fun j => mul_nonneg hC.le (mul_nonneg (hc j) (pow_nonneg (sq_nonneg _) _))) ?_
  intro w hw
  let t := √w * (‖x‖/r)
  have ht : t ∈ Ico (0:ℝ) 1 :=
    ⟨mul_nonneg (Real.sqrt_nonneg _) (div_pos hp hrp).le,
      (mul_le_of_le_one_left (div_pos hp hrp).le (Real.sqrt_le_one.mpr hw.2)).trans_lt
        ((div_lt_one hrp).mpr hr)⟩
  have hterm (θ : UnitSphere N) : rieszKernel N α (√w • x - r • θ.1) =
      C * ‖‖x‖⁻¹ • x - t • θ.1‖ ^ (α-(N:ℝ)) := by
    have hn : √w • x - r • θ.1 ≠ 0 := sub_ne_zero.mpr fun hh =>
      ((root_norm x hw).trans_lt hr).ne ((congrArg norm hh).trans
        (norm_positive_smul_sphere θ hrp))
    rw [rieszKernel,rieszKernelWithOrigin,ite_eq_right hn,shell_norm hr hx,
      Real.mul_rpow hrp.le (norm_nonneg _),← mul_assoc]
  unfold shellAt
  simp_rw [hterm]
  rw [integral_const_mul]
  have hsum := (hs _ he t ht).mul_left C
  convert hsum using 1 <;> try rfl
  funext j
  dsimp only [t]
  rw [pow_mul,mul_pow,Real.sq_sqrt hw.1.le,mul_pow]
  ring

end Height035
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
open Height036
namespace Height035
variable {N : ℕ} {α a b c d : ℝ}

def potTerm (N : ℕ) (α R : ℝ) (y z : Space N) :=
  rieszKernel N α (y-z) * ballIndicator N R z

def pot (N : ℕ) (α R : ℝ) (y : Space N) := ∫ z, potTerm N α R y z

lemma potTerm_int (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N)
    (R : ℝ) (y : Space N) : Integrable (potTerm N α R y) (lebesgue N) := by
  have hs : HasCompactSupport (ballIndicator N R) :=
    HasCompactSupport.intro (isCompact_closedBall (0:Space N) R)
      (fun z hz => indicator_of_notMem (show z ∉ Metric.ball (0:Space N) R from
        fun h => hz (ball_subset_closedBall h)) _)
  have hb : ∀ᵐ z ∂lebesgue N, ‖ballIndicator N R z‖ ≤ 1 := by
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (pin_bounds R z).1]
    exact (pin_bounds R z).2
  exact rieszKernel_convolution_integrable_of_bounded_compact_density hN hα hαN
    (ballIndicator_memLp N 1 R).aestronglyMeasurable hs hb y

def potSlice (N : ℕ) (α R : ℝ) (x : Space N) (w : ℝ) (r : Ioi (0:ℝ)) :=
  ∫ θ : UnitSphere N, potTerm N α R (√w • x) (r.1 • θ.1) ∂angularMeasure N

lemma pot_spec (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N)
    (R : ℝ) (x : Space N) (w : ℝ) :
    Integrable (potSlice N α R x w) (Measure.volumeIoiPow (N-1)) ∧
    pot N α R (√w • x) =
      ∫ r, potSlice N α R x w r ∂Measure.volumeIoiPow (N-1) := by
  let : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let : IsFiniteMeasure (angularMeasure N) := by unfold angularMeasure lebesgue; infer_instance
  let : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let f := potTerm N α R (√w • x)
  have hi : Integrable f (lebesgue N) := potTerm_int hN hα hαN _ _
  have hprod := polar_integrable hN hi
  constructor
  · unfold potSlice
    simpa only [polarIntegrand_apply,f] using hprod.integral_prod_right
  calc
    _ = ∫ z : ({(0 : Space N)}ᶜ : Set (Space N)), f z
          ∂(lebesgue N).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,
        restrict_compl_singleton]
      rfl
    _ = ∫ z, polarIntegrand N f z
          ∂(angularMeasure N).prod (Measure.volumeIoiPow (N - 1)) := by
      have h := (lebesgue N).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (homeomorphUnitSphereProd (Space N)).measurableEmbedding (polarIntegrand N f)
      simpa only [polarIntegrand, Function.comp_def, Homeomorph.symm_apply_apply,
        angularMeasure, finrank_euclideanSpace_fin] using h
    _ = _ := by
      simpa only [potSlice,polarIntegrand_apply,f] using integral_prod_symm (polarIntegrand N f) hprod

lemma potSlice_eq (N : ℕ) (α R : ℝ) (x : Space N) (w : ℝ) (r : Ioi (0:ℝ)) :
    potSlice N α R x w r = if r.1 < R then shellAt N α x r.1 w else 0 := by
  by_cases hr : r.1 < R
  · simp only [potSlice,potTerm,ballIndicator,Metric.mem_ball,dist_zero_right,
      norm_positive_smul_sphere _ r.2.out,hr,indicator_of_mem,mul_one,ite_true,shellAt]
  · have hm (θ : UnitSphere N) : r.1 • θ.1 ∉ Metric.ball (0:Space N) R := by
      simp only [Metric.mem_ball,dist_zero_right,norm_positive_smul_sphere θ r.2.out,hr,not_false_eq_true]
    simp only [potSlice,potTerm,ballIndicator,indicator_of_notMem (hm _),mul_zero,integral_zero,
      ite_eq_right hr]

end Height035
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
open Height036
namespace Height035
variable {N : ℕ} {α a b c d : ℝ}

lemma ray_bound {a b R m : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    (hm : 0 ≤ m) (hprod : a*b = R^2 - m) (hsum : (a^2+b^2)/2 ≤ R^2 + m)
    (hα : 0 < α) (hα' : α < 2) :
    R^α - m * R^(α-2) ≤ (a^α+b^α)/2 ∧ (a^α+b^α)/2 ≤ R^α + m * R^(α-2) := by
  have hpos : 0 < R^2 - m := hprod ▸ mul_pos ha hb
  have h₀ : 0 ≤ α/2 := by linarith
  have h₁ : α/2 ≤ 1 := by linarith
  have hs (x : ℝ) (hx : 0 ≤ x) : (x^2)^(α/2) = x^α := by
    rw [← Real.rpow_two,← Real.rpow_mul hx,show (2:ℝ)*(α/2)=α by ring]
  have ht (x : ℝ) (hx : 0 ≤ x) : (x^(α/2))^2 = x^α := by
    rw [← Real.rpow_two,← Real.rpow_mul hx,show α/2*2=α by ring]
  have hRp := Real.rpow_pos_of_pos hR α
  rw [Real.rpow_sub hR,Real.rpow_two]
  constructor
  · have hn : 0 ≤ 1-m/R^2 := by
      rw [sub_nonneg,div_le_one (sq_pos_of_pos hR)]
      linarith
    calc
      _ = R^α * (1-m/R^2) := by ring
      _ ≤ R^α * (1-m/R^2)^(α/2) := mul_le_mul_of_nonneg_left
          (Real.self_le_rpow_of_le_one hn (sub_le_self _ (by positivity)) h₁) hRp.le
      _ = a^(α/2) * b^(α/2) := by
        rw [← hs R hR.le,← Real.mul_rpow (sq_nonneg _) hn,
          ← Real.mul_rpow ha.le hb.le,hprod,show R^2*(1-m/R^2)=R^2-m by field_simp]
      _ ≤ _ := by
        rw [← ht a ha.le,← ht b hb.le]
        nlinarith [sq_nonneg (a^(α/2)-b^(α/2))]
  · have hj := (Real.concaveOn_rpow h₀ h₁).2
      (mem_Ici.mpr (sq_nonneg a)) (mem_Ici.mpr (sq_nonneg b))
      (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
    simp only [smul_eq_mul,hs a ha.le,hs b hb.le] at hj
    calc
      _ ≤ (1/2*a^2+1/2*b^2)^(α/2) := by linarith
      _ ≤ (R^2+m)^(α/2) := Real.rpow_le_rpow (by positivity) (by linarith) h₀
      _ = R^α * (1+m/R^2)^(α/2) := by
        rw [← hs R hR.le,← Real.mul_rpow (sq_nonneg _) (by positivity),
          show R^2*(1+m/R^2)=R^2+m by field_simp]
      _ ≤ R^α * (1+m/R^2) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_self_of_one_le (le_add_of_nonneg_right (by positivity)) h₁) hRp.le
      _ = _ := by ring

lemma pair_bound {x : Space N} {R : ℝ} (hx : ‖x‖ < R)
    (hα : 0 < α) (hα' : α < 2) (θ : UnitSphere N) :
    let a := backwardRayDistance R x θ
    let b := backwardRayDistance R x (antipodalSphere N θ)
    R^α - ‖x‖^2 * R^(α-2) ≤ (a^α+b^α)/2 ∧
      (a^α+b^α)/2 ≤ R^α + ‖x‖^2 * R^(α-2) := by
  have hR := (norm_nonneg x).trans_lt hx
  apply ray_bound (backwardRayDistance_pos hR hx θ) (backwardRayDistance_pos hR hx _)
    hR (sq_nonneg _) (backwardRayDistance_product hR hx θ) _ hα hα'
  rw [backwardRayDistance,backwardRayDistance,antipodalSphere_coe,inner_neg_right,neg_sq]
  have hb := abs_real_inner_le_norm x θ.1
  rw [unitSphere_norm,mul_one] at hb
  have hc : ⟪x,θ.1⟫^2 ≤ ‖x‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hd : 0 ≤ ⟪x,θ.1⟫^2+R^2-‖x‖^2 := by nlinarith [norm_nonneg x,sq_nonneg ⟪x,θ.1⟫]
  nlinarith only [hc,Real.sq_sqrt hd]

end Height035
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
open Height036
namespace Height035
variable {N : ℕ} {α a b c d : ℝ}

lemma pot_ray (hN : 1 ≤ N) (hα : 0 < α) {R : ℝ} (hR : 0 < R)
    {y : Space N} (hy : ‖y‖ < R) (θ : UnitSphere N) :
    (∫ r in Ioi (0 : ℝ), r^(N-1)*potTerm N α R y (y-r • θ.1)) =
      (rieszConstant N α/α) * (backwardRayDistance R y θ)^α := by
  let d := backwardRayDistance R y θ
  have hd : 0 < d := backwardRayDistance_pos hR hy θ
  calc
    _ = ∫ r in Ioi (0:ℝ), (Ioo 0 d).indicator
        (fun r : ℝ => (rieszConstant N α) * r^(α-1)) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hp : 0 < r := hr
      have hn := norm_positive_smul_sphere θ hp
      have hb := norm_sub_smul_lt_radius_iff hR hy θ hp.le
      have hm : y-r • θ.1 ∈ Metric.ball (0:Space N) R ↔ r ∈ Ioo 0 d := by
        simp only [Metric.mem_ball,dist_zero_right,hb,mem_Ioo,hp,true_and,d]
      change r^(N-1)*potTerm N α R y (y-r • θ.1) = _
      rw [potTerm, sub_sub_cancel]
      change r^(N-1) * (rieszKernel N α (r • θ.1) *
        (Metric.ball (0:Space N) R).indicator (fun _ => 1) (y-r • θ.1)) = _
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
    _ = (rieszConstant N α) * ∫ r in Ioo 0 d, r^(α-1) := by
      rw [setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr
        (show Ioo 0 d ⊆ Ioi (0:ℝ) from fun _ h => h.1),integral_const_mul]
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hd.le,
        integral_rpow (Or.inl (by linarith : -1 < α-1)),sub_add_cancel,
        Real.zero_rpow hα.ne',sub_zero]
      dsimp only [d]
      ring


def potDist (N : ℕ) (α R : ℝ) (x : Space N) (θ : UnitSphere N) :=
  backwardRayDistance R x θ ^ α

def potChord (N : ℕ) (α R : ℝ) (x : Space N) (θ : UnitSphere N) :=
  (potDist N α R x θ + potDist N α R x (antipodalSphere N θ))/2

lemma chord_spec (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N)
    {R : ℝ} {x : Space N} (hx : ‖x‖ < R) :
    Integrable (potChord N α R x) (angularMeasure N) ∧
    pot N α R x = (rieszConstant N α/α) * ∫ θ, potChord N α R x θ ∂angularMeasure N := by
  let : IsFiniteMeasure (angularMeasure N) := by unfold angularMeasure lebesgue; infer_instance
  have hR := (norm_nonneg x).trans_lt hx
  have h : Continuous (potDist N α R x) :=
    (Real.continuous_rpow_const hα.le).comp (backwardRayDistance_continuous _ _)
  have hi := h.integrable_of_hasCompactSupport (μ:=angularMeasure N) (HasCompactSupport.of_compactSpace _)
  have hj := (h.comp (antipodalSphere N).continuous).integrable_of_hasCompactSupport
    (μ:=angularMeasure N) (HasCompactSupport.of_compactSpace _)
  have hinv : (∫ θ, potDist N α R x (antipodalSphere N θ) ∂angularMeasure N) =
      ∫ θ, potDist N α R x θ ∂angularMeasure N :=
    NewtonAngular.angular_integral_comp
      (LinearIsometryEquiv.neg ℝ : Space N ≃ₗᵢ[ℝ] Space N) (potDist N α R x)
  have hint : Integrable (potTerm N α R x) volume := potTerm_int hN hα hαN R x
  refine ⟨(hi.add hj).div_const _,?_⟩
  have hi' : Integrable (fun z => potTerm N α R x (x-z)) (lebesgue N) := hint.comp_sub_left x
  have he : pot N α R x = (rieszConstant N α/α) * ∫ θ, potDist N α R x θ ∂angularMeasure N := by
    rw [pot,← integral_sub_left_eq_self _ volume x,← integral_const_mul]
    refine (integral_eq_angular_polar hN hi').trans ?_
    exact integral_congr_ae (Eventually.of_forall (pot_ray hN hα hR hx))
  change Integrable (fun θ => potDist N α R x (antipodalSphere N θ)) (angularMeasure N) at hj
  unfold potChord
  rw [he,integral_div,integral_add hi hj,hinv]
  ring

end Height035
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
open Height036
namespace Height035
variable {N : ℕ} {α a b c d : ℝ}

lemma ext_shape (hN : 1 ≤ N) (hα : 0 < α) (hα' : α < 2) (hαN : α < N)
    {x : Space N} {R T : ℝ} (hx : ‖x‖ < R) (hT : R ≤ T) :
    let D := fun w : ℝ => pot N α T (√w • x) - pot N α R (√w • x)
    MonotoneOn D (Ioc 0 1) ∧ ConvexOn ℝ (Ioc 0 1) D := by
  let D := fun w : ℝ => pot N α T (√w • x) - pot N α R (√w • x)
  let P := fun (r : Ioi (0:ℝ)) (w : ℝ) => potSlice N α T x w r - potSlice N α R x w r
  let m := Measure.volumeIoiPow (N-1)
  have hi (w : ℝ) : Integrable (fun r => P r w) m :=
    (pot_spec hN hα hαN T x w).1.sub (pot_spec hN hα hαN R x w).1
  have he (w : ℝ) : D w = ∫ r, P r w ∂m := by
    obtain ⟨ht,ht'⟩ := pot_spec hN hα hαN T x w
    obtain ⟨hr,hr'⟩ := pot_spec hN hα hαN R x w
    unfold D P m
    rw [integral_sub ht hr,ht',hr']
  have hp (r : Ioi (0:ℝ)) :
      MonotoneOn (P r) (Ioc 0 1) ∧ ConvexOn ℝ (Ioc 0 1) (P r) := by
    by_cases h : R ≤ r.1 ∧ r.1 < T
    · rw [show P r = shellAt N α x r.1 by
        funext w; simp only [P,potSlice_eq,ite_eq_left h.2,ite_eq_right (not_lt.mpr h.1),sub_zero]]
      exact shell_shape hN hα hα' hαN (hx.trans_le h.1)
    rw [show P r = fun _ => 0 by
      funext w
      by_cases h' : r.1 < R
      · simp only [P,potSlice_eq,ite_eq_left h',ite_eq_left (h'.trans_le hT),sub_self]
      · have h'' := fun hr => h ⟨le_of_not_gt h',hr⟩
        simp only [P,potSlice_eq,ite_eq_right h',ite_eq_right h'',sub_self]]
    exact ⟨fun _ _ _ _ _ => le_rfl,convexOn_const _ (convex_Ioc _ _)⟩
  change MonotoneOn D _ ∧ ConvexOn ℝ _ D
  constructor
  · intro u hu v hv huv
    rw [he,he]
    exact integral_mono (hi u) (hi v) (fun r => (hp r).1 hu hv huv)
  · refine ⟨convex_Ioc _ _,?_⟩
    intro u hu v hv p t hp' ht hpt
    simp only [smul_eq_mul]
    rw [he,he,he,← integral_const_mul,← integral_const_mul,
      ← integral_add ((hi u).const_mul p) ((hi v).const_mul t)]
    refine integral_mono (hi _) (((hi u).const_mul p).add ((hi v).const_mul t)) ?_
    intro r
    exact (hp r).2.2 hu hv hp' ht hpt

end Height035
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair
open scoped ENNReal RealInnerProductSpace
open Height036
namespace Height035
variable {N : ℕ} {α a b c d : ℝ}

def potMass (N : ℕ) (α : ℝ) := rieszConstant N α/α * sphereCoefficient N

lemma pot_bounds (hN : 1 ≤ N) (hα : 0 < α) (hα' : α < 2) (hαN : α < N)
    {R : ℝ} {x : Space N} (hx : ‖x‖ < R) :
    potMass N α * (R^α - ‖x‖^2 * R^(α-2)) ≤ pot N α R x ∧
    pot N α R x ≤ potMass N α * (R^α + ‖x‖^2 * R^(α-2)) := by
  let : IsFiniteMeasure (angularMeasure N) := by unfold angularMeasure lebesgue; infer_instance
  obtain ⟨hi,he⟩ := chord_spec hN hα hαN hx
  have hc := div_pos (rieszConstant_pos hα hαN) hα
  have heq (k : ℝ) : potMass N α * k = rieszConstant N α/α *
      ∫ _θ : UnitSphere N, k ∂angularMeasure N := by
    rw [integral_const,smul_eq_mul,angularMeasure_mass_allN hN,potMass,mul_assoc]
  rw [he,heq,heq]
  exact ⟨mul_le_mul_of_nonneg_left (integral_mono (integrable_const _) hi
      (fun θ => (pair_bound hx hα hα' θ).1)) hc.le,
    mul_le_mul_of_nonneg_left (integral_mono hi (integrable_const _)
      (fun θ => (pair_bound hx hα hα' θ).2)) hc.le⟩

lemma pot_pos (hN : 1 ≤ N) (hα : 0 < α) (hα' : α < 2) (hαN : α < N)
    {R : ℝ} {x : Space N} (hx : ‖x‖ < R) :
    0 < pot N α R x := by
  have hR := (norm_nonneg x).trans_lt hx
  have hm : 0 < potMass N α :=
    mul_pos (div_pos (rieszConstant_pos hα hαN) hα) (sphereCoefficient_pos hN)
  refine lt_of_lt_of_le (mul_pos hm ?_) (pot_bounds hN hα hα' hαN hx).1
  rw [Real.rpow_sub hR,Real.rpow_two,
    show R^α - ‖x‖^2*(R^α/R^2) = R^α*(1-‖x‖^2/R^2) by ring]
  apply mul_pos (Real.rpow_pos_of_pos hR _)
  rw [sub_pos,div_lt_one (sq_pos_of_pos hR)]
  nlinarith [norm_nonneg x]

lemma pot_centered (hN : 1 ≤ N) (hα : 0 < α) (hα' : α < 2) (hαN : α < N)
    (x : Space N) :
    Tendsto (fun T : ℝ => pot N α T x - potMass N α*T^α) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ => T^(α-2)) atTop (𝓝 0) := by
    rw [show α-2 = -(2-α) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hα')
  have ht := hlim.const_mul (potMass N α * ‖x‖^2)
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop ‖x‖] with T hT
  obtain ⟨ha,hb⟩ := pot_bounds hN hα hα' hαN hT
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith

lemma pot_shape (hN : 1 ≤ N) (hα : 0 < α) (hα' : α < 2) (hαN : α < N)
    {x : Space N} {R : ℝ} (hx : ‖x‖ < R) :
    let G := fun w : ℝ => pot N α R (√w • x)
    AntitoneOn G (Ioc 0 1) ∧ ConcaveOn ℝ (Ioc 0 1) G := by
  let G := fun w : ℝ => pot N α R (√w • x)
  let D := fun (T w : ℝ) => pot N α T (√w • x) - G w
  let H := fun (T w : ℝ) => potMass N α*T^α - D T w
  have hlim (w : ℝ) : Tendsto (fun T => H T w) atTop (𝓝 (G w)) := by
    have h := (pot_centered hN hα hα' hαN (√w • x)).const_sub (G w)
    rw [sub_zero] at h
    exact h.congr (fun T => by unfold H D; ring)
  change AntitoneOn G _ ∧ ConcaveOn ℝ _ G
  constructor
  · intro u hu v hv huv
    apply le_of_tendsto_of_tendsto (hlim v) (hlim u)
    filter_upwards [eventually_ge_atTop R] with T hT
    exact sub_le_sub_left ((ext_shape hN hα hα' hαN hx hT).1 hu hv huv) _
  · refine ⟨convex_Ioc _ _,?_⟩
    intro u hu v hv p t hp ht hpt
    simp only [smul_eq_mul]
    apply le_of_tendsto_of_tendsto (((hlim u).const_mul p).add ((hlim v).const_mul t))
      (hlim (p*u+t*v))
    filter_upwards [eventually_ge_atTop R] with T hT
    have h := (ext_shape hN hα hα' hαN hx hT).2.2 hu hv hp ht hpt
    change D T (p*u+t*v) ≤ p*D T u+t*D T v at h
    change p*H T u+t*H T v ≤ H T (p*u+t*v)
    unfold H
    linear_combination h + potMass N α*T^α*hpt

end Height035
end
end

section
open MeasureTheory Set Filter Function Topology Real
open scoped ENNReal
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair Height035 Height036
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

def cc (N : ℕ) (α : ℝ) := TF035Angular.c (N:ℝ) (((N:ℝ)-α)/2) (sphereCoefficient N)

def powPair (α t x y : ℝ) := min x y ^ t * max x y ^ (α-t)

theorem cc_zero (N : ℕ) (α : ℝ) : cc N α 0 = sphereCoefficient N := rfl

theorem cc_pos (hN : 2 ≤ N) (hα' : α < 2) (j : ℕ) : 0 < cc N α j := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact TF035Angular.c_pos (by linarith) (by linarith) (by linarith)
    (sphereCoefficient_pos (by omega)) j

theorem cc_step (hN : 2 ≤ N) (α : ℝ) (j : ℕ) :
    cc N α (j+1) = cc N α j * ((2*(j:ℝ)+N-α)/(2*(j:ℝ)+N)) *
      ((2*(j:ℝ)+2-α)/(2*(j:ℝ)+2)) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [cc,TF035Angular.c,TF035Angular.ratio]
  field_simp
  ring

theorem cc_anti (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2) (j : ℕ) :
    cc N α (j+1) ≤ cc N α j := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hi : (0:ℝ) < 2*j+N := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hq : 0 < 2*(j:ℝ)+N-α := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have h := cc_pos hN hα' j
  rw [cc_step hN]
  refine (mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).mpr (sub_le_self _ hα.le))).trans ?_
  exact mul_le_of_le_one_right h.le ((div_le_one hi).mpr (sub_le_self _ hα.le))

theorem cc_balance (hN : 2 ≤ N) (hα' : α < 2) (j : ℕ) :
    (cc N α (j+1)/(2*(j:ℝ)+2-α)) * (2*(j:ℝ)+2-α/2) +
    (cc N α j-cc N α (j+1))/2 =
      (cc N α j/(2*(j:ℝ)+N)) * (2*(j:ℝ)+N-α/2) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hi : (0:ℝ) < 2*j+2-α := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have he : cc N α (j+1)/(2*(j:ℝ)+2-α) =
      cc N α j * ((2*(j:ℝ)+N-α)/(2*(j:ℝ)+N))/(2*(j:ℝ)+2) := by
    rw [cc_step hN,div_eq_iff hi.ne']
    ring
  rw [he,cc_step hN]
  field_simp
  ring

end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real
open scoped ENNReal
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair Height035 Height036
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

open TF035Angular in
theorem angular_cc (hN : 2 ≤ N) (_hα : 0 < α) (hα' : α < 2)
    (e : Space N) (he : ‖e‖ = 1) (r : ℝ) (hr : r ∈ Ico (0:ℝ) 1) :
    HasSum (fun j => cc N α j * r^(2*j))
      (∫ θ : UnitSphere N, ‖e-r • (θ:Space N)‖^(α-(N:ℝ)) ∂angularMeasure N) := by
  let b := ((N:ℝ)-α)/2
  let M := (σ N).real univ
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 1 ≤ (N:ℝ) := by linarith
  have hn : 0 < (N:ℝ) := by linarith
  have hb : 0 < b := by unfold b; linarith
  have ha : 0 < b+1-(N:ℝ)/2 := by unfold b; linarith
  have hM : 0 < M := sphere_mass (by omega)
  have hcc : cc N α = TF035Angular.c N b M := by
    have h : M = sphereCoefficient N := angularMeasure_mass_allN (by omega)
    rw [h]
    rfl
  have hr' : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have hx : |r^2| < 1 := by rw [abs_pow]; nlinarith [abs_nonneg r]
  have hactual (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      AngularLaw N b (TF035Angular.F e b) (G e b) t :=
    actual_system he (by rw [abs_of_nonneg ht.1]; exact ht.2) b
  have hmodel (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      AngularLaw N b (model N b M) (companion N b M) t :=
    model_system hn hb ha hM t (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have heq : TF035Angular.F e b r = model N b M r :=
    system_unique h1 hactual hmodel (G_zero e b) (by simp [companion])
      ((F_zero e b).trans (model_zero _ _ M).symm)
      (fun t ht => model_pos hn hb ha hM (by rw [abs_of_nonneg ht.1]; exact ht.2)) hr.1 hr.2
  have hker (θ : UnitSphere N) : ‖e - r • (θ:Space N)‖^(α-(N:ℝ)) =
      den r (cosine e θ)^(-b) := by
    rw [den_norm he,← Real.rpow_two,← Real.rpow_mul (norm_nonneg _)]
    congr 1
    unfold b
    ring
  simp_rw [hker,pow_mul r 2,hcc]
  change HasSum _ (TF035Angular.F e b r)
  rw [heq]
  exact (series_summable (c_good hn hb ha hM) hx).hasSum

end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real
open scoped ENNReal
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair Height035 Height036

noncomputable section
namespace Transfer031

variable {N : ℕ} {α a b : ℝ}

def insideTerm (N : ℕ) (α b : ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  r ^ ((N:ℝ)-1) * (cc N α j * (r/b)^(2*j)) * b^(α-(N:ℝ))

theorem inside_term_nonneg (hN : 2 ≤ N) (hα' : α < 2)
    (hb : 0 < b) (j : ℕ) {r : ℝ} (hr : 0 < r) :
    0 ≤ insideTerm N α b j r := by
  unfold insideTerm
  have h := cc_pos hN hα' j
  positivity

theorem inside_term (hN : 2 ≤ N) (ha : 0 < a) (hab : a ≤ b) (j : ℕ) :
    IntegrableOn (insideTerm N α b j) (Ioo 0 a) ∧
    (∫ r in Ioo 0 a, insideTerm N α b j r) =
      cc N α j / (2*(j:ℝ)+N) * powPair α (2*(j:ℝ)+N) a b := by
  have hb := ha.trans_le hab
  let k : ℝ := 2*(j:ℝ)+N
  let C : ℝ := cc N α j * b^(α-(N:ℝ)) / b^(2*(j:ℝ))
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hk : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hEq : EqOn (insideTerm N α b j) (fun r : ℝ => C * r^(k-1)) (Ioo 0 a) := by
    intro r hr
    have hp : (r/b)^(2*j) = r^(2*(j:ℝ)) / b^(2*(j:ℝ)) := by
      rw [← Real.rpow_natCast]
      push_cast
      exact Real.div_rpow hr.1.le hb.le _
    have hcore : r^((N:ℝ)-1) * r^(2*(j:ℝ)) = r^(k-1) := by
      rw [← Real.rpow_add hr.1]
      congr 1
      dsimp [k]
      ring
    unfold insideTerm C
    dsimp only
    rw [hp, ← hcore]
    ring
  have hcont : Continuous (fun r : ℝ => C * r^(k-1)) :=
    continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr hk))
  have hi : IntegrableOn (fun r : ℝ => C * r^(k-1)) (Ioo 0 a) :=
    (hcont.intervalIntegrable 0 a).1.mono_set Ioo_subset_Ioc_self
  refine ⟨hi.congr_fun hEq.symm measurableSet_Ioo,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hEq, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl (show -1 < k-1 by linarith)),sub_add_cancel,
    Real.zero_rpow (show k ≠ 0 by linarith),sub_zero]
  have hden : b^(α-k) = b^(α-(N:ℝ)) / b^(2*(j:ℝ)) := by
    rw [← Real.rpow_sub hb]
    congr 1
    dsimp [k]
    ring
  change C * (a ^ k / k) = cc N α j / k * powPair α k a b
  rw [powPair, min_eq_left hab, max_eq_right hab,hden]
  unfold C k
  ring

end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real
open scoped ENNReal
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair Height035 Height036
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

def radial (N : ℕ) (α : ℝ) (x : Space N) (r : ℝ) :=
  r^((N:ℝ)-1) * shellAt N α x r 1 / rieszConstant N α

theorem radial_ball (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2) (a : ℝ) (x : Space N) :
    IntegrableOn (radial N α x) (Ioo 0 a) ∧
      (∫ r in Ioo 0 a, radial N α x r) = pot N α a x / rieszConstant N α := by
  have hn : 1 ≤ N := by omega
  have hαN : α < N := hα'.trans_le (by exact_mod_cast hN)
  have hp := potTerm_int hn hα hαN a x
  let g := fun r : ℝ => r^(N-1) *
    (∫ θ : UnitSphere N, potTerm N α a x (r • θ.1) ∂angularMeasure N) / rieszConstant N α
  have hgi : IntegrableOn g (Ioi 0) := (polar_average_integrable hn hp).div_const _
  have hge : (∫ r in Ioi 0, g r) = pot N α a x / rieszConstant N α := by
    unfold g
    rw [integral_div,← integral_eq_polar hn hp]
    rfl
  have hsub : Ioo 0 a ⊆ Ioi 0 := fun _ h => h.1
  have he (r : ℝ) (hr : 0 < r) : g r = (Ioo 0 a).indicator (radial N α x) r := by
    have h := potSlice_eq N α a x 1 ⟨r,hr⟩
    simp only [potSlice,Real.sqrt_one,one_smul] at h
    unfold g
    rw [h]
    by_cases ha : r < a
    · rw [ite_eq_left ha,indicator_of_mem (show r ∈ Ioo 0 a from ⟨hr,ha⟩),radial,
        ← Real.rpow_natCast,Nat.cast_sub hn,Nat.cast_one]
    · rw [ite_eq_right ha,indicator_of_notMem (show r ∉ Ioo 0 a from fun h => ha h.2),
        mul_zero,zero_div]
  constructor
  · apply (hgi.mono_set hsub).congr_fun _ measurableSet_Ioo
    intro r hr
    rw [he r hr.1,indicator_of_mem hr]
  · rw [← hge]
    have he' : (∫ r in Ioi (0:ℝ), g r) =
        ∫ r in Ioi (0:ℝ), (Ioo 0 a).indicator (radial N α x) r :=
      setIntegral_congr_fun measurableSet_Ioi (fun r hr => he r hr)
    rw [he',setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr hsub]

theorem series_integral {S : Set ℝ} (hS : MeasurableSet S)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {v : ℕ → ℝ} (hg : IntegrableOn g S)
    (hf : ∀ j, IntegrableOn (f j) S) (hi : ∀ j, (∫ r in S, f j r) = v j)
    (hn : ∀ j r, r ∈ S → 0 ≤ f j r) (hs : ∀ r ∈ S, HasSum (fun j => f j r) (g r)) :
    HasSum v (∫ r in S, g r) := by
  have he : ∀ᵐ r ∂volume.restrict S, HasSum (fun j => f j r) (g r) :=
    (ae_restrict_mem hS).mono hs
  have hl := hasSum_integral_of_dominated_convergence f
    (fun j => (hf j).aestronglyMeasurable)
    (fun j => (ae_restrict_mem hS).mono fun r hr => (Real.norm_of_nonneg (hn j r hr)).le)
    (he.mono fun _ h => h.summable)
    (hg.integrable.congr (he.mono fun _ h => h.tsum_eq.symm)) he
  exact (funext hi) ▸ hl

end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real
open scoped ENNReal
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair Height035 Height036

noncomputable section
namespace Transfer031

variable {N : ℕ} {α a b : ℝ}

theorem inside_radial_series (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2)
    {e : Space N} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) (hrb : r < b) :
    HasSum (fun j => insideTerm N α b j r) (radial N α (b • e) r) := by
  have hb := hr.trans hrb
  have hαN : α < N := hα'.trans_le (by exact_mod_cast hN)
  have hrc := rieszConstant_pos hα hαN
  have hratio : r/b ∈ Ico (0:ℝ) 1 :=
    ⟨(div_pos hr hb).le,(div_lt_one hb).mpr hrb⟩
  have hker (θ : UnitSphere N) :
      rieszKernel N α (b • e-r • θ.1) =
        (rieszConstant N α * b^(α-(N:ℝ))) * ‖e-(r/b) • θ.1‖^(α-(N:ℝ)) := by
    have hne : b • e-r • θ.1 ≠ 0 := by
      intro h
      have hnorm := congrArg norm (sub_eq_zero.mp h)
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hb,
        abs_of_pos hr,he,unitSphere_norm,mul_one,mul_one] at hnorm
      exact hrb.ne hnorm.symm
    have hfac : b • e-r • θ.1 = b • (e-(r/b) • θ.1) := by
      rw [smul_sub,smul_smul,show b*(r/b)=r by field_simp]
    rw [rieszKernel,rieszKernelWithOrigin,ite_eq_right hne,hfac,norm_smul,
      Real.norm_eq_abs,abs_of_pos hb,Real.mul_rpow hb.le (norm_nonneg _),mul_assoc]
  have hrad :
      radial N α (b • e) r =
        (r^((N:ℝ)-1)*b^(α-(N:ℝ))) *
        (∫ θ : UnitSphere N, ‖e-(r/b) • (θ:Space N)‖^(α-(N:ℝ)) ∂angularMeasure N) := by
    unfold radial shellAt
    simp_rw [Real.sqrt_one,one_smul,hker]
    rw [integral_const_mul]
    field_simp [hrc.ne']
  rw [hrad]
  convert (angular_cc hN hα hα' e he (r/b) hratio).mul_left
    (r^((N:ℝ)-1)*b^(α-(N:ℝ))) using 1
  funext j
  unfold insideTerm
  ring

theorem inside_ball_series (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2)
    {e : Space N} (he : ‖e‖ = 1) (ha : 0 < a) (hab : a ≤ b) :
    HasSum (fun j => cc N α j / (2*(j:ℝ)+N) *
      powPair α (2*(j:ℝ)+N) a b) (pot N α a (b • e)/rieszConstant N α) := by
  obtain ⟨hg,heq⟩ := radial_ball hN hα hα' a (b • e)
  rw [← heq]
  exact series_integral measurableSet_Ioo hg
    (fun j => (inside_term hN ha hab j).1)
    (fun j => (inside_term hN ha hab j).2)
    (fun j _ hr => inside_term_nonneg hN hα' (ha.trans_le hab) j hr.1)
    (fun _ hr => inside_radial_series hN hα hα' he hr.1 (hr.2.trans_le hab))


end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real
open scoped ENNReal RealInnerProductSpace
open TfcTf000

noncomputable section
namespace Transfer031

def axis : Segment := ⟨0,le_rfl,zero_le_one⟩

def clamp (r : ℝ) : Segment :=
  ⟨min (max r 0) 1,le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem clamp_cont : Continuous clamp :=
  ((continuous_id.max continuous_const).min continuous_const).subtype_mk _

theorem clamp_pos {r : ℝ} (hr : 0 ≤ r) : (clamp r : ℝ) = min r 1 := by
  simp [clamp, max_eq_left hr]

theorem clamp_anti_comp {f : E} (hf : Antitone f) {s : ℝ} (hs : 0 ≤ s) :
    Antitone (fun r : Segment => f (clamp (s*(r:ℝ)))) := by
  intro r r' h
  apply hf
  change (clamp (s*(r:ℝ)) : ℝ) ≤ (clamp (s*(r':ℝ)) : ℝ)
  exact min_le_min (max_le_max (mul_le_mul_of_nonneg_left h hs) le_rfl) le_rfl

def compProfile (f : E) (s C : ℝ) : E where
  toFun := fun r => C*f (clamp (s*(r:ℝ)))
  continuous_toFun := continuous_const.mul (f.continuous.comp
    (clamp_cont.comp (continuous_const.mul continuous_subtype_val)))

def ballPotential (N : ℕ) (α : ℝ) (e : Space N) (f : E) (r : ℝ) : ℝ :=
  ∫ y in Metric.ball (0 : Space N) 1, rieszKernel N α (r • e-y) * f (coord y)

theorem scale_convolution {N : ℕ} (α : ℝ) {R : ℝ} (hR : 0 < R)
    (F : Space N → ℝ) (x : Space N) :
    (∫ y : Space N, rieszKernel N α (x-y)*F (R⁻¹ • y)) =
      R^α * ∫ y : Space N, rieszKernel N α (R⁻¹ • x-y)*F y := by
  let K := rieszKernel N α
  let G := fun y : Space N => K (R⁻¹ • x-y)*F y
  have he (y : Space N) : K (x-y)*F (R⁻¹ • y) = R^(α-(N:ℝ))*G (R⁻¹ • y) := by
    rw [show x-y = R • (R⁻¹ • x-R⁻¹ • y) by
      rw [smul_sub,smul_inv_smul₀ hR.ne',smul_inv_smul₀ hR.ne']]
    rw [show K (R • (R⁻¹ • x - R⁻¹ • y)) =
      R^(α-(N:ℝ))*K (R⁻¹ • x - R⁻¹ • y) from rieszKernel_smul α hR _]
    simp [G,mul_assoc]
  change (∫ y : Space N, K (x-y)*F (R⁻¹ • y)) = R^α * ∫ y, G y
  simp_rw [he]
  rw [integral_const_mul]
  have hscale : (∫ y : Space N, G (R⁻¹ • y)) = R^N * ∫ y, G y := by
    simpa [smul_eq_mul] using
      (Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space N)) G hR.le)
  rw [hscale, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hR, sub_add_cancel]

theorem norm_ray_diff {N : ℕ} {e y : Space N} (he : ‖e‖ = 1)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖t • e-y‖^2 - ‖s • e-y‖^2 =
      (t-s)*(t+s-2*inner ℝ e y) := by
  rw [norm_sub_sq_real,norm_sub_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,abs_of_nonneg ht,he,
    mul_one,real_inner_smul_left]
  ring

end Transfer031
end
end

end Tf031Proof
