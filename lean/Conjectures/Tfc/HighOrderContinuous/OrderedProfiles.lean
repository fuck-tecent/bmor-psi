import Mathlib
import Conjectures.Tfc.Tf001
import Conjectures.Tfc.Tf004.OriginalInverse
import Conjectures.Tfc.Tf039.P2MassPotentialOrder

/- Follows the verified high-order sliding argument from Conjectures.Tfc.Tf016
   (Goldbach Proofs, Apache-2.0, commit 70b2cdab1), packaged for HighOrderContinuous. -/

section
open MeasureTheory Filter Set Topology TfcTf000
open scoped ENNReal NNReal
noncomputable section
namespace HOContSlide

def floorU (p q : ℝ) : ℝ :=
  if p = 2 then 0 else BoundaryScalar.jumpValue p q

def cutoff (p q : ℝ) : ℝ :=
  if p = 2 then 1 else
    (BoundaryScalar.jumpValue p q) ^ (2-p) + (BoundaryScalar.jumpValue p q) ^ (q-p)

structure Occupied (a : Parameters) (R : ℝ) (U V : ℝ → ℝ) : Prop where
  rad : 0 < R
  pos : ∀ r ∈ Ico 0 R, 0 < U r
  zero : ∀ r, R ≤ r → U r = 0
  anti : StrictAntiOn U (Ico 0 R)
  bounded : Measurable U
  cts : ContinuousOn V (Ici 0)
  vpos : ∀ r ∈ Ici 0, 0 < V r
  vanti : StrictAntiOn V (Ici 0)
  law : ∀ r ∈ Ico 0 R, V r = (U r)^(2-a.p)+(U r)^(a.q-a.p)
  floor : ∀ r ∈ Ico 0 R, floorU a.p a.q ≤ U r
  potential : ∀ x : Space a.N,
    V ‖x‖ = ∫ y : Space a.N, rieszKernel a.N a.alpha (x-y) * (U ‖y‖)^a.p
  edge : V R = cutoff a.p a.q

end HOContSlide
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
noncomputable section
namespace HOContSlide
theorem law_mono {p q t u : ℝ} (hp : 2 ≤ p) (hq : p < q) (ht : 0 < t)
    (hfloor : floorU p q ≤ t) (htu : t < u) :
    t^(2-p)+t^(q-p) < u^(2-p)+u^(q-p) := by
  rcases hp.eq_or_lt with h|h
  · exact OriginalPositiveInverse.boundary_strictMonoOn_le_two (le_of_eq h.symm) hq
      ht.le (ht.trans htu).le htu
  · rw [floorU,ite_eq_right h.ne'] at hfloor
    exact Endpoint.boundary_strictMonoOn_jump_branch h hq hfloor (hfloor.trans htu.le) htu

end HOContSlide
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace HOContSlide
variable {a : Parameters} {u : Profile a.N} {e : Space a.N}
open scoped RealInnerProductSpace
theorem potential_round (ha : a.IsAdmissible) (w : WeakRadialWitness u)
    {x z : Space a.N} (hxz : ‖x‖ = ‖z‖) : potential a u x = potential a u z := by
  let e : Space a.N ≃ₗᵢ[ℝ] Space a.N := (ℝ ∙ (x-z))ᗮ.reflection
  have he : e x = z := Submodule.reflection_sub hxz
  have hw : ∀ᵐ y ∂volume, u y = w.radial ‖y‖ := w.ae_eq
  change (∫ y, rieszKernel a.N a.alpha (x-y) * |u y|^a.p) =
    (∫ y, rieszKernel a.N a.alpha (z-y) * |u y|^a.p)
  rw [← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (fun y => rieszKernel a.N a.alpha (z-y) * |u y|^a.p)]
  apply integral_congr_ae
  filter_upwards [hw,e.measurePreserving.quasiMeasurePreserving.ae hw] with y hy hey
  rw [hey,e.norm_map,hy,← he,← map_sub,rieszKernel_eq_norm_rpow ha.alpha_lt_N]
  simp only [e.norm_map]


structure Canonical (a : Parameters) (u : Profile a.N) (R : ℝ) (F : ℝ → ℝ) : Prop where
  radius : 0 < R
  rep : ∀ᵐ x ∂volume, u x = if ‖x‖ < R then F (potential a u x) else 0
  law : ∀ x, ‖x‖ < R → 0 < F (potential a u x) ∧
    floorU a.p a.q ≤ F (potential a u x) ∧
    boundaryNonlinearity a.p a.q (F (potential a u x)) = potential a u x
  edge : ∀ x, ‖x‖ = R → potential a u x = cutoff a.p a.q

theorem canonical_exists (hu : IsGroundState a u) (hp : 2 ≤ a.p)
    (w : WeakRadialWitness u) :
    ∃ F : ℝ → ℝ, Canonical a u w.supportRadius F := by
  have ha := hu.isAdmissible
  rcases hp.eq_or_lt with he|he
  · have he' := he.symm
    obtain ⟨hr,_,_,_,_,heq⟩ := ground_support_p_eq_two w hu he'
    obtain ⟨hre,_,hpos,hlaw⟩ := ground_canonical_p_eq_two w hu he'
    refine ⟨quadraticInverse a.q,hr,?_,?_,?_⟩
    · filter_upwards [hre] with x hx
      simpa only [quadraticGroundRepresentative,indicator,Metric.mem_ball,dist_zero_right] using hx
    · intro x hx
      have h1 := (hpos x).mpr hx
      have h2 := hlaw x hx
      simp only [quadraticGroundRepresentative,indicator_of_mem (mem_ball_zero_iff.mpr hx)] at h1 h2
      exact ⟨h1,by rw [floorU,ite_eq_left he']; exact h1.le,h2⟩
    · intro x hx
      rw [heq x hx,cutoff,ite_eq_left he']
  · obtain ⟨hre,_,hfloor,hlaw⟩ := ground_canonical_p_gt_two w hu he
    refine ⟨branchInverse a.p a.q (jumpValue a.p a.q),
      w.supportRadius_pos ha hu.isSolution he,?_,?_,?_⟩
    · filter_upwards [hre] with x hx
      simpa only [jumpGroundRepresentative,indicator,Metric.mem_ball,dist_zero_right] using hx
    · intro x hx
      have h1 := hfloor x hx
      have h2 := hlaw x hx
      simp only [jumpGroundRepresentative,indicator_of_mem (mem_ball_zero_iff.mpr hx)] at h1 h2
      exact ⟨(Endpoint.jumpValue_pos he ha.q_gt_p).trans_le h1,
        by rw [floorU,ite_eq_right he.ne']; exact h1,h2⟩
    · intro x hx
      rw [w.potential_eq_on_support_sphere ha hu.isSolution he x hx,
        (w.jump_law_of_groundState hu he).2.1,cutoff,ite_eq_right he.ne']
      rfl

def occupiedU (a : Parameters) (u : Profile a.N) (R : ℝ) (F : ℝ → ℝ) (e : Space a.N)
    (r : ℝ) : ℝ :=
  if max r 0 < R then F (potential a u ((max r 0) • e)) else 0

theorem ray_norm (he : ‖e‖ = 1) {r : ℝ} (hr : 0 ≤ r) : ‖r • e‖ = r := by
  rw [norm_smul,he,mul_one,Real.norm_of_nonneg hr]

variable {R : ℝ} {F : ℝ → ℝ}

theorem Canonical.values (h : Canonical a u R F) (he : ‖e‖ = 1)
    {r : ℝ} (hr : r ∈ Ico 0 R) :
    0 < occupiedU a u R F e r ∧ floorU a.p a.q ≤ occupiedU a u R F e r ∧
      boundaryNonlinearity a.p a.q (occupiedU a u R F e r) = potential a u (r • e) := by
  rw [occupiedU,max_eq_left hr.1,ite_eq_left hr.2]
  exact h.law _ (by rw [ray_norm he hr.1]; exact hr.2)

theorem Canonical.zero (h : Canonical a u R F) (e : Space a.N) {r : ℝ} (hr : R ≤ r) :
    occupiedU a u R F e r = 0 := by
  rw [occupiedU,max_eq_left (h.radius.le.trans hr),ite_eq_right (not_lt.mpr hr)]

theorem Canonical.radial (h : Canonical a u R F) (ha : a.IsAdmissible)
    (w : WeakRadialWitness u) (he : ‖e‖ = 1) :
    ∀ᵐ x ∂volume, u x = occupiedU a u R F e ‖x‖ := by
  filter_upwards [h.rep] with x hx
  rw [hx,occupiedU,max_eq_left (norm_nonneg x),potential_round ha w (ray_norm he (norm_nonneg x))]

theorem Canonical.strict (h : Canonical a u R F) (hu : IsGroundState a u) (hp : 2 ≤ a.p)
    (w : WeakRadialWitness u) (he : ‖e‖ = 1) :
    StrictAntiOn (occupiedU a u R F e) (Ico 0 R) := by
  intro r hr s hs hrs
  obtain ⟨h1,h2,h3⟩ := h.values he hr
  obtain ⟨_,_,h4⟩ := h.values he hs
  have hv := P2Mass.ground_potential_strictAntiOn_general hu w he
    (show r ∈ Ici 0 from hr.1) (show s ∈ Ici 0 from hs.1) hrs
  change potential a u (s • e) < potential a u (r • e) at hv
  rw [← h3,← h4] at hv
  by_contra! hle
  rcases hle.eq_or_lt with heq|hlt
  · rw [heq] at hv
    exact lt_irrefl _ hv
  · exact (law_mono hp hu.isAdmissible.q_gt_p h1 h2 hlt).not_ge hv.le
theorem Canonical.anti (h : Canonical a u R F) (hu : IsGroundState a u) (hp : 2 ≤ a.p)
    (w : WeakRadialWitness u) (he : ‖e‖ = 1) :
    Antitone (occupiedU a u R F e) := by
  have hanti : AntitoneOn (occupiedU a u R F e) (Ici 0) := by
    intro r hr s hs hrs
    by_cases hr' : r < R
    · by_cases hs' : s < R
      · exact (h.strict hu hp w he).antitoneOn ⟨hr,hr'⟩ ⟨hs,hs'⟩ hrs
      · rw [h.zero e (le_of_not_gt hs')]
        exact (h.values he ⟨hr,hr'⟩).1.le
    · have hR := le_of_not_gt hr'
      rw [h.zero e hR, h.zero e (hR.trans hrs)]
  intro r s hrs
  have hle := hanti (show max r 0 ∈ Ici 0 from le_max_right r 0)
    (show max s 0 ∈ Ici 0 from le_max_right s 0) (max_le_max hrs le_rfl)
  simpa only [occupiedU,max_eq_left (le_max_right r 0),max_eq_left (le_max_right s 0)] using hle

theorem Canonical.occupied (h : Canonical a u R F) (hu : IsGroundState a u) (hp : 2 ≤ a.p)
    (w : WeakRadialWitness u) (he : ‖e‖ = 1) :
    Occupied a R (occupiedU a u R F e) (fun r => potential a u (r • e)) := by
  have ha := hu.isAdmissible
  have hs := hu.isSolution
  have ht := h.radial ha w he
  refine ⟨h.radius,fun _ hr => (h.values he hr).1,fun _ hr => h.zero e hr,
    h.strict hu hp w he,(h.anti hu hp w he).measurable,
    ((hs.potential_continuous ha).comp (continuous_id.smul continuous_const)).continuousOn,
    fun _ _ => hs.potential_pos ha _,P2Mass.ground_potential_strictAntiOn_general hu w he,
    fun _ hr => (h.values he hr).2.2.symm,fun _ hr => (h.values he hr).2.1,?_,
    h.edge _ (ray_norm he h.radius.le)⟩
  intro x
  rw [potential_round ha w (ray_norm he (norm_nonneg x))]
  apply integral_congr_ae
  filter_upwards [ht,hs.2.1] with y hy hpos
  rw [absPow,abs_of_nonneg hpos,hy]

theorem obtain_occupied (hu : IsGroundState a u) (hp : 2 ≤ a.p) (_ha : 2 < a.alpha) :
    ∃ (z : Space a.N) (R : ℝ) (U V : ℝ → ℝ), Occupied a R U V ∧
      ∀ᵐ x ∂volume, u (z+x) = U ‖x‖ := by
  obtain ⟨v,hv,⟨z,hz⟩,⟨w⟩⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness hu
  obtain ⟨F,hF⟩ := canonical_exists hv hp w
  let : NeZero a.N := ⟨Nat.ne_of_gt hu.isAdmissible.1⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  refine ⟨z,_,_,_,hF.occupied hv hp w he,?_⟩
  have ht : ∀ᵐ x ∂volume, u x = v (x-z) := hz
  filter_upwards [(measurePreserving_add_right volume z).quasiMeasurePreserving.ae ht,
    hF.radial hv.isAdmissible w he] with x hx hy
  change u (x+z) = v (x+z-z) at hx
  rw [add_comm z,hx,add_sub_cancel_right,hy]

end HOContSlide
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace HOContSlide
variable {a : Parameters} {u : Profile a.N} {e : Space a.N}
variable {R S : ℝ} {U G V W : ℝ → ℝ} {q θ r : ℝ}

theorem Occupied.profile_nn (h : Occupied a R U V) (hr : 0 ≤ r) : 0 ≤ U r := by
  rcases lt_or_ge r R with h'|h'
  · exact (h.pos r ⟨hr,h'⟩).le
  · exact (h.zero r h').ge

theorem Occupied.profile_anti (h : Occupied a R U V) : AntitoneOn U (Ici 0) := by
  intro x hx y hy hxy
  rcases lt_or_ge y R with hy'|hy'
  · exact h.anti.antitoneOn ⟨hx,hxy.trans_lt hy'⟩ ⟨hy,hy'⟩ hxy
  · rw [h.zero y hy']
    exact h.profile_nn hx

theorem separating_level (h : Occupied a R U V)
    (hord : ∀ x y : ℝ, 0 < x → x < y → G x < U x → G y ≤ U y) :
    ∃ θ : ℝ, 0 ≤ θ ∧ (∀ r, 0 < r → G r < U r → U r ≤ θ) ∧
      ∀ r, 0 < r → U r < G r → θ ≤ U r := by
  let B := insert (0:ℝ) {t | ∃ x, 0 < x ∧ G x < U x ∧ U x = t}
  have hzero : (0:ℝ) ∈ B := mem_insert _ _
  have hb : BddAbove B := by
    refine ⟨U 0,?_⟩
    rintro t (ht|⟨x,hx,_,rfl⟩)
    · rw [ht]
      exact h.profile_nn le_rfl
    · exact h.profile_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx.le
  refine ⟨sSup B,le_csSup hb hzero,fun x hx hlt =>
    le_csSup hb (Or.inr ⟨x,hx,hlt,rfl⟩),?_⟩
  intro y hy hlt
  apply csSup_le ⟨0,hzero⟩
  rintro t (ht|⟨x,hx,hlt',rfl⟩)
  · rw [ht]
    exact h.profile_nn hy.le
  have hxy : y ≤ x := le_of_not_gt fun hl => hlt.not_ge (hord x y hx hl hlt')
  exact h.profile_anti (mem_Ici.mpr hy.le) (mem_Ici.mpr hx.le) hxy

def score (q θ t : ℝ) : ℝ := q/2 * θ^(q-2) * t^2 - t^q

theorem score_cont (hq : 2 < q) (θ : ℝ) : Continuous (score q θ) :=
  (continuous_const.mul (continuous_id.pow 2)).sub
    (Real.continuous_rpow_const (two_pos.trans hq).le)

theorem score_deriv (θ : ℝ) (hr : 0 < r) :
    deriv (score q θ) r = q*r*(θ^(q-2) - r^(q-2)) := by
  have hd : HasDerivAt (score q θ)
      (q/2*θ^(q-2)*((2:ℕ)*r^(2-1:ℕ)*1) - q*r^(q-1)) r :=
    (((hasDerivAt_id' r).pow 2).const_mul _).sub
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne'))
  rw [hd.deriv,show q-1=q-2+1 by ring,Real.rpow_add hr,Real.rpow_one]
  norm_num
  ring

theorem score_up (hq : 2 < q) (θ : ℝ) : StrictMonoOn (score q θ) (Icc 0 θ) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (score_cont hq _).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [score_deriv _ hx.1]
  exact mul_pos (mul_pos (two_pos.trans hq) hx.1)
    (sub_pos.mpr (Real.rpow_lt_rpow hx.1.le hx.2 (sub_pos.mpr hq)))

theorem score_down (hq : 2 < q) (hθ : 0 ≤ θ) : StrictAntiOn (score q θ) (Ici θ) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (score_cont hq _).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have hx' := hθ.trans_lt (mem_Ioi.mp hx)
  rw [score_deriv _ hx']
  exact mul_neg_of_pos_of_neg (mul_pos (two_pos.trans hq) hx')
    (sub_neg.mpr (Real.rpow_lt_rpow hθ (mem_Ioi.mp hx) (sub_pos.mpr hq)))

theorem strict_score (ha : a.IsAdmissible) (h₁ : Occupied a R U V)
    (h₂ : Occupied a S G W)
    (hord : ∀ x y : ℝ, 0 < x → x < y → G x < U x → G y ≤ U y) :
    ∃ θ : ℝ, ∀ r, 0 < r → U r ≠ G r → score a.q θ (G r) < score a.q θ (U r) := by
  obtain ⟨θ,hθ,hl,hr⟩ := separating_level h₁ hord
  refine ⟨θ,?_⟩
  intro x hx hne
  rcases lt_or_gt_of_ne hne with h|h
  · have hm := hr x hx h
    exact score_down ha.q_gt_two hθ (mem_Ici.mpr hm) (mem_Ici.mpr (hm.trans h.le)) h
  · have hm := hl x hx h
    exact score_up ha.q_gt_two θ ⟨h₂.profile_nn hx.le,h.le.trans hm⟩
      ⟨h₁.profile_nn hx.le,hm⟩ h
end HOContSlide
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace HOContSlide
variable {a : Parameters} {u : Profile a.N} {e : Space a.N}
variable {R S : ℝ} {U G V W : ℝ → ℝ} {v : Profile a.N} {zu zv : Space a.N}

def shiftedScore (a : Parameters) (θ : ℝ) (z : Space a.N) (u : Profile a.N) : Profile a.N :=
  fun y => score a.q θ |u (z+y)|

theorem score_integrable (hu : IsGroundState a u) (θ : ℝ) :
    Integrable (fun x => score a.q θ |u x|) (volume : Measure (Space a.N)) := by
  have h := hu.isSolution.1
  exact (h.massL2_integrable.const_mul _).sub (h.localLq_integrable hu.isAdmissible.q_pos)

theorem shiftedScore_int (hu : IsGroundState a u) (θ : ℝ) (z : Space a.N) :
    Integrable (shiftedScore a θ z u) (volume : Measure (Space a.N)) :=
  ((measurePreserving_add_left volume z).integrable_comp
    (score_integrable hu θ).aestronglyMeasurable).mpr (score_integrable hu θ)

theorem shiftedScore_value (hu : IsGroundState a u) (θ : ℝ) (z : Space a.N) :
    (∫ y, shiftedScore a θ z u y) = a.q/2*θ^(a.q-2)*massL2 u - localLq a.q u := by
  have h := hu.isSolution.1
  rw [show (∫ y, shiftedScore a θ z u y) = ∫ y, score a.q θ |u y| from
    integral_add_left_eq_self (fun y => score a.q θ |u y|) z]
  change (∫ y, a.q/2*θ^(a.q-2)*|u y|^2 - absPow a.q u y ∂lebesgue a.N) = _
  rw [integral_sub (h.massL2_integrable.const_mul _) (h.localLq_integrable hu.isAdmissible.q_pos),
    integral_const_mul]
  rfl

theorem shiftedScore_eq (hu : IsGroundState a u) (hv : IsGroundState a v)
    {θ : ℝ} (hle : ∀ᵐ y ∂volume, shiftedScore a θ zv v y ≤ shiftedScore a θ zu u y) :
    ∀ᵐ y ∂volume, shiftedScore a θ zu u y = shiftedScore a θ zv v y := by
  have hi := shiftedScore_int hu θ zu
  have hj := shiftedScore_int hv θ zv
  have he : (∫ y, shiftedScore a θ zu u y - shiftedScore a θ zv v y) = 0 := by
    rw [integral_sub hi hj,shiftedScore_value hu,shiftedScore_value hv,
      hu.common_massL2 hv,hu.common_localLq hv,sub_self]
  have hn : 0 ≤ᵐ[volume] shiftedScore a θ zu u - shiftedScore a θ zv v :=
    hle.mono fun _ hx => sub_nonneg.mpr hx
  have heq := (integral_eq_zero_iff_of_nonneg_ae hn (hi.sub hj)).mp he
  exact heq.mono fun _ hx => sub_eq_zero.mp hx

theorem equal_from_order (hu : IsGroundState a u) (hv : IsGroundState a v)
    (h₁ : Occupied a R U V) (h₂ : Occupied a S G W)
    (hu_repr : ∀ᵐ x ∂volume, u (zu+x) = U ‖x‖)
    (hv_repr : ∀ᵐ x ∂volume, v (zv+x) = G ‖x‖)
    (hord : ∀ x y : ℝ, 0 < x → x < y → G x < U x → G y ≤ U y) :
    ∃ z : Space a.N, ∀ᵐ x ∂volume, u x = v (x-z) := by
  obtain ⟨θ,hscore⟩ := strict_score hu.isAdmissible h₁ h₂ hord
  let : NeZero a.N := ⟨Nat.ne_of_gt hu.isAdmissible.1⟩
  have hae : ∀ᵐ y ∂volume, u (zu+y) ≠ v (zv+y) →
      shiftedScore a θ zv v y < shiftedScore a θ zu u y := by
    filter_upwards [hu_repr,hv_repr,(volume : Measure (Space a.N)).ae_ne 0] with y hy hy' hne
    intro hneq
    rw [hy,hy'] at hneq
    rw [shiftedScore,shiftedScore,hy,hy',abs_of_nonneg (h₁.profile_nn (norm_nonneg _)),
      abs_of_nonneg (h₂.profile_nn (norm_nonneg _))]
    exact hscore _ (norm_pos_iff.mpr hne) hneq
  have hle : ∀ᵐ y ∂volume, shiftedScore a θ zv v y ≤ shiftedScore a θ zu u y := by
    filter_upwards [hae] with y hy
    by_cases he : u (zu+y) = v (zv+y)
    · rw [shiftedScore,shiftedScore,he]
    exact (hy he).le
  have heq : ∀ᵐ y ∂volume, u (zu+y) = v (zv+y) := by
    filter_upwards [hae,shiftedScore_eq hu hv hle] with y hy h
    by_contra hne
    exact (hy hne).ne h.symm
  refine ⟨zu-zv,?_⟩
  filter_upwards [(measurePreserving_sub_right volume zu).quasiMeasurePreserving.ae heq] with x hx
  change u (zu+(x-zu)) = v (zv+(x-zu)) at hx
  rwa [show zu+(x-zu) = x by abel,show zv+(x-zu) = x-(zu-zv) by abel] at hx
end HOContSlide
end
end

section
open TfcTf000
namespace HOContSlide
def SingleOrder (U G : ℝ → ℝ) : Prop := ∀ x y : ℝ, 0 < x → x < y → G x < U x → G y ≤ U y
def OrderLaw : Prop :=
  ∀ {a : Parameters} {R S : ℝ} {U G V W : ℝ → ℝ},
    a.IsAdmissible → 3 ≤ a.N → 2 < a.alpha → 2 ≤ a.p →
      Occupied a R U V → Occupied a S G W → SingleOrder U G ∨ SingleOrder G U
end HOContSlide
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace HOContSlide
variable {a : Parameters} {u : Profile a.N} {e : Space a.N}
theorem ordered_unique (ho : OrderLaw) (hN : 3 ≤ a.N) (hα : 2 < a.alpha)
    (hp : 2 ≤ a.p) {v : Profile a.N} (hu : IsGroundState a u) (hv : IsGroundState a v) :
    TranslationEquivalent u v := by
  obtain ⟨zu,R,U,V,h₁,he₁⟩ := obtain_occupied hu hp hα
  obtain ⟨zv,S,G,W,h₂,he₂⟩ := obtain_occupied hv hp hα
  rcases ho hu.isAdmissible hN hα hp h₁ h₂ with h|h
  · exact equal_from_order hu hv h₁ h₂ he₁ he₂ h
  · exact TranslationEquivalent.symm (equal_from_order hv hu h₂ h₁ he₂ he₁ h)

def rawFeasible (a : Parameters) (u : Profile a.N) : Prop :=
  MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal a.q) volume ∧
    ¬(u =ᵐ[volume] fun _ => 0) ∧
    (a.N:ℝ)*localEnergy a u - ((a.N:ℝ)+a.alpha)*interaction a u/(2*a.p) = 0

def rawGround (a : Parameters) (u : Profile a.N) : Prop :=
  rawFeasible a u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
  (∀ᵐ x ∂volume, u x + (u x)^(a.q-1) = potential a u x * (u x)^(a.p-1)) ∧
  (∀ w, rawFeasible a w → energy a u ≤ energy a w)

theorem raw_to_ground (ha : a.IsAdmissible) (hu : rawGround a u) : IsGroundState a u := by
  obtain ⟨⟨h₂,hq,hn,hp⟩,hnn,he,hl⟩ := hu
  refine ⟨ha,⟨⟨h₂,hq⟩,hnn,hn,he⟩,⟨⟨h₂,hq⟩,hn,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy]
    exact hp
  · rintro w ⟨⟨hw,hw'⟩,hn',hp'⟩
    rw [pohozaev_eq_localEnergy] at hp'
    exact hl w ⟨hw,hw',hn',hp'⟩

theorem full_order (ho : OrderLaw) (N : ℕ) (α p q : ℝ) (hN : 3 ≤ N)
    (hα : 2 < α) (hαN : α < N) (hp : 2 ≤ p)
    (hq : 2*(N:ℝ)*p/((N:ℝ)+α) < q) (u v : Profile N)
    (hu : rawGround ⟨N,α,p,q⟩ u) (hv : rawGround ⟨N,α,p,q⟩ v) :
    TranslationEquivalent u v := by
  have hn : 0 < (N:ℝ) := by positivity
  have ha : Parameters.IsAdmissible ⟨N,α,p,q⟩ := by
    refine ⟨by change 1 ≤ N; omega,two_pos.trans hα,hαN,?_,hq⟩
    change ((N:ℝ)+α)/(N:ℝ) < p
    exact lt_of_lt_of_le ((div_lt_iff₀ hn).mpr (by linarith only [hαN])) hp
  exact ordered_unique ho hN hα hp (raw_to_ground ha hu) (raw_to_ground ha hv)
end HOContSlide
end
end

section
open Real
noncomputable section
namespace HOContSlide

def law (p q x : ℝ) := x^(2-p) + x^(q-p)

variable {p q b c D d u v : ℝ}

theorem law_pos (p q : ℝ) (hu : 0 < u) : 0 < law p q u := add_pos (rpow_pos_of_pos hu _) (rpow_pos_of_pos hu _)

theorem law_factor (p q : ℝ) (hu : 0 < u) :
    law p q u = u^(2-p)*(1+u^(q-2)) := by
  rw [law,mul_add,mul_one,← rpow_add hu,show 2-p+(q-2)=q-p by ring]

theorem law_log (p q : ℝ) (hu : 0 < u) :
    log (law p q u) = (2-p)*log u + log (1+u^(q-2)) := by
  rw [law_factor _ _ hu,log_mul (rpow_pos_of_pos hu _).ne' (by positivity),log_rpow hu]

private def psi (r x : ℝ) := (1+r*x)/(1+x)

private lemma psi_pos {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) : 0 < psi r x :=
  div_pos (by positivity) (by positivity)

private lemma psi_le_one {r x : ℝ} (hr : r ≤ 1) (hx : 0 ≤ x) : psi r x ≤ 1 :=
  (div_le_one (by positivity : 0 < 1+x)).mpr (by nlinarith)

private lemma psi_diff {r x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    psi r x - psi r y = (1-r)/((1+x)*(1+y)) * (y-x) := by
  unfold psi
  field_simp
  ring

private lemma psi_anti {r x y : ℝ} (hr : r ≤ 1) (hx : 0 ≤ x) (hxy : x ≤ y) :
    psi r y ≤ psi r x := by
  have hy := hx.trans hxy
  rw [← sub_nonneg,psi_diff hx hy]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hr) (by positivity)) (sub_nonneg.mpr hxy)

private lemma log_psi (p q : ℝ) (hd : 0 < d) (hu : 0 < u) :
    log (law p q (d*u)) - log (law p q u) =
      (2-p)*log d + log (psi (d^(q-2)) (u^(q-2))) := by
  rw [law_log _ _ (mul_pos hd hu),law_log _ _ hu,
    log_mul hd.ne' hu.ne',mul_rpow hd.le hu.le,psi,log_div (by positivity) (by positivity)]
  ring

private lemma log_upper {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    log y - log x ≤ y - x := by
  have h := one_pos.trans_le hx
  have h' := h.trans_le hy
  rw [← log_div h'.ne' h.ne']
  refine (log_le_sub_one_of_pos (div_pos h' h)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ h]
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hx)]

private lemma log_lower {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y-x ≤ log y - log x := by
  have h := hx.trans_le hxy
  rw [← log_div h.ne' hx.ne']
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (div_pos h hx))
  rw [inv_div,le_sub_comm,div_le_iff₀ h]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hy)]

theorem law_log_upper (hp : 2 ≤ p) (hq : p < q) (hv : 0 < v) (hvu : v ≤ u) :
    log (law p q u)-log (law p q v) ≤ u^(q-2)-v^(q-2) := by
  have hm := rpow_le_rpow hv.le hvu (sub_nonneg.mpr (hp.trans hq.le))
  have h0 := log_upper (le_add_of_nonneg_right (rpow_nonneg hv.le (q-2)) :
    (1:ℝ) ≤ 1 + v^(q-2)) (add_le_add_right hm _)
  have h1 := mul_le_mul_of_nonpos_left (log_le_log hv hvu) (sub_nonpos.mpr hp)
  rw [law_log _ _ (hv.trans_le hvu),law_log _ _ hv]
  linarith only [h0,h1]

theorem law_ratio_anti (hp : 2 ≤ p) (hq : p < q) (hD : 0 < D) (hD1 : D < 1)
    (hv : 0 < v) (hvu : v ≤ u) :
    log (law p q (D*u)) - log (law p q u) ≤ log (law p q (D*v)) - log (law p q v) := by
  have hr := sub_nonneg.mpr (hp.trans hq.le)
  have hm := rpow_le_rpow hv.le hvu hr
  rw [log_psi _ _ hD (hv.trans_le hvu),log_psi _ _ hD hv]
  exact add_le_add le_rfl (log_le_log (psi_pos (rpow_nonneg hD.le _)
    (rpow_nonneg (hv.le.trans hvu) _)) (psi_anti (rpow_le_one hD.le hD1.le hr)
      (rpow_nonneg hv.le _) hm))

theorem pressure_gap (hp : 2 ≤ p) (hq : p < q) (hb : 0 < b) (hbc : b ≤ c)
    (hD : 0 < D) (hD1 : D < 1) (_hf : floorU p q ≤ D*b)
    (hd : 0 < d) (hdD : d ≤ D) (hv : b ≤ v) (hvu : v < u) (hu : u ≤ c)
    (hf' : floorU p q ≤ d*v) :
    log (law p q (d*u)) - log (law p q u) ≤ log (law p q (D*b)) - log (law p q b) ∧
    (1-D^(q-2))/(1+c^(q-2))^2 * (log (law p q u)-log (law p q v)) ≤
      (log (law p q (d*v))-log (law p q v)) -
        (log (law p q (d*u))-log (law p q u)) := by
  have hu0 := (hb.trans_le hv).trans hvu
  have hv0 := hb.trans_le hv
  have hc0 := hb.trans_le hbc
  constructor
  · have hl : law p q (d*u) ≤ law p q (D*u) := by
      rcases hdD.eq_or_lt with he|he
      · rw [he]
      · exact (law_mono hp hq (mul_pos hd hu0) (hf'.trans (mul_le_mul_of_nonneg_left hvu.le hd.le))
          (mul_lt_mul_of_pos_right he hu0)).le
    exact (sub_le_sub (log_le_log (law_pos _ _ (mul_pos hd hu0)) hl) le_rfl).trans
      (law_ratio_anti hp hq hD hD1 hb (hv.trans hvu.le))
  have hr := sub_nonneg.mpr (hp.trans hq.le)
  have hDr := rpow_le_one hD.le hD1.le hr
  have hdr := rpow_le_rpow hd.le hdD hr
  have hvu' := rpow_le_rpow hv0.le hvu.le hr
  have huc := rpow_le_rpow hu0.le hu hr
  have hvc := hvu'.trans huc
  have hvp := rpow_nonneg hv0.le (q-2)
  have hup := rpow_nonneg hu0.le (q-2)
  have hdp := rpow_nonneg hd.le (q-2)
  have hden : (1+v^(q-2))*(1+u^(q-2)) ≤ (1+c^(q-2))^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hscale : (1-D^(q-2))/(1+c^(q-2))^2 ≤
      (1-d^(q-2))/((1+v^(q-2))*(1+u^(q-2))) := by
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hDr) (by positivity) hden).trans
      (div_le_div_of_nonneg_right (by linarith only [hdr]) (by positivity))
  rw [log_psi _ _ hd hv0, log_psi _ _ hd hu0,add_sub_add_left_eq_sub]
  refine le_trans ?_ (log_lower (psi_pos hdp hup) (psi_anti (hdr.trans hDr) hvp hvu')
    (psi_le_one (hdr.trans hDr) hvp))
  rw [psi_diff hvp hup]
  exact (mul_le_mul_of_nonneg_left (law_log_upper hp hq hv0 hvu.le)
    (div_nonneg (sub_nonneg.mpr hDr) (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hscale (sub_nonneg.mpr hvu'))

end HOContSlide
end
end
