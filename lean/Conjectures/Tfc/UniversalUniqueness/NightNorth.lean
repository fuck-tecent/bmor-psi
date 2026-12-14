import Mathlib
import Conjectures.Tfc.Tf015.AngularProfiles
import Conjectures.Tfc.Tf001
import Conjectures.Tfc.Tf004.OriginalInverse
import Conjectures.Tfc.Tf039.P2MassPotentialOrder

-- TF016 higher orders using the TF015 angular kernel.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
section
open MeasureTheory Filter Set Topology TfcTf000
open scoped ENNReal NNReal
noncomputable section
namespace NorthSlide016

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

end NorthSlide016
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
noncomputable section
namespace NorthSlide016
theorem law_mono {p q t u : ℝ} (hp : 2 ≤ p) (hq : p < q) (ht : 0 < t)
    (hfloor : floorU p q ≤ t) (htu : t < u) :
    t^(2-p)+t^(q-p) < u^(2-p)+u^(q-p) := by
  rcases hp.eq_or_lt with h|h
  · exact OriginalPositiveInverse.boundary_strictMonoOn_le_two (le_of_eq h.symm) hq
      ht.le (ht.trans htu).le htu
  · rw [floorU,ite_eq_right h.ne'] at hfloor
    exact Endpoint.boundary_strictMonoOn_jump_branch h hq hfloor (hfloor.trans htu.le) htu

end NorthSlide016
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace NorthSlide016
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

end NorthSlide016
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace NorthSlide016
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
end NorthSlide016
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace NorthSlide016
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
end NorthSlide016
end
end

section
open TfcTf000
namespace NorthSlide016
def SingleOrder (U G : ℝ → ℝ) : Prop := ∀ x y : ℝ, 0 < x → x < y → G x < U x → G y ≤ U y
def OrderLaw : Prop :=
  ∀ {a : Parameters} {R S : ℝ} {U G V W : ℝ → ℝ},
    a.IsAdmissible → 3 ≤ a.N → 2 < a.alpha → 2 ≤ a.p →
      Occupied a R U V → Occupied a S G W → SingleOrder U G ∨ SingleOrder G U
end NorthSlide016
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace NorthSlide016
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
end NorthSlide016
end
end

section
open Real
noncomputable section
namespace NorthSlide016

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

end NorthSlide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace NorthSlide016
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

end NorthSlide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace NorthSlide016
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

end NorthSlide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace NorthSlide016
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
end NorthSlide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace NorthSlide016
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

end NorthSlide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace NorthSlide016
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

end NorthSlide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace NorthSlide016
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

end NorthSlide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace NorthSlide016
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

end NorthSlide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace NorthSlide016
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

lemma law_le {x y : ℝ} (hp : 2 ≤ p) (hq : p < q) (hx : 0 < x)
    (hf : floorU p q ≤ x) (h : x ≤ y) : law p q x ≤ law p q y := by
  rcases h.eq_or_lt with h|h
  · rw [h]
  · exact (law_mono hp hq hx hf h).le

lemma trace_law (h : Occupied a R U V) {x : ℝ} (hx : Real.exp x < R) :
    traceV V x = Real.log (law a.p a.q (U (Real.exp x))) := by
  rw [traceV,portal,h.law _ ⟨(Real.exp_pos _).le,hx⟩,law]

def margin (p q b D : ℝ) := Real.log (law p q (D*b)) - Real.log (law p q b)
def reward (q c D : ℝ) := (1-D^(q-2))/(1+c^(q-2))^2

lemma margin_neg (hp : 2 ≤ p) (hq : p < q) {b D : ℝ}
    (hb : 0 < b) (hD : 0 < D) (hD' : D < 1) (hf : floorU p q ≤ D*b) :
    margin p q b D < 0 :=
  sub_neg.mpr (Real.log_lt_log (law_pos _ _ (mul_pos hD hb))
    (law_mono hp hq (mul_pos hD hb) hf (mul_lt_of_lt_one_left hb hD')))

lemma reward_pos {c D : ℝ} (hq : 2 < q) (hc : 0 < c) (hD : 0 < D) (hD' : D < 1) :
    0 < reward q c D :=
  div_pos (sub_pos.mpr (Real.rpow_lt_one hD.le hD' (sub_pos.mpr hq))) (by positivity)

lemma bad_pressure (ha : a.IsAdmissible) (hp : 2 ≤ a.p) (h : Occupied a R U V)
    (g : Occupied a S G W) {τ x y b D d : ℝ} (hb : 0 < b)
    (hD : 0 < D) (hD' : D < 1) (hf : floorU a.p a.q ≤ D*b) (hd : 0 < d)
    (hd' : d ≤ D) (hxy : x < y) (hy : Real.exp y < R)
    (hy' : Real.exp (y+τ) < S) (hu : b ≤ U (Real.exp y))
    (hxG : G (Real.exp (x+τ)) < d*U (Real.exp x))
    (hyG : d*U (Real.exp y) < G (Real.exp (y+τ))) :
    diff V W τ x < margin a.p a.q b D ∧
      reward a.q (U 0) D * (traceV V x-traceV V y) ≤ diff V W τ y - diff V W τ x := by
  let u := U (Real.exp x)
  let v := U (Real.exp y)
  let t := max d (floorU a.p a.q / v)
  have hv : 0 < v := hb.trans_le hu
  have hx : Real.exp x < R := (Real.exp_lt_exp.mpr hxy).trans hy
  have hx' : Real.exp (x+τ) < S :=
    (Real.exp_lt_exp.mpr (show x+τ < y+τ by linarith)).trans hy'
  have hvu : v < u := h.anti ⟨(Real.exp_pos _).le,hx⟩
    ⟨(Real.exp_pos _).le,hy⟩ (Real.exp_lt_exp.mpr hxy)
  have huc : u ≤ U 0 := h.top _ (Real.exp_pos _).le
  have htv : t*v = max (d*v) (floorU a.p a.q) := by
    unfold t
    rw [max_mul_of_nonneg _ _ hv.le,div_mul_cancel₀ _ hv.ne']
  have h₀ : 0 < t := hd.trans_le (le_max_left _ _)
  have htD : t ≤ D := max_le hd' ((div_le_iff₀ hv).mpr
    (hf.trans (mul_le_mul_of_nonneg_left hu hD.le)))
  have hfl : floorU a.p a.q ≤ t*v := by rw [htv]; exact le_max_right _ _
  have hxt : G (Real.exp (x+τ)) < t*u :=
    hxG.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (hv.trans hvu).le)
  have hyt : t*v ≤ G (Real.exp (y+τ)) := by
    rw [htv]
    exact max_le hyG.le (g.floor _ ⟨(Real.exp_pos _).le,hy'⟩)
  have h₁ : Real.log (law a.p a.q (G (Real.exp (x+τ)))) < Real.log (law a.p a.q (t*u)) :=
    Real.log_lt_log (law_pos _ _ (g.pos _ ⟨(Real.exp_pos _).le,hx'⟩))
      (law_mono hp ha.q_gt_p (g.pos _ ⟨(Real.exp_pos _).le,hx'⟩)
        (g.floor _ ⟨(Real.exp_pos _).le,hx'⟩) hxt)
  have h₂ := Real.log_le_log (law_pos _ _ (mul_pos h₀ hv))
    (law_le hp ha.q_gt_p (mul_pos h₀ hv) hfl hyt)
  obtain ⟨h₃,h₄⟩ := pressure_gap hp ha.q_gt_p hb ((hu.trans hvu.le).trans huc)
    hD hD' hf h₀ htD hu hvu huc hfl
  unfold diff margin reward
  rw [trace_law h hx,trace_law h hy,trace_law g hx',trace_law g hy']
  simp only [u,v] at h₁ h₂ h₃ h₄
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end NorthSlide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace NorthSlide016
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

lemma subfloor (h : Occupied a R U V) {r : ℝ} (hr : 0 ≤ r) (hr' : r < R) :
    floorU a.p a.q < U r := by
  obtain ⟨s,h₁,h₂⟩ := exists_between hr'
  have hs : s ∈ Ico (0:ℝ) R := ⟨hr.trans h₁.le,h₂⟩
  exact (h.floor _ hs).trans_lt (h.anti ⟨hr,hr'⟩ hs h₁)

lemma steady_above (ha : a.IsAdmissible) (hp : 2 ≤ a.p) (hα : 2 < a.alpha)
    (h : Occupied a R U V) (g : Occupied a S G W) (h₀ : V 0 ≤ W 0)
    {A : ℝ} (hA : 0 < A) (hsep : Real.log S-A < Real.log R) :
    Steady V W A := by
  let r := Real.exp (Real.log S-A)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < R := (Real.exp_lt_exp.mpr hsep).trans_eq (Real.exp_log h.rad)
  let b := U r
  have hb : 0 < b := h.pos _ ⟨hr.le,hr'⟩
  let d₀ := Real.exp (-(a.alpha*A)/a.p)
  have hd₀ : 0 < d₀ := Real.exp_pos _
  have hd₁ : d₀ < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos ha.alpha_pos hA)) ha.p_pos)
  let D := max d₀ (floorU a.p a.q / b)
  have hD : 0 < D := hd₀.trans_le (le_max_left _ _)
  have hD' : D < 1 := max_lt hd₁ ((div_lt_one hb).mpr (subfloor h hr.le hr'))
  have hf : floorU a.p a.q ≤ D*b := (div_le_iff₀ hb).mp (le_max_right _ _)
  have hm := margin_neg hp ha.q_gt_p hb hD hD' hf
  have hx := Real.log_le_log (h.vpos 0 (mem_Ici.mpr le_rfl)) h₀
  obtain ⟨l,hl⟩ := eventually_atBot.mp (g.trace_bot.eventually (eventually_gt_nhds
    (show margin a.p a.q b D + Real.log (V 0) < Real.log (W 0) by linarith)))
  have hk := reward_pos (hp.trans_lt ha.q_gt_p) (h.pos 0 ⟨le_rfl,h.rad⟩) hD hD'
  refine sliding (h.trace_reg ha hα) (g.trace_reg ha hα) (l:=l) (u:=Real.log S) hk ?_
  intro τ hτ hs
  obtain ⟨d,x,y,hd,hd',hxy,hxG,hyG⟩ := bad_input ha hα h g hs
  have hdy : d ≤ D := by
    refine hd'.le.trans (le_trans (b:=d₀) ?_ (le_max_left _ _))
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (mul_le_mul_of_nonneg_left hτ ha.alpha_pos.le)) ha.p_pos.le)
  have hy' : Real.exp (y+τ) < S := by
    by_contra! hS
    rw [g.zero _ hS] at hyG
    exact (not_lt.mpr (mul_nonneg hd.le (h.nn _ (Real.exp_pos _).le))) hyG
  have hyS : y+τ < Real.log S := (Real.lt_log_iff_exp_lt g.rad).mpr hy'
  have hyr : Real.exp y < r := Real.exp_lt_exp.mpr (by linarith)
  have hy := hyr.trans hr'
  have hu : b ≤ U (Real.exp y) :=
    h.anti.antitoneOn ⟨(Real.exp_pos _).le,hy⟩ ⟨hr.le,hr'⟩ hyr.le
  obtain ⟨h₁,h₂⟩ := bad_pressure ha hp h g hb hD hD' hf hd hdy hxy hy hy' hu hxG hyG
  refine ⟨x,y,?_,hxy,hyS.le,h₁.trans hm,h₂⟩
  by_contra! hlt
  unfold diff at h₁
  linarith only [h₁,h.trace_top x,hl _ hlt.le]

lemma steady_limit (ha : a.IsAdmissible) (hp : 2 ≤ a.p) (hα : 2 < a.alpha)
    (h : Occupied a R U V) (g : Occupied a S G W) (h₀ : V 0 ≤ W 0)
    {A : ℝ} (hA : 0 ≤ A) (hsep : Real.log S-A ≤ Real.log R) :
    Steady V W A := by
  intro x y hxy hneg
  have hc (z : ℝ) : Continuous (fun τ => diff V W τ z) :=
    ((g.trace_reg ha hα).cts.comp (continuous_const.add continuous_id)).sub continuous_const
  apply le_of_tendsto_of_tendsto (f:=fun τ => diff V W τ y) (g:=fun τ => diff V W τ x)
    (b:=𝓝[>] A) ((hc y).continuousWithinAt) ((hc x).continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin,((hc x).continuousWithinAt (x:=A)
    (s:=Ioi A)).eventually (eventually_lt_nhds hneg)] with τ hτ hτ'
  have hlt : A < τ := hτ
  exact steady_above ha hp hα h g h₀ (hA.trans_lt hlt) (by linarith) x y hxy hτ'

end NorthSlide016
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace NorthSlide016
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

lemma diff_lt (ha : a.IsAdmissible) (hp : 2 ≤ a.p) (h : Occupied a R U V)
    (g : Occupied a S G W) {τ x : ℝ}
    (hx : Real.exp x < R) (hx' : Real.exp (x+τ) < S)
    (hu : G (Real.exp (x+τ)) < U (Real.exp x)) : diff V W τ x < 0 := by
  have hm : Real.exp (x+τ) ∈ Ico (0:ℝ) S := ⟨(Real.exp_pos _).le,hx'⟩
  rw [diff,trace_law h hx,trace_law g hx',sub_neg]
  exact Real.log_lt_log (law_pos _ _ (g.pos _ hm))
    (law_mono hp ha.q_gt_p (g.pos _ hm) (g.floor _ hm) hu)

lemma source_order (ha : a.IsAdmissible) (h : Occupied a R U V)
    (g : Occupied a S G W) {τ : ℝ}
    (hsrc : ∀ r : ℝ, 0 < r → U r ≤ G (Real.exp τ*r)) (x : ℝ) :
    portal V x ≤ Real.exp (-(a.alpha*τ))*portal W (x+τ) := by
  have hN := ha.1
  let : Nonempty (Fin a.N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  obtain ⟨hi,h₁⟩ := h.integral_repr ha he 0 x
  obtain ⟨hj,h₂⟩ := g.integral_repr ha he τ x
  simp only [mul_zero,neg_zero,Real.exp_zero,one_mul,add_zero] at h₁
  rw [← h₁,← h₂]
  apply integral_mono hi hj
  intro r
  apply mul_le_mul_of_nonneg_left _ (wing_pos _ _ _).le
  unfold loadR srcU
  rw [Real.exp_zero,one_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h.nn _ r.2.out.le)
    (hsrc _ r.2.out) ha.p_pos.le) (mul_nonneg (rieszConstant_pos ha.alpha_pos ha.alpha_lt_N).le
      (Real.rpow_nonneg r.2.out.le _))

lemma edge_order (ha : a.IsAdmissible) (hp : 2 ≤ a.p) (hα : 2 < a.alpha)
    (h : Occupied a R U V) (g : Occupied a S G W) (h₀ : V 0 ≤ W 0) : S ≤ R := by
  by_contra! hs
  let τ := Real.log S-Real.log R
  have ht : 0 < τ := sub_pos.mpr (Real.log_lt_log h.rad hs)
  have hz : Real.log R+τ = Real.log S := by unfold τ; ring
  have hh := steady_limit ha hp hα h g h₀ ht.le (by linarith)
  have hdiff : diff V W τ (Real.log R) = 0 := by
    rw [diff,hz,traceV,traceV,portal,portal,Real.exp_log h.rad,Real.exp_log g.rad,
      h.edge,g.edge,sub_self]
  have hsrc (r : ℝ) (hr : 0 < r) : U r ≤ G (Real.exp τ*r) := by
    rcases lt_or_ge r R with hr'|hr'
    · have hv := Real.log_lt_log hr hr'
      have he : Real.exp (Real.log r+τ) = Real.exp τ*r := by
        rw [add_comm,Real.exp_add,Real.exp_log hr]
      have hm : Real.exp (Real.log r+τ) < S := (Real.exp_lt_exp.mpr
        (show Real.log r+τ < Real.log S by linarith)).trans_eq (Real.exp_log g.rad)
      by_contra! hlt
      have hl := diff_lt ha hp h g ((Real.exp_log hr).trans_lt hr') hm
        (by rw [he,Real.exp_log hr];exact hlt)
      linarith only [hh _ _ hv hl,hl,hdiff]
    · rw [h.zero _ hr']
      exact g.nn _ (mul_pos (Real.exp_pos _) hr).le
  have ht' := source_order ha h g hsrc (Real.log R)
  have hh' : W S = V R := g.edge.trans h.edge.symm
  rw [hz,portal,portal,Real.exp_log g.rad,Real.exp_log h.rad,hh'] at ht'
  exact (not_le.mpr (mul_lt_of_lt_one_left (h.vpos R h.rad.le)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha.alpha_pos ht))))) ht'

lemma sorted (ha : a.IsAdmissible) (hp : 2 ≤ a.p) (hα : 2 < a.alpha)
    (h : Occupied a R U V) (g : Occupied a S G W) (h₀ : V 0 ≤ W 0) :
    SingleOrder U G := by
  have hs := edge_order ha hp hα h g h₀
  have hh := steady_limit ha hp hα h g h₀ (A:=0) le_rfl
    (by rw [sub_zero];exact Real.log_le_log g.rad hs)
  intro x y hx hxy hlt
  by_contra! hgt
  have hy := hx.trans hxy
  have hyS : y < S := by
    by_contra! hS
    rw [g.zero _ hS] at hgt
    exact hgt.not_ge (h.nn _ hy.le)
  have h₁ : diff V W 0 (Real.log x) < 0 := diff_lt ha hp h g
    (by rw [Real.exp_log hx];exact (hxy.trans hyS).trans_le hs)
    (by rw [add_zero,Real.exp_log hx];exact hxy.trans hyS)
    (by rw [add_zero,Real.exp_log hx];exact hlt)
  have h₂ : diff W V 0 (Real.log y) < 0 := diff_lt ha hp g h
    (by rw [Real.exp_log hy];exact hyS)
    (by rw [add_zero,Real.exp_log hy];exact hyS.trans_le hs)
    (by rw [add_zero,Real.exp_log hy];exact hgt)
  have h₃ := (hh _ _ (Real.log_lt_log hx hxy) h₁).trans_lt h₁
  rw [diff,add_zero] at h₂ h₃
  linarith only [h₂,h₃]

theorem orderLaw : OrderLaw := by
  intro a R S U G V W ha _ hα hp h g
  rcases le_total (V 0) (W 0) with hc|hc
  · exact Or.inl (sorted ha hp hα h g hc)
  · exact Or.inr (sorted ha hp hα g h hc)

end NorthSlide016
end
end

open MeasureTheory Filter Set Topology NorthSlide016
open scoped ENNReal

theorem NorthSlide016.highOrder : (by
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
      ∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a);
    ∀ (N : ℕ) (α p q : ℝ), 3 ≤ N → 2 < α → α < (N : ℝ) → 2 ≤ p → (2 * (N : ℝ) * p / ((N : ℝ) + α)) < q → target N α p q) := by
  exact full_order orderLaw
