import Mathlib
import Conjectures.Tfc.Tf001
import Conjectures.Tfc.Tf039.P2MassPotentialOrder

section
open MeasureTheory Filter Set Topology TfcTf000
open scoped ENNReal NNReal
noncomputable section
namespace Slide015

structure Full (a : Parameters) (U V : ℝ → ℝ) : Prop where
  pos : ∀ r ∈ Ici 0, 0 < U r
  anti : StrictAntiOn U (Ici 0)
  bounded : Measurable U
  cts : ContinuousOn V (Ici 0)
  vpos : ∀ r ∈ Ici 0, 0 < V r
  vanti : StrictAntiOn V (Ici 0)
  law : ∀ r ∈ Ici 0, V r = (U r)^(2-a.p)+(U r)^(a.q-a.p)
  potential : ∀ x : Space a.N,
    V ‖x‖ = ∫ y : Space a.N, rieszKernel a.N a.alpha (x-y) * (U ‖y‖)^a.p
  L2 : MemLp (fun x : Space a.N => U ‖x‖) 2 volume
  L1 : Integrable (fun x : Space a.N => (U ‖x‖)^a.p) volume
  row : ∀ x : Space a.N, Integrable
    (fun y => rieszKernel a.N a.alpha (x-y)*(U ‖y‖)^a.p) volume

end Slide015
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace Slide015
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


theorem unit_ray (he : ‖e‖ = 1) {r : ℝ} (hr : 0 ≤ r) : ‖r • e‖ = r := by
  rw [norm_smul,he,mul_one,Real.norm_of_nonneg hr]

theorem positive_rep (hu : IsGroundState a u) (hp : a.p < 2)
    (w : WeakRadialWitness u) :
    ∃ U V : ℝ → ℝ, Full a U V ∧ ∀ᵐ x ∂volume, u x = U ‖x‖ := by
  have ha := hu.isAdmissible
  have hs := hu.isSolution
  let : NeZero a.N := ⟨Nat.ne_of_gt ha.1⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  let V : ℝ → ℝ := fun r => potential a u (r • e)
  let U : ℝ → ℝ := fun r => branchInverse a.p a.q 0 (V (max r 0))
  have hm := boundary_strictMonoOn_le_two hp.le ha.q_gt_p
  have hc := (boundary_continuous_le_two hp.le ha.q_gt_p).continuousOn (s:=Ici 0)
  have hV : StrictAntiOn V (Ici 0) := P2Mass.ground_potential_strictAntiOn_general hu w he
  have ht (r : ℝ) : boundaryNonlinearity a.p a.q 0 < V r := by
    rw [boundary_zero_p_lt_two hp ha.q_gt_p]
    exact hs.potential_pos ha _
  have hpos (r : ℝ) : 0 < U r :=
    branchInverse_gt hm hc ha.q_gt_p (ht _)
  have hlaw (r : ℝ) (hr : r ∈ Ici 0) :
      boundaryNonlinearity a.p a.q (U r) = V r := by
    rw [show U r = branchInverse a.p a.q 0 (V r) by
      unfold U; rw [max_eq_left (mem_Ici.mp hr)]]
    exact (branchInverse_mem_and_right hm hc ha.q_gt_p (ht r).le).2
  have hanti : StrictAntiOn U (Ici 0) := by
    intro r hr s ht hrs
    by_contra! hle
    have hb := hm.monotoneOn (mem_Ici.mpr (hpos r).le) (mem_Ici.mpr (hpos s).le) hle
    rw [hlaw r hr,hlaw s ht] at hb
    exact (hV hr ht hrs).not_ge hb
  have hmono : Antitone U := by
    intro r s hrs
    have h := hanti.antitoneOn (show max r 0 ∈ Ici 0 from le_max_right r 0)
      (show max s 0 ∈ Ici 0 from le_max_right s 0) (max_le_max hrs le_rfl)
    simpa only [U,max_eq_left (le_max_right r 0),max_eq_left (le_max_right s 0)] using h
  have hre : ∀ᵐ x ∂volume, u x = U ‖x‖ := by
    filter_upwards [w.ae_eq,(volume : Measure (Space a.N)).ae_ne 0] with x hx hne
    change u x = w.radial ‖x‖ at hx
    rw [hx,ground_radial_inverse_p_lt_two w hu hp (norm_pos_iff.mpr hne)]
    unfold U V
    rw [max_eq_left (norm_nonneg x),potential_round ha w (unit_ray he (norm_nonneg x))]
  have hpow : ∀ᵐ x ∂volume, absPow a.p u x = U ‖x‖ ^ a.p := by
    filter_upwards [hre,hs.2.1] with x hx hn
    rw [absPow,abs_of_nonneg hn,hx]
  refine ⟨U,V,⟨fun r _ => hpos r,hanti,hmono.measurable,
    ((hs.potential_continuous ha).comp (continuous_id.smul continuous_const)).continuousOn,
    fun _ _ => hs.potential_pos ha _,hV,fun r hr => (hlaw r hr).symm,?_,
    MemLp.ae_eq hre hs.1.1,(hs.density_integrable ha).congr hpow,?_⟩,hre⟩
  · intro x
    unfold V
    rw [potential_round ha w (unit_ray he (norm_nonneg x))]
    exact integral_congr_ae (hpow.mono fun _ hx => congrArg (_ * ·) hx)
  · intro x
    exact (hs.potential_row_integrable ha x).congr
      (hpow.mono fun _ hx => congrArg (_ * ·) hx)

theorem obtain_full (hu : IsGroundState a u) (hp : a.p < 2) :
    ∃ (z : Space a.N) (U V : ℝ → ℝ), Full a U V ∧
      ∀ᵐ x ∂volume, u (z+x) = U ‖x‖ := by
  obtain ⟨v,hv,⟨z,hz⟩,⟨w⟩⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness hu
  obtain ⟨U,V,h,hF⟩ := positive_rep hv hp w
  refine ⟨z,U,V,h,?_⟩
  have ht : ∀ᵐ x ∂volume, u x = v (x-z) := hz
  filter_upwards [(measurePreserving_add_right volume z).quasiMeasurePreserving.ae ht,
    hF] with x hx hy
  change u (x+z) = v (x+z-z) at hx
  rw [add_comm z,hx,add_sub_cancel_right,hy]
end Slide015
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace Slide015
variable {a : Parameters} {u : Profile a.N} {e : Space a.N}
variable {U G V W : ℝ → ℝ} {q θ r : ℝ}

theorem Full.profile_nn (h : Full a U V) (hr : 0 ≤ r) : 0 ≤ U r := (h.pos _ hr).le

theorem Full.profile_anti (h : Full a U V) : AntitoneOn U (Ici 0) := h.anti.antitoneOn

theorem separating_level (h : Full a U V)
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

theorem strict_score (ha : a.IsAdmissible) (h₁ : Full a U V)
    (h₂ : Full a G W)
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
end Slide015
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace Slide015
variable {a : Parameters} {u : Profile a.N} {e : Space a.N}
variable {U G V W : ℝ → ℝ} {v : Profile a.N} {zu zv : Space a.N}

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
    (h₁ : Full a U V) (h₂ : Full a G W)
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
end Slide015
end
end

section
open TfcTf000
namespace Slide015
def SingleOrder (U G : ℝ → ℝ) : Prop := ∀ x y : ℝ, 0 < x → x < y → G x < U x → G y ≤ U y
def OrderLaw : Prop :=
  ∀ {a : Parameters} {U G V W : ℝ → ℝ},
    a.IsAdmissible → 3 ≤ a.N → 2 < a.alpha → a.p < 2 →
      Full a U V → Full a G W → SingleOrder U G ∨ SingleOrder G U
end Slide015
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace Slide015
variable {a : Parameters} {u : Profile a.N} {e : Space a.N}
theorem ordered_unique (ho : OrderLaw) (hN : 3 ≤ a.N) (hα : 2 < a.alpha)
    (hp : a.p < 2) {v : Profile a.N} (hu : IsGroundState a u) (hv : IsGroundState a v) :
    TranslationEquivalent u v := by
  obtain ⟨zu,U,V,h₁,he₁⟩ := obtain_full hu hp
  obtain ⟨zv,G,W,h₂,he₂⟩ := obtain_full hv hp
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
    (hα : 2 < α) (hαN : α < N) (hp0 : 1 + α / (N:ℝ) < p) (hp : p < 2)
    (hq : 2*(N:ℝ)*p/((N:ℝ)+α) < q) (u v : Profile N)
    (hu : rawGround ⟨N,α,p,q⟩ u) (hv : rawGround ⟨N,α,p,q⟩ v) :
    TranslationEquivalent u v := by
  have hn : 0 < (N:ℝ) := by positivity
  have ha : Parameters.IsAdmissible ⟨N,α,p,q⟩ := by
    refine ⟨by change 1 ≤ N; omega,two_pos.trans hα,hαN,?_,hq⟩
    change ((N:ℝ)+α)/(N:ℝ) < p
    rwa [add_div, div_self hn.ne']
  exact ordered_unique ho hN hα hp (raw_to_ground ha hu) (raw_to_ground ha hv)
end Slide015
end
end

section
open Real
noncomputable section
namespace Slide015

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

def B (p q d u : ℝ) : ℝ := log (law p q (d*u))-log (law p q u)

theorem law_mono {p q x y : ℝ} (hp : p < 2) (hq : 2 < q) (hx : 0 < x) (hxy : x < y) :
    law p q x < law p q y := by
  unfold law
  exact add_lt_add (rpow_lt_rpow hx.le hxy (sub_pos.mpr hp))
    (rpow_lt_rpow hx.le hxy (sub_pos.mpr (hp.trans hq)))

private theorem ratio_anti (hq : 2 < q) (hd : 0 < d) (hd' : d ≤ 1)
    (hv : 0 < v) (hvu : v ≤ u) : B p q d u ≤ B p q d v := by
  have hpow := sub_nonneg.mpr hq.le
  have hm := rpow_le_rpow hv.le hvu hpow
  unfold B
  rw [log_psi _ _ hd (hv.trans_le hvu),log_psi _ _ hd hv]
  exact add_le_add le_rfl (log_le_log (psi_pos (rpow_nonneg hd.le _)
    (rpow_nonneg (hv.le.trans hvu) _)) (psi_anti (rpow_le_one hd.le hd' hpow)
      (rpow_nonneg hv.le _) hm))

theorem pressure_base {p q D u d : ℝ} (hp : p < 2) (hq : 2 < q) (hD : D < 1)
    (hu : 0 < u) (hd : 0 < d) (hdD : d ≤ D) :
    B p q d u ≤ (2-p)*log D := by
  have hr : 0 ≤ q-2 := sub_nonneg.mpr hq.le
  have hdr := rpow_le_one hd.le (hdD.trans hD.le) hr
  have hu' := rpow_nonneg hu.le (q-2)
  have hh := log_le_log (psi_pos (rpow_nonneg hd.le _) hu') (psi_le_one hdr hu')
  rw [log_one] at hh
  unfold B
  rw [log_psi _ _ hd hu]
  have h := mul_le_mul_of_nonneg_left (log_le_log hd hdD) (sub_nonneg.mpr hp.le)
  linarith

private theorem law_difference {p q b w u : ℝ} (hp : p < 2) (hq : 2 < q)
    (hb : 0 < b) (hbw : b ≤ w) (hwu : w ≤ u) :
    log (law p q u)-log (law p q w) ≤
      (1+(2-p)/(b^(q-2)*(q-2)))*(u^(q-2)-w^(q-2)) := by
  have ha : 0 < q-2 := sub_pos.mpr hq
  have hw := hb.trans_le hbw
  have hu := hw.trans_le hwu
  let X := u^(q-2)
  let Y := w^(q-2)
  let Z := b^(q-2)
  have hX : 0 < X := rpow_pos_of_pos hu _
  have hY : 0 < Y := rpow_pos_of_pos hw _
  have hZ : 0 < Z := rpow_pos_of_pos hb _
  have hyx : Y ≤ X := rpow_le_rpow hw.le hwu ha.le
  have hzy : Z ≤ Y := rpow_le_rpow hb.le hbw ha.le
  have hL : log X-log Y ≤ (X-Y)/Z := calc
    _ = log (X/Y) := (log_div hX.ne' hY.ne').symm
    _ ≤ X/Y-1 := log_le_sub_one_of_pos (div_pos hX hY)
    _ = (X-Y)/Y := by rw [sub_div,div_self hY.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hyx) hZ hzy
  have h1 : (q-2)*log u-(q-2)*log w ≤ (X-Y)/Z := by
    simpa only [X,Y,log_rpow hu,log_rpow hw] using hL
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (sub_nonneg.mpr hp.le) ha.le)
  have hadd := log_upper (show 1 ≤ 1+Y by linarith) (add_le_add_right hyx 1)
  rw [law_log _ _ hu,law_log _ _ hw]
  change (2-p)*log u+log (1+X)-((2-p)*log w+log (1+Y)) ≤
    (1+(2-p)/(Z*(q-2)))*(X-Y)
  have h3 : ((2-p)/(q-2))*((q-2)*log u-(q-2)*log w) =
      (2-p)*log u-(2-p)*log w := by field_simp
  have h4 : (2-p)/(q-2)*((X-Y)/Z) = (2-p)/(Z*(q-2))*(X-Y) := by field_simp
  rw [h3,h4] at h2
  linarith

theorem pressure_gain {p q b c D : ℝ} (hp : p < 2) (hq : 2 < q) (hb : 0 < b)
    (hc : 0 < c) (hD : 0 < D) (hD' : D < 1) :
    ∃ k : ℝ, 0<k ∧ ∀ {d v w u : ℝ}, 0<d → d≤D → 0<v → v≤w → b≤w →
      w≤u → u≤c → k*(log (law p q u)-log (law p q w)) ≤ B p q d v - B p q d u := by
  have he : 0 < q-2 := sub_pos.mpr hq
  have hDr : D^(q-2) < 1 := by
    simpa only [one_rpow] using rpow_lt_rpow hD.le hD' he
  let K := (1-D^(q-2))/(1+c^(q-2))^2
  let M := 1+(2-p)/(b^(q-2)*(q-2))
  have hK : 0<K := div_pos (sub_pos.mpr hDr) (by positivity)
  have hM : 0<M := by
    have h : 0 < (2-p)/(b^(q-2)*(q-2)) := div_pos (sub_pos.mpr hp) (by positivity)
    dsimp [M]
    linarith
  refine ⟨K/M,div_pos hK hM,?_⟩
  intro d v w u hd hdD hv hvw hbw hwu huc
  have hw := hb.trans_le hbw
  have hu := hw.trans_le hwu
  have hdr := rpow_le_rpow hd.le hdD he.le
  have hwu' := rpow_le_rpow hw.le hwu he.le
  have huc' := rpow_le_rpow hu.le huc he.le
  have hwc' := hwu'.trans huc'
  have hwp := rpow_nonneg hw.le (q-2)
  have hup := rpow_nonneg hu.le (q-2)
  have hdp := rpow_nonneg hd.le (q-2)
  have hden : (1+w^(q-2))*(1+u^(q-2)) ≤ (1+c^(q-2))^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hK' : K ≤ (1-d^(q-2))/((1+w^(q-2))*(1+u^(q-2))) :=
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hDr.le) (by positivity) hden).trans
      (div_le_div_of_nonneg_right (sub_le_sub_left hdr _) (by positivity))
  have hgap : K*(u^(q-2)-w^(q-2)) ≤ B p q d w-B p q d u := by
    unfold B
    rw [log_psi _ _ hd hw,log_psi _ _ hd hu,add_sub_add_left_eq_sub]
    refine le_trans ?_ (log_lower (psi_pos hdp hup) (psi_anti (hdr.trans hDr.le) hwp hwu')
      (psi_le_one (hdr.trans hDr.le) hwp))
    rw [psi_diff hwp hup]
    exact mul_le_mul_of_nonneg_right hK' (sub_nonneg.mpr hwu')
  calc
    _ ≤ (K/M)*(M*(u^(q-2)-w^(q-2))) := mul_le_mul_of_nonneg_left
      (law_difference hp hq hb hbw hwu) (div_nonneg hK.le hM.le)
    _ = K*(u^(q-2)-w^(q-2)) := by rw [← mul_assoc,div_mul_cancel₀ K hM.ne']
    _ ≤ B p q d w-B p q d u := hgap
    _ ≤ _ := sub_le_sub_right (ratio_anti hq hd (hdD.trans hD'.le) hv hvw) _


end Slide015
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
open scoped ENNReal NNReal
noncomputable section
namespace Slide016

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

end Slide016
end
end
