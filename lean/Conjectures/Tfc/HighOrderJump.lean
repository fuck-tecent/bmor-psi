import Mathlib
import Conjectures.Tfc.Tf001
import Conjectures.Tfc.Tf004.OriginalInverse
import Conjectures.Tfc.Tf039.P2MassPotentialOrder

/-!
# High-order uniqueness on the jump branch

The radial ordering proof below is by kamyururi, Goldbach Proofs TF-016,
commit 70b2cdab15d25505b2aa266fffb93f8c77f3744a, PR 10205, Apache-2.0.
Source directory: lean/Conjectures/Tfc/Tf016. The four source files are
identified at their respective boundaries. Their proofs are reproduced
here so that the checker can replay them as part of this submission.

Changes by lmhy006: consolidate imports and isolate the source declarations
under HighOrderComparison. The last theorem specializes the ordering
result to the frozen jump problem. It applies on the full admissible
range and hence includes the endpoint of the extra upper bound.
-/

namespace HighOrderComparison

/- From kamyururi, TF-016, AngularProfiles.lean. -/
section
-- AngularDefs

noncomputable section
open MeasureTheory Set Metric
namespace TF016Angular

abbrev X (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev S (N : ℕ) := sphere (0 : X N) 1
def σ (N : ℕ) : Measure (S N) := Measure.toSphere (volume : Measure (X N))

def Expand : Prop :=
  ∀ (N : ℕ) (α : ℝ), 1 ≤ N → 0 < α → α < min 2 (N:ℝ) →
  ∃ c : ℕ → ℝ, 0 < c 0 ∧ (∀ j, 0 ≤ c j) ∧
    ∀ e : X N, ‖e‖ = 1 → ∀ r ∈ Ico (0:ℝ) 1,
      HasSum (fun j => c j * r ^ (2*j))
        (∫ θ : S N, ‖e - r • (θ : X N)‖ ^ (α - (N:ℝ)) ∂σ N)

end TF016Angular
end

-- AngularSphere

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace Pointwise
namespace TF016Angular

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

end TF016Angular
end

-- AngularTangent

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace TF016Angular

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

end TF016Angular
end

-- AngularParts

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace TF016Angular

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

end TF016Angular
end

-- AngularODE

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace TF016Angular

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

end TF016Angular
end

-- AngularExpansion

noncomputable section
namespace TF016Angular
open Filter Topology Set Metric MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ}

lemma F_zero (e : X N) (b : ℝ) : F e b 0 = (σ N).real univ := by
  simp [F,den,integral_const]

lemma G_zero (e : X N) (b : ℝ) : G e b 0 = 0 := by
  simpa [G,den,cosine] using
    (odd_sphere (x:=(0:X N)) (u:=e) (inner_zero_left _) (fun _ => 1))


end TF016Angular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace TF016Angular
variable {N : ℕ} {b r s t : ℝ}

def ramp (n b : ℝ) (f g : ℝ → ℝ) (r : ℝ) :=
  2*(n-b-1)*(g r / f r) - 2*b*r

def depth (n b : ℝ) (f g : ℝ → ℝ) (r : ℝ) :=
  r * ramp n b f g r / (1-r^2)

def pressure (n b r h : ℝ) :=
  (1-r^2)*h*(h+2-n) + 2*r^2*(n-2-2*b)*(b-h)

variable {n : ℝ} {f g : ℝ → ℝ}

lemma depth_link (hr : r ∈ Ico (0:ℝ) 1) :
    (1-r^2) * depth n b f g r = r * ramp n b f g r :=
  mul_div_cancel₀ _ (by nlinarith [hr.1,hr.2] : 1-r^2 ≠ 0)

lemma depth_f (h : AngularLaw n b f g r) (hf : 0 < f r) (hr : r ∈ Ico (0:ℝ) 1) :
    ∃ u, HasDerivAt f u r ∧ r*u = -depth n b f g r*f r := by
  obtain ⟨u,v,hu,_,h₁,_⟩ := h
  refine ⟨u,hu,?_⟩
  have hp : 0 < 1-r^2 := by nlinarith [hr.1,hr.2]
  apply mul_left_cancel₀ hp.ne'
  rw [← mul_assoc _ (-_),
    mul_neg,depth_link hr,ramp]
  field_simp
  linear_combination r*h₁

lemma depth_ramp (h : AngularLaw n b f g r) (hf : 0 < f r) (hr : r ∈ Ico (0:ℝ) 1) :
    ∃ u, HasDerivAt (ramp n b f g) u r ∧ r*u =
      2*b*r*(n-2-2*b) - (n-1)*ramp n b f g r -
      2*r*(n-1-2*b)*depth n b f g r + ramp n b f g r * depth n b f g r := by
  obtain ⟨w,hw,hw'⟩ := depth_f h hf hr
  obtain ⟨u,v,hu,hv,_,h₂⟩ := h
  obtain rfl := hw.unique hu
  have hZ : r*((v*f r-g r*w)/f r^2) =
      2*b*r - (n-1)*(g r/f r) - (r-g r/f r)*depth n b f g r := by
    field_simp
    linear_combination f r*h₂ + (r*f r - g r)*hw'
  refine ⟨_,((hv.div hw hf.ne').const_mul (2*(n-b-1))).sub
    ((hasDerivAt_id' r).const_mul (2*b)),?_⟩
  unfold ramp
  linear_combination 2*(n-b-1)*hZ

lemma depth_law (h : AngularLaw n b f g r) (hf : 0 < f r) (hr : r ∈ Ico (0:ℝ) 1) :
    ∃ u, HasDerivAt (depth n b f g) u r ∧ r*(1-r^2)*u =
      pressure n b r (depth n b f g r) := by
  obtain ⟨u,hu,hu'⟩ := depth_ramp h hf hr
  have hd : HasDerivAt (fun x : ℝ => 1-x^2) (-(2*r)) r := by
    convert ((hasDerivAt_id' r).pow 2).const_sub 1 using 1
    norm_num
  have hp : 0 < 1-r^2 := by nlinarith [hr.1,hr.2]
  let v := ((1*ramp n b f g r+r*u)*(1-r^2)-r*ramp n b f g r*(-(2*r)))/(1-r^2)^2
  have hv : HasDerivAt (depth n b f g) v r := ((hasDerivAt_id' r).mul hu).div hd hp.ne'
  have he : (1-r^2)*v-2*r*depth n b f g r = ramp n b f g r+r*u := by
    unfold v depth
    field_simp
    ring
  refine ⟨_,hv,?_⟩
  unfold pressure
  linear_combination r*he + r*hu' + (n-2-depth n b f g r)*(depth_link
    (n:=n) (b:=b) (f:=f) (g:=g) hr)

end TF016Angular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace TF016Angular
variable {N : ℕ} {b r s t : ℝ}

lemma max_left {x y : ℝ} {f : ℝ → ℝ} (hx : 0 < x) (hy : x ≤ y)
    (hm : IsMaxOn f (Icc 0 y) x) {u : ℝ} (hd : HasDerivAt f u x) : 0 ≤ u := by
  apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds hx).filter_mono nhdsWithin_le_nhds]
    with z hz hz'
  have hl : z < x := hz
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm (a:=z) ⟨hz'.le,hl.le.trans hy⟩))
    (sub_nonpos.mpr hl.le)

structure Flow (n b : ℝ) (h : ℝ → ℝ) : Prop where
  pos : 0 < b
  gap : 2+2*b < n
  zero : h 0 = 0
  law : ∀ r ∈ Ico (0:ℝ) 1, ∃ u, HasDerivAt h u r ∧ r*(1-r^2)*u = pressure n b r (h r)

namespace Flow

variable {n : ℝ} {h : ℝ → ℝ} (H : Flow n b h)

include H

lemma cts (hr : r ∈ Ico (0:ℝ) 1) : ContinuousOn h (Icc 0 r) := by
  intro x hx
  obtain ⟨_,hd,_⟩ := H.law x ⟨hx.1,hx.2.trans_lt hr.2⟩
  exact hd.continuousAt.continuousWithinAt

lemma nonneg (hr : r ∈ Ico (0:ℝ) 1) : 0 ≤ h r := by
  by_contra! hneg
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hr.1) (H.cts hr)
  have hn : h x < 0 := lt_of_le_of_lt (hm (a:=r) ⟨hr.1,le_rfl⟩) hneg
  have hp : 0 < x := hx.1.lt_of_ne (by intro he; rw [← he,H.zero] at hn; exact lt_irrefl _ hn)
  have h1 := hx.2.trans_lt hr.2
  have ht : 0 < 1-x^2 := by nlinarith
  obtain ⟨u,hu,he⟩ := H.law x ⟨hp.le,h1⟩
  have hu' := max_left hp hx.2 hm.neg hu.neg
  have hp' : 0 < pressure n b x (h x) := add_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ht hn)
      (by linarith [H.gap,H.pos]))
      (mul_pos (mul_pos (by positivity) (by linarith [H.gap])) (by linarith [H.pos]))
  rw [← he] at hp'
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (mul_pos hp ht).le
    (neg_nonneg.mp hu'))) hp'

lemma bound (hr : r ∈ Ico (0:ℝ) 1) : h r < b := by
  by_contra! hge
  have hc := H.cts hr
  have h₀ : h 0 < b := by rw [H.zero]; exact H.pos
  have hs : IsCompact (Icc 0 r ∩ h ⁻¹' {b}) := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hr.1 hc (show b ∈ Icc (h 0) (h r) from ⟨h₀.le,hge⟩)
  obtain ⟨x,hx⟩ := hs.exists_isLeast ⟨z,hz,he⟩
  obtain ⟨⟨hxl,hxr⟩,hx'⟩ := hx.1
  change h x = b at hx'
  have hp : 0 < x := hxl.lt_of_ne (by intro hh; rw [← hh] at hx'; exact h₀.ne hx')
  have h1 := hxr.trans_lt hr.2
  have hm : IsMaxOn h (Icc 0 x) x := by
    intro y hy
    change h y ≤ h x
    rw [hx']
    by_contra! h
    have hxy : y < x := hy.2.lt_of_ne (by intro h'; rw [h',hx'] at h; exact lt_irrefl _ h)
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc hy.1 (H.cts ⟨hy.1,hxy.trans h1⟩)
      (show b ∈ Icc _ _ from ⟨h₀.le,h.le⟩)
    have hgz : x ≤ z := hx.2 ⟨⟨hz.1,hz.2.trans (hxy.le.trans hxr)⟩,he⟩
    exact (not_le.mpr hxy) (hgz.trans hz.2)
  obtain ⟨u,hu,he⟩ := H.law x ⟨hp.le,h1⟩
  have ht : 0 < 1-x^2 := by nlinarith
  have hu' := max_left hp le_rfl hm hu
  have hP : pressure n b x (h x) < 0 := by
    rw [hx',pressure,sub_self,mul_zero,add_zero]
    exact mul_neg_of_pos_of_neg (mul_pos ht H.pos) (by linarith [H.gap,H.pos])
  rw [← he] at hP
  exact (not_lt.mpr (mul_nonneg (mul_pos hp ht).le hu')) hP

end Flow
end TF016Angular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace TF016Angular
variable {N : ℕ} {b r s t : ℝ}

variable {n : ℝ} {h : ℝ → ℝ}

lemma pressure_comp {x y u v : ℝ} (hb : b < (n-2)/2)
    (hx : 0 ≤ x) (hy : y < 1) (hxy : x < y)
    (hu : u < b) (hv : v ≤ u) (hp : pressure n b x u = 0) :
    0 < pressure n b y v := by
  have hy0 := hx.trans_lt hxy
  have ht : 0 < 1-x^2 := by nlinarith
  have ht' : 0 < 1-y^2 := by nlinarith
  have hD : 0 < n-2-2*b := by linarith
  have hh : 0 < pressure n b y u := by
    have he : (1-x^2)*pressure n b y u - (1-y^2)*pressure n b x u =
        2*(y^2-x^2)*(n-2-2*b)*(b-u) := by unfold pressure; ring
    rw [hp,mul_zero,sub_zero] at he
    exact pos_of_mul_pos_right (he.trans_gt (mul_pos
      (mul_pos (mul_pos (by norm_num) (by nlinarith)) hD) (sub_pos.mpr hu))) ht.le
  have he : pressure n b y v - pressure n b y u =
      (u-v)*((1-y^2)*(n-2-u-v)+2*y^2*(n-2-2*b)) := by unfold pressure; ring
  exact hh.trans_le (sub_nonneg.mp (he.symm ▸
    mul_nonneg (sub_nonneg.mpr hv) (add_nonneg
      (mul_nonneg ht'.le (by linarith)) (mul_nonneg (by positivity) hD.le))))

lemma Flow.mono (H : Flow n b h) : MonotoneOn h (Ico 0 1) := by
  intro s hs t ht hst
  by_contra! hbad
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1) (H.cts ht)
  have hxt : h t < h x := hbad.trans_le (hm ⟨hs.1,hst⟩)
  have hx₀ : 0 < x := hx.1.lt_of_ne (fun he => by
    rw [← he,H.zero] at hxt
    exact (not_lt.mpr (H.nonneg ht)) hxt)
  have hxt' : x < t := hx.2.lt_of_ne (fun he => hxt.ne (congrArg h he.symm))
  have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hx.1,hxt'.trans ht.2⟩
  obtain ⟨u,hu,he⟩ := H.law x hx'
  have hmax := hm.isLocalMax (Icc_mem_nhds hx₀ hxt')
  rw [hmax.hasDerivAt_eq_zero hu,mul_zero] at he
  have hd (y : ℝ) (hy : y ∈ Ioo x t) : HasDerivAt h (deriv h y) y := by
    obtain ⟨v,hv,_⟩ := H.law y ⟨hx.1.trans hy.1.le,hy.2.trans ht.2⟩
    rw [hv.deriv]
    exact hv
  obtain ⟨y,hy,he'⟩ := exists_hasDerivAt_eq_slope h (deriv h) hxt'
    ((H.cts ht).mono (Icc_subset_Icc hx.1 le_rfl)) hd
  have hy' : y ∈ Ico (0:ℝ) 1 := ⟨hx.1.trans hy.1.le,hy.2.trans ht.2⟩
  have hp := pressure_comp (by linarith [H.gap] : b < (n-2)/2) hx.1 hy'.2 hy.1
    (H.bound hx') (hm ⟨hy'.1,hy.2.le⟩) he.symm
  obtain ⟨v,hv,hv'⟩ := H.law y hy'
  rw [← hv.deriv,he'] at hv'
  rw [← hv'] at hp
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hy'.1 (by nlinarith [hy'.1,hy'.2]))
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxt.le) (sub_nonneg.mpr hx.2)))) hp

end TF016Angular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace TF016Angular
variable {N : ℕ} {b r s t : ℝ}

variable {e : X N}

def tilt (e : X N) (b : ℝ) (z : ℝ) :=
  Real.log (F e b (Real.exp (-z))) - b*z

def arch (e : X N) (b : ℝ) (z : ℝ) :=
  if 0 < z then tilt e b z else sSup (tilt e b '' Ioi 0)

lemma F_pos (hN : 1 ≤ N) (he : ‖e‖ = 1) (b : ℝ) (hr : r ∈ Ico (0:ℝ) 1) :
    0 < F e b r := by
  have hr' : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  let f (θ : S N) := den r (cosine e θ)^(-b)
  have hp (θ : S N) : 0 < f θ := Real.rpow_pos_of_pos (den_pos he hr' θ) _
  have hi := integrable_sphere (power_cont he hr' (-b))
  change 0 < ∫ θ, f θ ∂σ N
  rw [integral_pos_iff_support_of_nonneg (show 0 ≤ f from fun θ => (hp θ).le) hi]
  rw [show Function.support f = univ from eq_univ_of_forall (fun θ => (hp θ).ne')]
  exact ENNReal.toReal_pos_iff.mp (sphere_mass hN) |>.1

lemma flow (hN : 1 ≤ N) (he : ‖e‖ = 1) (hb : 0 < b) (hg : 2+2*b < (N:ℝ)) :
    Flow N b (depth N b (F e b) (G e b)) := by
  refine ⟨hb,hg,by simp [depth],?_⟩
  intro r hr
  exact depth_law (actual_system he (by rw [abs_of_nonneg hr.1]; exact hr.2) b)
    (F_pos hN he b hr) hr

lemma Flow.strict {n : ℝ} {h : ℝ → ℝ} (H : Flow n b h)
    (hr : r ∈ Ioo (0:ℝ) 1) : 0 < h r := by
  have hr' : r ∈ Ico (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  apply (H.nonneg hr').lt_of_ne
  intro hz
  have hm : IsMinOn h (Ico 0 1) r := fun x hx => hz.symm.le.trans (H.nonneg hx)
  obtain ⟨u,hu,hu'⟩ := H.law r hr'
  rw [(hm.isLocalMin (Ico_mem_nhds hr.1 hr.2)).hasDerivAt_eq_zero hu,mul_zero,← hz,
    pressure,mul_zero,zero_mul,zero_add,sub_zero] at hu'
  exact (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr.1))
    (by linarith [H.gap] : 0 < n-2-2*b)) H.pos).ne hu'

lemma exp_small (hr : 0 < r) : Real.exp (-r) ∈ Ico (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr)⟩

lemma tilt_deriv (hN : 1 ≤ N) (he : ‖e‖ = 1) (b : ℝ) (hr : 0 < r) :
    HasDerivAt (tilt e b) (depth N b (F e b) (G e b) (Real.exp (-r)) - b) r := by
  have h := exp_small hr
  have hf := F_pos hN he b h
  obtain ⟨u,hu,hu'⟩ := depth_f
    (actual_system he (by rw [abs_of_nonneg h.1]; exact h.2) b) hf h
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-r) * (-1)) r :=
    (hasDerivAt_id' r).neg.exp
  have hh : HasDerivAt (F e b) u ((fun t : ℝ => Real.exp (-t)) r) := hu
  have hcomp : HasDerivAt (fun t : ℝ => F e b (Real.exp (-t))) (u*(Real.exp (-r) * (-1))) r :=
    HasDerivAt.comp r (h:=fun t : ℝ => Real.exp (-t)) (h₂:=F e b) (h₂':=u) hh hd
  have hz := (hcomp.log hf.ne').sub ((hasDerivAt_id' r).const_mul b)
  convert hz using 1 <;> try rfl
  field_simp
  linear_combination hu'

lemma tilt_anti (hN : 1 ≤ N) (he : ‖e‖ = 1) (hb : 0 < b) (hg : 2+2*b < (N:ℝ)) :
    StrictAntiOn (tilt e b) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun r hr => (tilt_deriv hN he b hr).continuousAt.continuousWithinAt
  intro r hr
  have hr' : 0 < r := interior_subset hr
  rw [(tilt_deriv hN he b hr').deriv]
  exact sub_neg.mpr ((flow hN he hb hg).bound (exp_small hr'))

lemma tilt_bdd (hN : 1 ≤ N) (he : ‖e‖ = 1) (hb : 0 < b) (hg : 2+2*b < (N:ℝ)) :
    BddAbove (tilt e b '' Ioi 0) := by
  have hm : AntitoneOn (F e b) (Ico 0 1) := by
    have hd (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) := depth_f
      (actual_system he (by rw [abs_of_nonneg hx.1]; exact hx.2) b) (F_pos hN he b hx) hx
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    · intro r hr
      obtain ⟨u,hu,_⟩ := hd r hr
      exact hu.continuousAt.continuousWithinAt
    · intro r hr
      obtain ⟨u,hu,_⟩ := hd r (interior_subset hr)
      exact hu.differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ico] at hr
      have hr' : r ∈ Ico (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
      obtain ⟨u,hu,heq⟩ := hd r hr'
      rw [hu.deriv]
      apply nonpos_of_mul_nonpos_right _ hr.1
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ((flow hN he hb hg).nonneg hr')) (F_pos hN he b hr').le
  refine ⟨Real.log (F e b 0),?_⟩
  rintro _ ⟨r,hr,rfl⟩
  have h := exp_small hr
  exact (sub_le_self _ (mul_nonneg hb.le (mem_Ioi.mp hr).le)).trans
    (Real.log_le_log (F_pos hN he b h) (hm ⟨le_rfl,zero_lt_one⟩ h h.1))

lemma arch_deriv (hN : 1 ≤ N) (he : ‖e‖ = 1) (b : ℝ) (hr : 0 < r) :
    HasDerivAt (arch e b) (depth N b (F e b) (G e b) (Real.exp (-r)) - b) r :=
  (tilt_deriv hN he b hr).congr_of_eventuallyEq ((eventually_gt_nhds hr).mono
    (fun _ hz => by rw [arch,ite_eq_left hz]))

lemma arch_cts (hN : 1 ≤ N) (he : ‖e‖ = 1) (hb : 0 < b) (hg : 2+2*b < (N:ℝ)) :
    ContinuousOn (arch e b) (Ici 0) := by
  intro r hr
  rcases (mem_Ici.mp hr).eq_or_lt with h|h
  · subst r
    apply continuousWithinAt_Ioi_iff_Ici.mp
    have ht := (tilt_anti hN he hb hg).antitoneOn.tendsto_nhdsGT (tilt_bdd hN he hb hg)
    unfold ContinuousWithinAt
    rw [arch,ite_eq_right (lt_irrefl _)]
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [arch,ite_eq_left (mem_Ioi.mp hx)]
  · exact (arch_deriv hN he b h).continuousAt.continuousWithinAt

end TF016Angular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace TF016Angular
variable {N : ℕ} {b r s t : ℝ}

variable {e : X N}

def wing (e : X N) (b x : ℝ) := Real.exp (arch e b |x| - b*x)

lemma wing_pos (e : X N) (b x : ℝ) : 0 < wing e b x := Real.exp_pos _

lemma wing_cts (hN : 1 ≤ N) (he : ‖e‖ = 1) (hb : 0 < b) (hg : 2+2*b < (N:ℝ)) :
    Continuous (wing e b) := by
  have hc : Continuous (fun x : ℝ => arch e b |x|) :=
    (arch_cts hN he hb hg).comp_continuous continuous_abs fun x => abs_nonneg x
  exact (hc.sub (continuous_const.mul continuous_id)).rexp

lemma wing_left (hN : 1 ≤ N) (he : ‖e‖ = 1) (b : ℝ) (hr : r < 0) :
    wing e b r = F e b (Real.exp r) := by
  rw [wing,abs_of_neg hr,arch,ite_eq_left (neg_pos.mpr hr),tilt,neg_neg]
  rw [show Real.log (F e b (Real.exp r))-b*(-r)-b*r = Real.log (F e b (Real.exp r)) by ring]
  exact Real.exp_log (F_pos hN he b ⟨(Real.exp_pos _).le,Real.exp_lt_one_iff.mpr hr⟩)

lemma wing_right (hN : 1 ≤ N) (he : ‖e‖ = 1) (b : ℝ) (hr : 0 < r) :
    wing e b r = Real.exp (-(2*b)*r) * F e b (Real.exp (-r)) := by
  rw [wing,abs_of_pos hr,arch,ite_eq_left hr,tilt,show
    Real.log (F e b (Real.exp (-r)))-b*r-b*r = -(2*b)*r+Real.log (F e b (Real.exp (-r))) by ring,
    Real.exp_add,Real.exp_log (F_pos hN he b (exp_small hr))]

lemma arch_concave (hN : 1 ≤ N) (he : ‖e‖ = 1) (hb : 0 < b) (hg : 2+2*b < (N:ℝ)) :
    ConcaveOn ℝ (Ici 0) (arch e b) ∧ AntitoneOn (arch e b) (Ici 0) := by
  have hf := flow hN he hb hg
  have hd : DifferentiableOn ℝ (arch e b) (interior (Ici 0)) := by
    rw [interior_Ici]
    exact fun _ hr => (arch_deriv hN he b hr).differentiableAt.differentiableWithinAt
  constructor
  · apply AntitoneOn.concaveOn_of_deriv (convex_Ici _) (arch_cts hN he hb hg) hd
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [(arch_deriv hN he b hx).deriv,(arch_deriv hN he b hy).deriv]
    exact sub_le_sub (hf.mono (exp_small hy) (exp_small hx)
      (Real.exp_le_exp.mpr (neg_le_neg hxy))) le_rfl
  · apply antitoneOn_of_deriv_nonpos (convex_Ici _) (arch_cts hN he hb hg) hd
    rw [interior_Ici]
    intro x hx
    rw [(arch_deriv hN he b hx).deriv]
    exact sub_nonpos.mpr (hf.bound (exp_small hx)).le

lemma wing_concave (hN : 1 ≤ N) (he : ‖e‖ = 1) (hb : 0 < b) (hg : 2+2*b < (N:ℝ)) :
    ConcaveOn ℝ univ (fun x => Real.log (wing e b x)) := by
  obtain ⟨hc,ha⟩ := arch_concave hN he hb hg
  have hn : ConvexOn ℝ univ (fun x : ℝ => |x|) := convexOn_norm convex_univ
  have hi : (fun x : ℝ => |x|) '' univ = Ici 0 := by
    ext x
    constructor
    · rintro ⟨y,_,rfl⟩
      exact abs_nonneg y
    · intro h
      exact ⟨x,mem_univ _,abs_of_nonneg h⟩
  rw [← hi] at hc ha
  have h := (hc.comp_convexOn hn ha).sub ((convexOn_id (β:=ℝ) convex_univ).smul hb.le)
  simp only [wing,Real.log_exp]
  exact h

end TF016Angular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace TF016Angular
variable {N : ℕ} {b r s t : ℝ}

variable {e : X N}

def wingSlope (e : X N) (b x : ℝ) :=
  if x < 0 then -depth N b (F e b) (G e b) (Real.exp x)
  else depth N b (F e b) (G e b) (Real.exp (-x)) - 2*b

lemma wingSlope_cts (hN : 1 ≤ N) (he : ‖e‖ = 1) (hb : 0 < b) (hg : 2+2*b < (N:ℝ))
    {x : ℝ} (hx : x ≠ 0) : ContinuousAt (wingSlope e b) x := by
  have hc (r : ℝ) (hr : r ∈ Ico (0:ℝ) 1) : ContinuousAt
      (depth N b (F e b) (G e b)) r := by
    obtain ⟨_,hd,_⟩ := (flow hN he hb hg).law r hr
    exact hd.continuousAt
  rcases hx.lt_or_gt with h|h
  · have hv : ContinuousAt (fun x => -depth N b (F e b) (G e b) (Real.exp x)) x :=
      ((hc _ ⟨(Real.exp_pos _).le,Real.exp_lt_one_iff.mpr h⟩).comp
        (Real.continuous_exp.continuousAt (x:=x))).neg
    apply hv.congr
    filter_upwards [eventually_lt_nhds h] with z hz
    rw [wingSlope,ite_eq_left hz]
  · have hi : Tendsto (fun z : ℝ => Real.exp (-z)) (𝓝 x) (𝓝 (Real.exp (-x))) :=
      (Real.continuous_exp.comp continuous_neg).continuousAt
    have hv : ContinuousAt (fun x => depth N b (F e b) (G e b) (Real.exp (-x)) - 2*b) x :=
      ((hc _ (exp_small h)).tendsto.comp hi).sub_const _
    apply hv.congr
    filter_upwards [eventually_gt_nhds h] with z hz
    rw [wingSlope,ite_eq_right (not_lt.mpr hz.le)]

lemma wingSlope_bounds (hN : 1 ≤ N) (he : ‖e‖ = 1) (hb : 0 < b) (hg : 2+2*b < (N:ℝ))
    {x : ℝ} (hx : x ≠ 0) : -(2*b) < wingSlope e b x ∧ wingSlope e b x < 0 := by
  have hf := flow hN he hb hg
  rw [wingSlope]
  rcases hx.lt_or_gt with h|h
  · rw [ite_eq_left h]
    have hx : Real.exp x ∈ Ioo (0:ℝ) 1 :=
      ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr h⟩
    exact ⟨neg_lt_neg ((hf.bound ⟨hx.1.le,hx.2⟩).trans (by linarith)),neg_neg_of_pos (hf.strict hx)⟩
  · rw [ite_eq_right (not_lt.mpr h.le)]
    have hx := exp_small h
    constructor <;> linarith [hf.bound hx,hf.strict ⟨Real.exp_pos _,hx.2⟩]

lemma wing_deriv (hN : 1 ≤ N) (he : ‖e‖ = 1) (b : ℝ)
    {x : ℝ} (hx : x ≠ 0) : HasDerivAt (wing e b) (wing e b x * wingSlope e b x) x := by
  have hd : HasDerivAt (fun z : ℝ => arch e b |z|-b*z) (wingSlope e b x) x := by
    rcases hx.lt_or_gt with h|h
    · have hr := arch_deriv hN he b (neg_pos.mpr h)
      have hc := HasDerivAt.comp x (h:=fun z : ℝ => -z) (h₂:=arch e b) hr (hasDerivAt_id' x).neg
      have hi := hc.sub ((hasDerivAt_id' x).const_mul b)
      simp only [neg_neg] at hi
      rw [wingSlope,ite_eq_left h]
      rw [show -depth N b (F e b) (G e b) (Real.exp x) =
        (depth N b (F e b) (G e b) (Real.exp x)-b)*(-1)-b*1 by ring]
      apply hi.congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds h] with z hz
      simp only [abs_of_neg hz,Pi.sub_apply,Function.comp_apply]
    · have hi := (arch_deriv hN he b h).sub ((hasDerivAt_id' x).const_mul b)
      rw [wingSlope,ite_eq_right (not_lt.mpr h.le),
        show ∀ a : ℝ, a-2*b = a-b-b*1 by intro; ring]
      apply hi.congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds h] with z hz
      simp only [abs_of_pos hz,Pi.sub_apply]
  exact hd.exp

lemma wing_bot (hN : 1 ≤ N) (he : ‖e‖ = 1) (b : ℝ) :
    Tendsto (wing e b) atBot (𝓝 ((σ N).real univ)) ∧
    Tendsto (wingSlope e b) atBot (𝓝 0) := by
  have hr : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  have h := actual_system he (by norm_num : |(0:ℝ)| < 1) b
  obtain ⟨_,hu,_⟩ := depth_f h (F_pos hN he b hr) hr
  obtain ⟨_,hv,_⟩ := depth_law h (F_pos hN he b hr) hr
  constructor
  · have ht := hu.continuousAt.tendsto.comp Real.tendsto_exp_atBot
    rw [F_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    exact (wing_left hN he b hx).symm
  · have ht := (hv.continuousAt.tendsto.comp Real.tendsto_exp_atBot).neg
    rw [show depth N b (F e b) (G e b) 0 = 0 by simp [depth],neg_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    rw [wingSlope,ite_eq_left hx]
    rfl

end TF016Angular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace TF016Angular
variable {N : ℕ} {b r s t : ℝ}

structure Blade (W : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < W x
  cts : Continuous W
  dif : ∀ x, x ≠ 0 → HasDerivAt W (deriv W x) x
  dc : ∀ x, x ≠ 0 → ContinuousAt (deriv W) x
  neg : ∀ x, x ≠ 0 → deriv W x < 0
  bot : Tendsto (deriv W) atBot (𝓝 0)
  conc : ConcaveOn ℝ univ (fun x => Real.log (W x))
  size : ∃ M : ℝ, 0 < M ∧ (∀ x, W x ≤ M) ∧ LipschitzWith (Real.nnabs M) W

lemma patch_lip {W : ℝ → ℝ} {M : ℝ} (hc : Continuous W) (hm : 0 ≤ M)
    (hd : ∀ x, x ≠ 0 → HasDerivAt W (deriv W x) x ∧ -M ≤ deriv W x ∧ deriv W x ≤ 0) :
    LipschitzWith (Real.nnabs M) W := by
  have hi (x y : ℝ) (h : x ≤ y) (h' : y ≤ 0 ∨ 0 ≤ x) :
      0 ≤ W x-W y ∧ W x-W y ≤ M*(y-x) := by
    rcases h.eq_or_lt with h|h
    · subst y; simp
    have hr (t : ℝ) (ht : t ∈ Ioo x y) :=
      hd t (by rcases h' with hl|hl; exact (ht.2.trans_le hl).ne; exact (hl.trans_lt ht.1).ne')
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope W (deriv W) h hc.continuousOn
      (fun t ht => (hr t ht).1)
    obtain ⟨hl,hu⟩ := (hr t ht).2
    rw [he,le_div_iff₀ (sub_pos.mpr h)] at hl
    rw [he,div_le_iff₀ (sub_pos.mpr h)] at hu
    constructor <;> linarith
  have hj (x y : ℝ) (h : x ≤ y) : dist (W x) (W y) ≤ (Real.nnabs M : ℝ) * dist x y := by
    have hp : 0 ≤ W x-W y ∧ W x-W y ≤ M*(y-x) := by
      by_cases hz : y ≤ 0 ∨ 0 ≤ x
      · exact hi x y h hz
      push Not at hz
      have hl := hi x 0 hz.2.le (.inl le_rfl)
      have hr := hi 0 y hz.1.le (.inr le_rfl)
      constructor <;> linarith [hl.1,hl.2,hr.1,hr.2]
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg hp.1,abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub,Real.coe_nnabs,abs_of_nonneg hm]
    exact hp.2
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rcases le_total x y with h|h
  · exact hj x y h
  · rw [dist_comm (W x),dist_comm x]
    exact hj y x h

theorem blade {e : X N} (hN : 1 ≤ N) (he : ‖e‖ = 1) (hb : 0 < b)
    (hg : 2+2*b < (N:ℝ)) : Blade (wing e b) := by
  let W := wing e b
  have hc : Continuous W := wing_cts hN he hb hg
  have hd (x : ℝ) (hx : x ≠ 0) : deriv W x = W x * wingSlope e b x :=
    (wing_deriv hN he b hx).deriv
  have hn (x : ℝ) (hx : x ≠ 0) : deriv W x < 0 := by
    rw [hd x hx]
    exact mul_neg_of_pos_of_neg (wing_pos e b x) (wingSlope_bounds hN he hb hg hx).2
  obtain ⟨hbot,hlim⟩ := wing_bot hN he b
  refine ⟨wing_pos _ _,hc,fun x hx => (wing_deriv hN he b hx).differentiableAt.hasDerivAt,?_,hn,?_,
    wing_concave hN he hb hg,?_⟩
  · intro x hx
    apply (hc.continuousAt.mul (wingSlope_cts hN he hb hg hx)).congr
    filter_upwards [eventually_ne_nhds hx] with z hz
    exact (hd z hz).symm
  · have ht := hbot.mul hlim
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with z hz
    exact (hd z hz.ne).symm
  · have ha : Antitone W := by
      apply AntitoneOn.Iic_union_Ici (a:=0)
      · apply StrictAntiOn.antitoneOn
        apply strictAntiOn_of_deriv_neg (convex_Iic _) hc.continuousOn
        rw [interior_Iic]
        exact fun x hx => hn x (mem_Iio.mp hx).ne
      · apply StrictAntiOn.antitoneOn
        apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
        rw [interior_Ici]
        exact fun x hx => hn x (mem_Ioi.mp hx).ne'
    let C := (σ N).real univ
    have hp : 0 < C := sphere_mass hN
    have hm (x : ℝ) : W x ≤ C := ge_of_tendsto hbot ((eventually_le_atBot x).mono (fun _ h => ha h))
    have hm' : 0 < C + 2*b*C := by positivity
    refine ⟨C+2*b*C,hm',fun x => (hm x).trans (le_add_of_nonneg_right (by positivity)),?_⟩
    refine patch_lip hc hm'.le fun x hx => ⟨(wing_deriv hN he b hx).differentiableAt.hasDerivAt,?_,(hn x hx).le⟩
    rw [hd x hx]
    have hw : 0 < W x := wing_pos _ _ _
    nlinarith only [hp,mul_le_mul_of_nonneg_left (hm x) hb.le,
      mul_lt_mul_of_pos_left (wingSlope_bounds hN he hb hg hx).1 hw]

end TF016Angular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace TF016Angular
variable {N : ℕ} {b r s t : ℝ}

namespace Blade
variable {W : ℝ → ℝ} (H : Blade W)

include H

lemma tp {x y s t : ℝ} (hxy : x < y) (hst : s ≤ t) :
    W (x-t)*W (y-s) ≤ W (x-s)*W (y-t) := by
  have hd : 0 < (y-x)+(t-s) := by linarith
  let a := (y-x)/((y-x)+(t-s))
  let b := (t-s)/((y-x)+(t-s))
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxy.le) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hst) hd.le
  have he : a+b = 1 := by unfold a b; rw [← add_div,div_self hd.ne']
  have hi := H.conc.2 (mem_univ (x-t)) (mem_univ (y-s)) ha hb he
  have hj := H.conc.2 (mem_univ (x-t)) (mem_univ (y-s)) hb ha (by rw [add_comm];exact he)
  simp only [smul_eq_mul] at hi hj
  rw [show a*(x-t)+b*(y-s)=x-s by unfold a b;field_simp;ring] at hi
  rw [show b*(x-t)+a*(y-s)=y-t by unfold a b;field_simp;ring] at hj
  rw [← Real.log_le_log_iff (mul_pos (H.pos _) (H.pos _)) (mul_pos (H.pos _) (H.pos _)),
    Real.log_mul (H.pos _).ne' (H.pos _).ne',Real.log_mul (H.pos _).ne' (H.pos _).ne']
  linear_combination hi + hj - (Real.log (W (x-t))+Real.log (W (y-s)))*he

lemma preserve {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z h : Ω → ℝ} {S : Set Ω} (hs : ∀ᵐ t ∂μ, t ∈ S)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, 0 < h s → h t < 0 → z s ≤ z t)
    {x y : ℝ} (hxy : x < y)
    (hi : Integrable (fun t => W (x-z t)*h t) μ)
    (hj : Integrable (fun t => W (y-z t)*h t) μ)
    (hx : (∫ t, W (x-z t)*h t ∂μ) < 0) :
    (∫ t, W (y-z t)*h t ∂μ) ≤ 0 := by
  by_cases hpos : ∃ t ∈ S, 0 < h t
  case neg =>
    push Not at hpos
    exact integral_nonpos_of_ae (hs.mono fun t ht =>
      mul_nonpos_of_nonneg_of_nonpos (H.pos _).le (hpos t ht))
  have hneg : ∃ t ∈ S, h t < 0 := by
    by_contra! h
    exact (not_lt.mpr (integral_nonneg_of_ae (hs.mono fun t ht =>
      mul_nonneg (H.pos _).le (h t ht)))) hx
  let Q := fun t => W (y-z t) / W (x-z t)
  let A := Q '' {t | t ∈ S ∧ 0 < h t}
  have hQ (s : Ω) (hs' : s ∈ S) (hs'' : h s < 0) : Q s ∈ upperBounds A := by
    rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
    unfold Q
    rw [div_le_div_iff₀ (H.pos _) (H.pos _),mul_comm,mul_comm (W (y-z s))]
    exact H.tp hxy (hsep t ht s hs' ht' hs'')
  obtain ⟨p,hp,hp'⟩ := hpos
  obtain ⟨n,hn,hn'⟩ := hneg
  have hmem : Q p ∈ A := ⟨p,⟨hp,hp'⟩,rfl⟩
  have hbb : BddAbove A := ⟨_,hQ n hn hn'⟩
  have hsup : 0 < sSup A := lt_of_lt_of_le (div_pos (H.pos _) (H.pos _)) (le_csSup hbb hmem)
  refine le_trans (integral_mono_ae hj (hi.const_mul (sSup A)) ?_) ?_
  · filter_upwards [hs] with t ht
    change W (y-z t)*h t ≤ sSup A*(W (x-z t)*h t)
    rw [← mul_assoc]
    rcases lt_trichotomy 0 (h t) with hp|hp|hp
    · have ht' : Q t ∈ A := ⟨t,⟨ht,hp⟩,rfl⟩
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (H.pos _)).mp (le_csSup hbb ht')) hp.le
    · rw [← hp,mul_zero,mul_zero]
    · have ht' : sSup A ≤ Q t := csSup_le ⟨_,hmem⟩ (hQ t ht hp)
      exact mul_le_mul_of_nonpos_right ((le_div_iff₀ (H.pos _)).mp ht') hp.le
  · rw [integral_const_mul]
    exact (mul_neg_of_pos_of_neg hsup hx).le

end Blade
end TF016Angular
end
end

/- From kamyururi, TF-016, OrderedProfiles.lean. -/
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

section
open MeasureTheory Filter Set Topology TfcTf000
noncomputable section
namespace Slide016
theorem law_mono {p q t u : ℝ} (hp : 2 ≤ p) (hq : p < q) (ht : 0 < t)
    (hfloor : floorU p q ≤ t) (htu : t < u) :
    t^(2-p)+t^(q-p) < u^(2-p)+u^(q-p) := by
  rcases hp.eq_or_lt with h|h
  · exact OriginalPositiveInverse.boundary_strictMonoOn_le_two (le_of_eq h.symm) hq
      ht.le (ht.trans htu).le htu
  · rw [floorU,ite_eq_right h.ne'] at hfloor
    exact Endpoint.boundary_strictMonoOn_jump_branch h hq hfloor (hfloor.trans htu.le) htu

end Slide016
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace Slide016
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

end Slide016
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace Slide016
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
end Slide016
end
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace Slide016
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
end Slide016
end
end

section
open TfcTf000
namespace Slide016
def SingleOrder (U G : ℝ → ℝ) : Prop := ∀ x y : ℝ, 0 < x → x < y → G x < U x → G y ≤ U y
def OrderLaw : Prop :=
  ∀ {a : Parameters} {R S : ℝ} {U G V W : ℝ → ℝ},
    a.IsAdmissible → 3 ≤ a.N → 2 < a.alpha → 2 ≤ a.p →
      Occupied a R U V → Occupied a S G W → SingleOrder U G ∨ SingleOrder G U
end Slide016
end

section
open MeasureTheory Filter Set Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
noncomputable section
namespace Slide016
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
end Slide016
end
end

section
open Real
noncomputable section
namespace Slide016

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

end Slide016
end
end

/- From kamyururi, TF-016, ScaledRows.lean. -/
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

/- From kamyururi, TF-016, Sliding.lean. -/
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
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular
open scoped ENNReal RealInnerProductSpace
namespace Slide016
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

end Slide016
end
end

end HighOrderComparison

theorem Conjectures.Tfc.HighOrderJump : (by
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
    ∀ (N : ℕ) (α p q : ℝ), 3 ≤ N → 2 < α → α < (N : ℝ) → 2 < p →
      2 * (N : ℝ) * p / ((N : ℝ) + α) < q →
      let X := EuclideanSpace ℝ (Fin N);
      let n := (N:ℝ);
      let k := Real.Gamma ((n - α) / 2) / (Real.pi ^ (n / 2) * (2:ℝ)^α * Real.Gamma (α / 2));
      let ker : X → ℝ := fun x => if x = 0 then 0 else k*‖x‖^(α-n);
      let ball := Metric.ball (0:X) 1;
      let vol := (MeasureTheory.volume : MeasureTheory.Measure X).real ball;
      let u : X → ℝ := ball.indicator (fun _ => 1);
      let D := ∫ x : X, (∫ y : X, ker (x-y) * |u y|^p) * |u x|^p;
      let R := α/(n+α)*vol*(2*p*n*vol/((n+α)*D))^(n/α);
      let B := |2*p*n/α*R|;
      let r := α/n;
      let a := (1-r)⁻¹*(2/p-1);
      let c := 2*n*p/(n+α);
      let t := p*(2-r);
      let s := (1/r+(2-r)/r)/2;
      let ρ := ((t-p)-(p-t/s))/2;
      let I := ∫ y : X, ‖ball.indicator ker y‖^(Real.conjExponent s);
      let L := (max 1 ((I+B+k*B)^ρ⁻¹))^p;
      let d := min ((t-c)/2) (min (ρ/2) (p*(1-r)*(a*(a-1))/(L^(1-r))^(1-a)));
      q ≤ t-d → target N α p q) := by
  intro target N α p q hN hα hαN hp hq
  exact fun _ => HighOrderComparison.Slide016.full_order HighOrderComparison.Slide016.orderLaw N α p q hN hα hαN hp.le hq
