import Mathlib

/- Follows the verified high-order sliding argument from Conjectures.Tfc.Tf016
   (Goldbach Proofs, Apache-2.0, commit 70b2cdab1), packaged for HighOrderContinuous. -/

section
-- AngularDefs

noncomputable section
open MeasureTheory Set Metric
namespace HOContAngular

abbrev X (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev S (N : ℕ) := sphere (0 : X N) 1
def σ (N : ℕ) : Measure (S N) := Measure.toSphere (volume : Measure (X N))

def Expand : Prop :=
  ∀ (N : ℕ) (α : ℝ), 1 ≤ N → 0 < α → α < min 2 (N:ℝ) →
  ∃ c : ℕ → ℝ, 0 < c 0 ∧ (∀ j, 0 ≤ c j) ∧
    ∀ e : X N, ‖e‖ = 1 → ∀ r ∈ Ico (0:ℝ) 1,
      HasSum (fun j => c j * r ^ (2*j))
        (∫ θ : S N, ‖e - r • (θ : X N)‖ ^ (α - (N:ℝ)) ∂σ N)

end HOContAngular
end

-- AngularSphere

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace Pointwise
namespace HOContAngular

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

end HOContAngular
end

-- AngularTangent

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace HOContAngular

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

end HOContAngular
end

-- AngularParts

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace HOContAngular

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

end HOContAngular
end

-- AngularODE

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace HOContAngular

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

end HOContAngular
end

-- AngularExpansion

noncomputable section
namespace HOContAngular
open Filter Topology Set Metric MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ}

lemma F_zero (e : X N) (b : ℝ) : F e b 0 = (σ N).real univ := by
  simp [F,den,integral_const]

lemma G_zero (e : X N) (b : ℝ) : G e b 0 = 0 := by
  simpa [G,den,cosine] using
    (odd_sphere (x:=(0:X N)) (u:=e) (inner_zero_left _) (fun _ => 1))


end HOContAngular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace HOContAngular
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

end HOContAngular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace HOContAngular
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
end HOContAngular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace HOContAngular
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

end HOContAngular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace HOContAngular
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

end HOContAngular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace HOContAngular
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

end HOContAngular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace HOContAngular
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

end HOContAngular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace HOContAngular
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

end HOContAngular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace HOContAngular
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
end HOContAngular
end
end
