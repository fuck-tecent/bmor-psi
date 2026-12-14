import Mathlib

-- AngularDefs

noncomputable section
open MeasureTheory Set Metric
namespace TF079Angular

abbrev X (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev S (N : ℕ) := sphere (0 : X N) 1
def σ (N : ℕ) : Measure (S N) := Measure.toSphere (volume : Measure (X N))

def Expand : Prop :=
  ∀ (N : ℕ) (α : ℝ), 1 ≤ N → 0 < α → α < min 2 (N:ℝ) →
  ∃ c : ℕ → ℝ, 0 < c 0 ∧ (∀ j, 0 ≤ c j) ∧
    ∀ e : X N, ‖e‖ = 1 → ∀ r ∈ Ico (0:ℝ) 1,
      HasSum (fun j => c j * r ^ (2*j))
        (∫ θ : S N, ‖e - r • (θ : X N)‖ ^ (α - (N:ℝ)) ∂σ N)

end TF079Angular
end

-- AngularSphere

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace Pointwise
namespace TF079Angular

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

end TF079Angular
end

-- AngularTangent

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace TF079Angular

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

end TF079Angular
end

-- AngularParts

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace TF079Angular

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

end TF079Angular
end

-- AngularODE

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace TF079Angular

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

end TF079Angular
end

-- AngularUnique

noncomputable section
namespace TF079Angular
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

end TF079Angular
end

-- AngularSeries

noncomputable section
namespace TF079Angular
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

end TF079Angular
end

-- AngularCoeff

noncomputable section
namespace TF079Angular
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

end TF079Angular
end

-- AngularExpansion

noncomputable section
namespace TF079Angular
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

end TF079Angular
end
