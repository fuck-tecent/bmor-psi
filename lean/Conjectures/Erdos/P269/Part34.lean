import Conjectures.Erdos.P269.Part33
noncomputable section
/- Inlined local module OrdinaryWallClockReferenceEquiv. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Transport the bounded integral ordinary-wall chart to the physical reference section. -/
namespace Erdos269Proof

open Matrix



variable {r : ℕ}

noncomputable abbrev clockReferenceSection
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (ref : Fin r) :
    Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
  coordinateZeroSubspace W {ref}

noncomputable abbrev clockReferenceWall
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) : Submodule ℝ (clockReferenceSection W ref) :=
  ((clockWallCovector u p q).comp (clockReferenceSection W ref).subtypeL).ker

noncomputable abbrev clockReferenceWallNormedSpace
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) : NormedSpace ℝ (clockReferenceWall W u ref p q) :=
  Submodule.normedSpace (clockReferenceWall W u ref p q)

theorem clockWallReferenceProjection_mem_section
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u x : EuclideanSpace ℝ (Fin r))
    (ref : Fin r) (hu : u ∈ W) (href : u ref ≠ 0) (hx : x ∈ W) :
    clockWallReferenceProjection u ref x ∈ clockReferenceSection W ref := by
  apply (mem_coordinateZeroSubspace W {ref} _).mpr
  rw [clockWallReferenceProjection_apply]
  refine ⟨W.sub_mem hx (W.smul_mem _ hu), ?_⟩
  intro j hj
  have h : j = ref := Finset.mem_singleton.mp hj
  subst j
  change x ref - x ref / u ref * u ref = 0
  rw [div_mul_cancel₀ _ href, sub_self]

/-- The physical equality wall is linearly equivalent to its rational two-zero-row slice. -/
noncomputable def clockWallSliceToReference
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) (hu : u ∈ W) (href : u ref ≠ 0) (hp : u p ≠ 0) (hq : u q ≠ 0) :
    coordinateZeroSubspace W {p, q} ≃L[ℝ] clockReferenceWall W u ref p q := by
  let F : coordinateZeroSubspace W {p, q} →ₗ[ℝ] clockReferenceWall W u ref p q :=
    { toFun := fun x =>
        let hx := (mem_coordinateZeroSubspace W {p, q} _).mp x.property
        let y : clockReferenceSection W ref :=
          ⟨_, clockWallReferenceProjection_mem_section W u x ref hu href hx.1⟩
        ⟨y, by
          change clockWallCovector u p q (clockWallReferenceProjection u ref x) = 0
          rw [clockWallCovector_apply_reference u _ hp hq, clockWallCovector_apply,
            hx.2 p (by simp), hx.2 q (by simp), zero_div, zero_div, sub_self]⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add _ _ _))
      map_smul' := fun c x => Subtype.ext (Subtype.ext (map_smul _ _ _)) }
  let G : clockReferenceWall W u ref p q →ₗ[ℝ] coordinateZeroSubspace W {p, q} :=
    { toFun := fun y =>
        let x : EuclideanSpace ℝ (Fin r) := (y : clockReferenceSection W ref)
        ⟨clockWallReferenceProjection u p x, by
          have hy := (mem_coordinateZeroSubspace W {ref} x).mp
            (y : clockReferenceSection W ref).property
          have he : x p / u p = x q / u q := by
            apply sub_eq_zero.mp
            rw [← clockWallCovector_apply]
            exact y.property
          apply (mem_coordinateZeroSubspace W {p, q} _).mpr
          rw [clockWallReferenceProjection_apply]
          refine ⟨W.sub_mem hy.1 (W.smul_mem _ hu), ?_⟩
          intro i hi
          rcases Finset.mem_insert.mp hi with hi | hi
          · subst i
            change x p - x p / u p * u p = 0
            rw [div_mul_cancel₀ _ hp, sub_self]
          · have e : i = q := Finset.mem_singleton.mp hi
            subst i
            change x q - x p / u p * u q = 0
            rw [he, div_mul_cancel₀ _ hq, sub_self]⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun c x => Subtype.ext (map_smul _ _ _) }
  refine (LinearEquiv.ofLinearMap F G ?_ ?_).toContinuousLinearEquiv
  · apply LinearMap.ext
    intro y
    apply Subtype.ext
    apply Subtype.ext
    change clockWallReferenceProjection u ref
      (clockWallReferenceProjection u p (y : EuclideanSpace ℝ (Fin r))) = y
    exact clockWallReferenceProjection_recover u _ href
      (((mem_coordinateZeroSubspace W {ref} _).mp
        (y : clockReferenceSection W ref).property).2 _ (by simp)) p
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact clockWallReferenceProjection_recover u _ hp
      (((mem_coordinateZeroSubspace W {p, q} _).mp x.property).2 _ (by simp)) ref

theorem clockWallSliceToReference_apply_coe
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) (hu : u ∈ W) (href : u ref ≠ 0) (hp : u p ≠ 0) (hq : u q ≠ 0)
    (x : coordinateZeroSubspace W {p, q}) :
    (clockWallSliceToReference W u ref p q hu href hp hq x : EuclideanSpace ℝ (Fin r)) =
      clockWallReferenceProjection u ref x := rfl

theorem clockWallSliceToReference_coordinate_apply {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) (hu : u ∈ W) (href : u ref ≠ 0) (hp : u p ≠ 0) (hq : u q ≠ 0)
    (b : Module.Basis (Fin d) ℝ (coordinateZeroSubspace W {p, q}))
    (x : coordinateZeroSubspace W {p, q}) :
    let F := clockWallSliceToReference W u ref p q hu href hp hq
    let bp := b.map F.toLinearEquiv
    bp.equivFunL (F x) = b.equivFunL x := by
  let F := clockWallSliceToReference W u ref p q hu href hp hq
  let bp := b.map F.toLinearEquiv
  change bp.equivFunL (F x) = b.equivFunL x
  have h : bp.repr (F x) = b.repr (F.symm (F x)) := rfl
  rw [F.symm_apply_apply] at h
  rw [show bp.equivFunL (F x) = (bp.repr (F x) : Fin d → ℝ) from rfl,
    show b.equivFunL x = (b.repr x : Fin d → ℝ) from rfl, h]

end Erdos269Proof

end

/- Inlined local module LocalHingeSpline. -/
section



/-! A finite collection of local slope jumps determines a real polygonal function up to an affine term. -/

namespace Erdos269Proof

open Filter Set
open scoped Topology

private theorem hinge_sub_eventually (x k : ℝ) (hne : k ≠ x) :
    ∀ᶠ t in 𝓝 x, max 0 (t - k) - max 0 (x - k) =
      (if k < x then (1 : ℝ) else 0) * (t - x) := by
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [eventually_gt_nhds h] with t ht
    rw [ite_eq_left h, one_mul, max_eq_right (sub_nonneg.mpr ht.le),
      max_eq_right (sub_nonneg.mpr h.le)]
    ring
  · filter_upwards [eventually_lt_nhds h] with t ht
    rw [ite_eq_right (not_lt_of_ge h.le), zero_mul, max_eq_left (sub_nonpos.mpr ht.le),
      max_eq_left (sub_nonpos.mpr h.le), sub_self]

noncomputable def finiteHingeSum (s : Finset ℝ) (jump : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ s, jump k * max 0 (t - k)

theorem finiteHingeSum_eventually (s : Finset ℝ) (jump : ℝ → ℝ) (x : ℝ) :
    ∀ᶠ t in 𝓝 x, finiteHingeSum s jump t =
      finiteHingeSum s jump x + (∑ k ∈ s.erase x, jump k * (if k < x then 1 else 0)) * (t - x) +
        (if x ∈ s then jump x else 0) * max 0 (t - x) := by
  classical
  have hall := (Filter.eventually_all_finset (s.erase x)).mpr
    (fun k hk => hinge_sub_eventually x k (Finset.ne_of_mem_erase hk))
  filter_upwards [hall] with t ht
  have hsum :
      finiteHingeSum (s.erase x) jump t - finiteHingeSum (s.erase x) jump x =
        (∑ k ∈ s.erase x, jump k * (if k < x then 1 else 0)) * (t - x) := by
    rw [finiteHingeSum, finiteHingeSum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_assoc, ← ht k hk, mul_sub]
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx]
    have hsplit (u : ℝ) : finiteHingeSum s jump u =
        finiteHingeSum (s.erase x) jump u + jump x * max 0 (u - x) := by
      exact (Finset.sum_erase_add _ _ hx).symm
    rw [hsplit t, hsplit x, sub_self, max_self, mul_zero]
    linarith only [hsum]
  · rw [ite_eq_right hx, zero_mul, add_zero]
    rw [Finset.erase_eq_of_notMem hx] at hsum ⊢
    linarith only [hsum]

theorem locally_affine_eq_affine {f : ℝ → ℝ}
    (h : ∀ x, ∃ m : ℝ, f =ᶠ[𝓝 x] fun t => f x + m * (t - x)) :
    ∃ a b : ℝ, ∀ t : ℝ, f t = a * t + b := by
  have hline (x m t : ℝ) : HasDerivAt (fun u : ℝ => f x + m * (u - x)) m t := by
    simpa only [mul_one, id_eq] using (((hasDerivAt_id t).sub_const x).const_mul m).const_add (f x)
  have hdiff (x : ℝ) : DifferentiableAt ℝ f x := by
    obtain ⟨m, hm⟩ := h x
    exact ((hline x m x).congr_of_eventuallyEq hm).differentiableAt
  have hconstant : IsLocallyConstant (deriv f) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨m, hm⟩ := h x
    have hx := ((hline x m x).congr_of_eventuallyEq hm).deriv
    have hy : ∀ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] fun u => f x + m * (u - x) :=
      eventually_eventually_nhds.mpr hm
    filter_upwards [hy] with y hy
    rw [hx]
    exact ((hline x m y).congr_of_eventuallyEq hy).deriv
  let a := deriv f 0
  have hg (t : ℝ) : HasDerivAt (fun u : ℝ => f u - a * u) 0 t := by
    have hzero : deriv f t - a * 1 = 0 := by
      rw [mul_one, hconstant.apply_eq_of_preconnectedSpace t 0, sub_self]
    exact hzero ▸ (hdiff t).hasDerivAt.sub ((hasDerivAt_id t).const_mul a)
  refine ⟨a, f 0, fun t => ?_⟩
  have ht := is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt)
    (fun u => (hg u).deriv) t 0
  linarith only [show f t - a * t = f 0 - a * 0 from ht]

theorem finiteHingeSum_representation (s : Finset ℝ) (f jump : ℝ → ℝ)
    (h : ∀ x, ∃ m : ℝ, ∀ᶠ t in 𝓝 x,
      f t = f x + m * (t - x) + (if x ∈ s then jump x else 0) * max 0 (t - x)) :
    ∃ a b : ℝ, ∀ t : ℝ, f t = a * t + b + finiteHingeSum s jump t := by
  let g : ℝ → ℝ := fun t => f t - finiteHingeSum s jump t
  have hlocal (x : ℝ) : ∃ m : ℝ, g =ᶠ[𝓝 x] fun t => g x + m * (t - x) := by
    obtain ⟨m, hm⟩ := h x
    refine ⟨m - ∑ k ∈ s.erase x, jump k * (if k < x then 1 else 0), ?_⟩
    filter_upwards [hm, finiteHingeSum_eventually s jump x] with t h₁ h₂
    simp only [g, h₁, h₂]
    ring
  obtain ⟨a, b, hab⟩ := locally_affine_eq_affine hlocal
  exact ⟨a, b, fun t => by linarith only [show f t - finiteHingeSum s jump t = a * t + b from hab t]⟩

end Erdos269Proof

end

/- Inlined local module AffineMinHinge. -/
section



/-! Slopes of a finite affine minimum before and after a crossing. -/

namespace Erdos269Proof

open Filter Set
open scoped Topology

noncomputable def finiteAffineMin {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (t : ℝ) : ℝ :=
  s.inf' hs fun i => a i * t + b i

noncomputable def finiteAffineActive {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (t : ℝ) : Finset ι := by
  classical
  exact s.filter fun i => finiteAffineMin s hs a b t = a i * t + b i

theorem finiteAffineActive_nonempty {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (t : ℝ) : (finiteAffineActive s hs a b t).Nonempty := by
  classical
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' hs (fun i => a i * t + b i)
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩

noncomputable def finiteAffineSlopeJump {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (t : ℝ) : ℝ :=
  (finiteAffineActive s hs a b t).inf' (finiteAffineActive_nonempty s hs a b t) a -
    (finiteAffineActive s hs a b t).sup' (finiteAffineActive_nonempty s hs a b t) a

theorem finiteAffineMin_eventually {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (x : ℝ) :
    ∃ il ∈ s, ∃ ir ∈ s,
      finiteAffineMin s hs a b x = a il * x + b il ∧
      finiteAffineMin s hs a b x = a ir * x + b ir ∧
      finiteAffineSlopeJump s hs a b x = a ir - a il ∧
      ∀ᶠ t in 𝓝 x, finiteAffineMin s hs a b t =
        finiteAffineMin s hs a b x + a il * (t - x) + (a ir - a il) * max 0 (t - x) := by
  classical
  let f := finiteAffineMin s hs a b
  let line : ι → ℝ → ℝ := fun i t => a i * t + b i
  let active := finiteAffineActive s hs a b x
  have hactive : active.Nonempty := finiteAffineActive_nonempty s hs a b x
  obtain ⟨il, hil, hls⟩ := Finset.exists_mem_eq_sup' hactive a
  obtain ⟨ir, hir, hrs⟩ := Finset.exists_mem_eq_inf' hactive a
  have hjump : finiteAffineSlopeJump s hs a b x = a ir - a il := by
    change active.inf' hactive a - active.sup' hactive a = _
    rw [hrs, hls]
  obtain ⟨hils, hilx⟩ := Finset.mem_filter.mp hil
  obtain ⟨hirs, hirx⟩ := Finset.mem_filter.mp hir
  refine ⟨il, hils, ir, hirs, hilx, hirx, hjump, ?_⟩
  have hcont (i : ι) : Continuous (line i) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hinactive : ∀ᶠ t in 𝓝 x, ∀ i ∈ s, i ∉ active →
      line il t < line i t ∧ line ir t < line i t := by
    rw [Filter.eventually_all_finset]
    intro i hi
    by_cases ha : i ∈ active
    · exact Filter.Eventually.of_forall fun _ he => (he ha).elim
    · have hle : f x ≤ line i x := Finset.inf'_le _ hi
      have hlt : f x < line i x := lt_of_le_of_ne hle (fun h => ha (Finset.mem_filter.mpr ⟨hi, h⟩))
      have hl : line il x < line i x := by
        rw [← (show f x = line il x from hilx)]
        exact hlt
      have hr : line ir x < line i x := by
        rw [← (show f x = line ir x from hirx)]
        exact hlt
      filter_upwards [(hcont il).continuousAt.eventually_lt (hcont i).continuousAt hl,
        (hcont ir).continuousAt.eventually_lt (hcont i).continuousAt hr] with t h₁ h₂ _
      exact ⟨h₁, h₂⟩
  filter_upwards [hinactive] with t ht
  have hline (i : ι) (h : i ∈ active) : line i t = f x + a i * (t - x) := by
    have he := (Finset.mem_filter.mp h).2
    change f x = a i * x + b i at he
    change a i * t + b i = _
    rw [he]
    ring
  change f t = _
  by_cases hxt : x ≤ t
  · have hmin : f t = line ir t := by
      apply le_antisymm (Finset.inf'_le _ hirs)
      apply Finset.le_inf'
      intro i hi
      by_cases ha : i ∈ active
      · have hle : a ir ≤ a i := hrs ▸ Finset.inf'_le _ ha
        change line ir t ≤ line i t
        rw [hline ir hir, hline i ha]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hxt)) _
      · exact (ht i hi ha).2.le
    rw [hmin, hline ir hir, max_eq_right (sub_nonneg.mpr hxt)]
    ring
  · have htx := (lt_of_not_ge hxt).le
    have hmin : f t = line il t := by
      apply le_antisymm (Finset.inf'_le _ hils)
      apply Finset.le_inf'
      intro i hi
      by_cases ha : i ∈ active
      · have hle : a i ≤ a il := hls ▸ Finset.le_sup' _ ha
        change line il t ≤ line i t
        rw [hline il hil, hline i ha]
        exact add_le_add_right (mul_le_mul_of_nonpos_right hle (sub_nonpos.mpr htx)) _
      · exact (ht i hi ha).1.le
    rw [hmin, hline il hil, max_eq_left (sub_nonpos.mpr htx), mul_zero, add_zero]

noncomputable def finiteAffineCrossings {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Finset ℝ := by
  classical
  exact (s ×ˢ s).image fun p => (b p.2 - b p.1) / (a p.1 - a p.2)

theorem finiteAffineMin_eq_affine_add_hinges {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) :
    ∃ c d : ℝ, ∀ t : ℝ, finiteAffineMin s hs a b t =
      c * t + d + finiteHingeSum (finiteAffineCrossings s a b) (finiteAffineSlopeJump s hs a b) t := by
  classical
  apply finiteHingeSum_representation
  intro x
  obtain ⟨il, hil, ir, hir, hlx, hrx, hj, hloc⟩ := finiteAffineMin_eventually s hs a b x
  refine ⟨a il, ?_⟩
  have hweight :
      (if x ∈ finiteAffineCrossings s a b then finiteAffineSlopeJump s hs a b x else 0) =
        a ir - a il := by
    by_cases hne : a il = a ir
    · rw [hne, sub_self] at hj ⊢
      simp [hj]
    · have hx : x ∈ finiteAffineCrossings s a b := by
        apply Finset.mem_image.mpr
        refine ⟨(il, ir), Finset.mem_product.mpr ⟨hil, hir⟩, ?_⟩
        change (b ir - b il) / (a il - a ir) = x
        rw [div_eq_iff (sub_ne_zero.mpr hne)]
        linear_combination hlx - hrx
      rw [ite_eq_left hx, hj]
  simpa only [hweight] using hloc

end Erdos269Proof

end

/- Inlined local module PointDerivativeRay. -/
section



/-! Integration along a ray turns its directional derivative into the endpoint value. -/

namespace Erdos269Proof

open MeasureTheory Set

theorem compactSupport_affine_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : HasCompactSupport f) (x : E) {v : E} (hv : v ≠ 0) :
    HasCompactSupport (fun t : ℝ => f (x + t • v)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded
  apply (isCompact_closedBall (0 : ℝ) ((R + ‖x‖) / ‖v‖)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro t ht
  have hxmem : x + t • v ∈ tsupport f := subset_closure ht
  have hnorm : ‖t • v‖ ≤ R + ‖x‖ := by
    have htriangle := norm_sub_le (x + t • v) x
    rw [add_sub_cancel_left] at htriangle
    exact htriangle.trans (add_le_add (hR _ hxmem) le_rfl)
  rw [norm_smul] at hnorm
  exact mem_closedBall_zero_iff.mpr ((le_div_iff₀ (norm_pos_iff.mpr hv)).mpr hnorm)

theorem integral_ray_directional_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hsupport : HasCompactSupport f)
    (x : E) {v : E} (hv : v ≠ 0) :
    (∫ t in Ioi (0 : ℝ), fderiv ℝ f (x + t • v) v) = -f x := by
  let g : ℝ → E := fun t => x + t • v
  have hg : ContDiff ℝ 1 g := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hderiv (t : ℝ) : deriv (f ∘ g) t = fderiv ℝ f (x + t • v) v := by
    have hg' : HasDerivAt g v t := by
      simpa only [g, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
    exact ((hf.differentiable (by norm_num) (g t)).hasFDerivAt.comp_hasDerivAt t hg').deriv
  have h := (compactSupport_affine_line hsupport x hv).integral_Ioi_deriv_eq (hf.comp hg) 0
  simp only [hderiv, Function.comp_apply, g, zero_smul, add_zero] at h
  exact h

end Erdos269Proof

end

/- Inlined local module RayDistribution. -/
section




/-! The derivative of the measure on an oriented ray is the Dirac distribution. -/

namespace Erdos269Proof

open MeasureTheory Set Topology
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def rayMeasure (x v : E) : Measure E :=
  Measure.map (fun t : ℝ => x + t • v) (volume.restrict (Ioi 0))

omit [MeasurableSpace E] [BorelSpace E] in
theorem affineRay_isClosedEmbedding (x : E) {v : E} (hv : v ≠ 0) :
    IsClosedEmbedding (fun t : ℝ => x + t • v) :=
  (Homeomorph.addLeft x).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv)

theorem rayMeasure_finiteOnCompacts (x : E) {v : E} (hv : v ≠ 0) :
    IsFiniteMeasureOnCompacts (rayMeasure x v) := by
  have h := affineRay_isClosedEmbedding x hv
  refine ⟨fun K hK => ?_⟩
  rw [rayMeasure, Measure.map_apply h.continuous.measurable hK.isClosed.measurableSet]
  exact (h.isProperMap.isCompact_preimage hK).measure_lt_top

noncomputable def rayDistribution (x v : E) : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ) :=
  Distribution.ofFun ⊤ (fun _ : E => (1 : ℝ)) (rayMeasure x v) ⊤

theorem rayDistribution_apply [FiniteDimensional ℝ E] (x : E) {v : E} (hv : v ≠ 0)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    rayDistribution x v φ = ∫ t in Ioi (0 : ℝ), φ (x + t • v) := by
  let : IsFiniteMeasureOnCompacts (rayMeasure x v) := rayMeasure_finiteOnCompacts x hv
  have hloc : LocallyIntegrableOn (fun _ : E => (1 : ℝ)) (⊤ : TopologicalSpace.Opens E)
      (rayMeasure x v) := locallyIntegrableOn_const 1
  rw [rayDistribution, Distribution.ofFun_apply hloc]
  simp only [smul_eq_mul, mul_one, rayMeasure]
  exact (affineRay_isClosedEmbedding x hv).integral_map φ

theorem rayDistribution_directional_derivative [FiniteDimensional ℝ E]
    (x : E) {v : E} (hv : v ≠ 0) :
    Distribution.lineDerivCLM v (rayDistribution x v) =
      (Distribution.delta x : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) := by
  ext φ
  rw [Distribution.lineDerivCLM_apply, rayDistribution_apply x hv, Distribution.delta_apply]
  have hderiv (y : E) :
      (TestFunction.lineDerivCLM ℝ v φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) y =
        fderiv ℝ φ y v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ (by simp)]
  simp_rw [hderiv]
  rw [integral_ray_directional_derivative (φ.contDiff.of_le (by simp)) φ.hasCompactSupport x hv,
    neg_neg]

end Erdos269Proof

end

/- Inlined local module SimplicialConeDistribution. -/
section




/-! Parameter measure and distribution of a simplicial cone with independent rays. -/

namespace Erdos269Proof

open MeasureTheory Set Topology
open scoped Distributions

noncomputable def positiveOrthantMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => volume.restrict (Ioi (0 : ℝ)))

theorem positiveOrthantMeasure_finiteOnCompacts (n : ℕ) :
    IsFiniteMeasureOnCompacts (positiveOrthantMeasure n) := by
  unfold positiveOrthantMeasure
  infer_instance

section Parameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def simplicialConeParameter {n : ℕ} (x : E) (ray : Fin n → E) :
    (Fin n → ℝ) → E :=
  fun z => x + Fintype.linearCombination ℝ ray z

theorem simplicialConeParameter_isClosedEmbedding {n : ℕ} (x : E) {ray : Fin n → E}
    (h : LinearIndependent ℝ ray) : IsClosedEmbedding (simplicialConeParameter x ray) :=
  (Homeomorph.addLeft x).isClosedEmbedding.comp
    (LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp h)))

theorem simplicialConeParameter_zero (x : E) (ray : Fin 0 → E) (z : Fin 0 → ℝ) :
    simplicialConeParameter x ray z = x := by
  simp [simplicialConeParameter, Fintype.linearCombination_apply]

theorem simplicialConeParameter_cons {n : ℕ} (x : E) (ray : Fin (n + 1) → E)
    (s : ℝ) (z : Fin n → ℝ) :
    simplicialConeParameter x ray (Fin.cons s z) =
      simplicialConeParameter x (ray ∘ Fin.succ) z + s • ray 0 := by
  simp only [simplicialConeParameter, Fintype.linearCombination_apply, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  abel

end Parameter

section Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def simplicialConeMeasure {n : ℕ} (x : E) (ray : Fin n → E) : Measure E :=
  Measure.map (simplicialConeParameter x ray) (positiveOrthantMeasure n)

theorem simplicialConeMeasure_finiteOnCompacts {n : ℕ} (x : E) {ray : Fin n → E}
    (h : LinearIndependent ℝ ray) : IsFiniteMeasureOnCompacts (simplicialConeMeasure x ray) := by
  have hemb := simplicialConeParameter_isClosedEmbedding x h
  refine ⟨fun K hK => ?_⟩
  rw [simplicialConeMeasure, Measure.map_apply hemb.continuous.measurable hK.isClosed.measurableSet]
  letI : IsFiniteMeasureOnCompacts (positiveOrthantMeasure n) :=
    positiveOrthantMeasure_finiteOnCompacts n
  exact (hemb.isProperMap.isCompact_preimage hK).measure_lt_top

noncomputable def simplicialConeDistribution {n : ℕ} (x : E) (ray : Fin n → E) :
    𝓓'((⊤ : TopologicalSpace.Opens E), ℝ) :=
  Distribution.ofFun ⊤ (fun _ : E => (1 : ℝ)) (simplicialConeMeasure x ray) ⊤

theorem simplicialConeDistribution_apply [FiniteDimensional ℝ E] {n : ℕ}
    (x : E) {ray : Fin n → E} (h : LinearIndependent ℝ ray)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    simplicialConeDistribution x ray φ =
      ∫ z, φ (simplicialConeParameter x ray z) ∂positiveOrthantMeasure n := by
  let : IsFiniteMeasureOnCompacts (simplicialConeMeasure x ray) :=
    simplicialConeMeasure_finiteOnCompacts x h
  have hloc : LocallyIntegrableOn (fun _ : E => (1 : ℝ)) (⊤ : TopologicalSpace.Opens E)
      (simplicialConeMeasure x ray) := locallyIntegrableOn_const 1
  rw [simplicialConeDistribution, Distribution.ofFun_apply hloc]
  simp only [smul_eq_mul, mul_one, simplicialConeMeasure]
  exact (simplicialConeParameter_isClosedEmbedding x h).integral_map φ

theorem simplicialCone_testFunction_integrable {n : ℕ}
    (x : E) {ray : Fin n → E} (h : LinearIndependent ℝ ray)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    Integrable (fun z => φ (simplicialConeParameter x ray z)) (positiveOrthantMeasure n) := by
  let : IsFiniteMeasureOnCompacts (simplicialConeMeasure x ray) :=
    simplicialConeMeasure_finiteOnCompacts x h
  have hφ : Integrable (φ : E → ℝ) (simplicialConeMeasure x ray) :=
    φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  exact ((simplicialConeParameter_isClosedEmbedding x h).measurableEmbedding.integrable_map_iff).mp hφ

end Measure

end Erdos269Proof

end

/- Inlined local module SimplicialConeDerivative. -/
section



/-! Removing one cone coordinate at a time by directional differentiation. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

theorem positiveOrthant_integral_succ {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Integrable f (positiveOrthantMeasure (n + 1))) :
    (∫ z, f z ∂positiveOrthantMeasure (n + 1)) =
      ∫ z, (∫ t in Ioi (0 : ℝ), f (Fin.cons t z)) ∂positiveOrthantMeasure n := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hm : MeasurePreserving e (positiveOrthantMeasure (n + 1))
      (μ.prod (positiveOrthantMeasure n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  calc
    _ = ∫ p, f (e.symm p) ∂(μ.prod (positiveOrthantMeasure n)) :=
      (hm.symm.integral_comp' f).symm
    _ = _ := by
      change (∫ p, (f ∘ e.symm) p ∂(μ.prod (positiveOrthantMeasure n))) = _
      letI : IsFiniteMeasureOnCompacts (positiveOrthantMeasure n) :=
        positiveOrthantMeasure_finiteOnCompacts n
      rw [integral_prod_symm _ (hm.symm.integrable_comp_of_integrable hf)]
      simp only [e, μ, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Fin.insertNth_zero, Equiv.coe_fn_mk,
        Fin.zero_succAbove, cast_eq, Function.comp_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem simplicialConeDistribution_zero [FiniteDimensional ℝ E] (x : E) (ray : Fin 0 → E) :
    simplicialConeDistribution x ray =
      (Distribution.delta x : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) := by
  ext φ
  rw [simplicialConeDistribution_apply x (linearIndependent_empty_type (v := ray)),
    Distribution.delta_apply]
  simp [simplicialConeParameter_zero, positiveOrthantMeasure, Measure.pi_empty_univ, measureReal_def]

theorem simplicialConeDistribution_derivative_head [FiniteDimensional ℝ E]
    {n : ℕ} (x : E) {ray : Fin (n + 1) → E} (h : LinearIndependent ℝ ray) :
    Distribution.lineDerivCLM (ray 0) (simplicialConeDistribution x ray) =
      simplicialConeDistribution x (ray ∘ Fin.succ) := by
  ext φ
  have htail : LinearIndependent ℝ (ray ∘ Fin.succ) := h.comp _ (Fin.succ_injective n)
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) := TestFunction.lineDerivCLM ℝ (ray 0) φ
  rw [Distribution.lineDerivCLM_apply, simplicialConeDistribution_apply x h,
    simplicialConeDistribution_apply x htail]
  change -(∫ z, ψ (simplicialConeParameter x ray z) ∂positiveOrthantMeasure (n + 1)) = _
  rw [positiveOrthant_integral_succ (simplicialCone_testFunction_integrable x h ψ)]
  have hderiv (y : E) : ψ y = fderiv ℝ φ y (ray 0) := by
    dsimp only [ψ]
    rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ (by simp)]
  simp_rw [simplicialConeParameter_cons, hderiv,
    integral_ray_directional_derivative (φ.contDiff.of_le (by simp)) φ.hasCompactSupport _ (h.ne_zero 0)]
  rw [integral_neg, neg_neg]

noncomputable def iteratedDistributionDirection : {n : ℕ} → (Fin n → E) →
    𝓓'((⊤ : TopologicalSpace.Opens E), ℝ) → 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)
  | 0, _, T => T
  | _n + 1, ray, T => iteratedDistributionDirection (ray ∘ Fin.succ)
      (Distribution.lineDerivCLM (ray 0) T)

theorem simplicialConeDistribution_derivative_all [FiniteDimensional ℝ E]
    {n : ℕ} (x : E) {ray : Fin n → E} (h : LinearIndependent ℝ ray) :
    iteratedDistributionDirection ray (simplicialConeDistribution x ray) =
      (Distribution.delta x : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) := by
  induction n with
  | zero => exact simplicialConeDistribution_zero x ray
  | succ n ih =>
    rw [iteratedDistributionDirection, simplicialConeDistribution_derivative_head x h]
    exact ih (h.comp _ (Fin.succ_injective n))

end Erdos269Proof

end

/- Inlined local module DistributionDirectionalOrder. -/
section





/-! Finite lists of constant-coefficient distribution derivatives. -/

namespace Erdos269Proof

open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem testFunction_directional_apply (v : E) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (y : E) :
    (TestFunction.lineDerivCLM ℝ v φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) y =
      fderiv ℝ φ y v := by
  rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ (by simp)]

theorem testFunction_directions_commute (u v : E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    TestFunction.lineDerivCLM ℝ u (TestFunction.lineDerivCLM ℝ v φ : 𝓓(⊤, ℝ)) =
      (TestFunction.lineDerivCLM ℝ v (TestFunction.lineDerivCLM ℝ u φ : 𝓓(⊤, ℝ)) : 𝓓(⊤, ℝ)) := by
  ext x
  have hφ : ContDiff ℝ 2 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  simp only [testFunction_directional_apply]
  have huv : (TestFunction.lineDerivCLM ℝ v φ : 𝓓(⊤, ℝ)) =ᶠ[nhds x]
      (fun y => fderiv ℝ φ y v) :=
    Filter.Eventually.of_forall (testFunction_directional_apply v φ)
  have hvu : (TestFunction.lineDerivCLM ℝ u φ : 𝓓(⊤, ℝ)) =ᶠ[nhds x]
      (fun y => fderiv ℝ φ y u) :=
    Filter.Eventually.of_forall (testFunction_directional_apply u φ)
  have happly (a b : E) :
      fderiv ℝ (fun y => fderiv ℝ φ y a) x b = fderiv ℝ (fderiv ℝ φ) x b a := by
    rw [fderiv_clm_apply hD (differentiableAt_const a)]
    simp
  rw [huv.fderiv_eq, hvu.fderiv_eq, happly, happly]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v

theorem distribution_directions_commute (u v : E)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) :
    Distribution.lineDerivCLM u (Distribution.lineDerivCLM v T : 𝓓'(⊤, ℝ)) =
      (Distribution.lineDerivCLM v (Distribution.lineDerivCLM u T : 𝓓'(⊤, ℝ)) : 𝓓'(⊤, ℝ)) := by
  ext φ
  simp only [Distribution.lineDerivCLM_apply, neg_neg]
  rw [testFunction_directions_commute v u]

noncomputable def distributionDirections : List E →
    𝓓'((⊤ : TopologicalSpace.Opens E), ℝ) →ₗ[ℝ] 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)
  | [] => LinearMap.id
  | v :: rest => (distributionDirections rest).comp (Distribution.lineDerivCLM v).toLinearMap

theorem distributionDirections_nil (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) :
    distributionDirections [] T = T := rfl

theorem distributionDirections_cons (v : E) (vs : List E)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) :
    distributionDirections (v :: vs) T = distributionDirections vs (Distribution.lineDerivCLM v T) := rfl

theorem distributionDirections_eq_foldl (vs : List E) (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) :
    distributionDirections vs T =
      vs.foldl (fun (U : 𝓓'(⊤, ℝ)) v => Distribution.lineDerivCLM v U) T := by
  induction vs generalizing T with
  | nil => rfl
  | cons v vs ih => simp only [distributionDirections_cons, List.foldl_cons, ih]

theorem distributionDirections_perm {vs ws : List E} (h : vs.Perm ws)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) :
    distributionDirections vs T = distributionDirections ws T := by
  rw [distributionDirections_eq_foldl, distributionDirections_eq_foldl]
  exact h.foldl_eq' (fun v _ w _ U => distribution_directions_commute w v U) T

theorem distributionDirections_append (vs ws : List E)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) :
    distributionDirections (vs ++ ws) T = distributionDirections ws (distributionDirections vs T) := by
  simp only [distributionDirections_eq_foldl, List.foldl_append]

theorem distributionDirections_ofFn {n : ℕ} (ray : Fin n → E)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) :
    distributionDirections (List.ofFn ray) T = iteratedDistributionDirection ray T := by
  induction n generalizing T with
  | zero => rw [List.ofFn_zero, distributionDirections_nil, iteratedDistributionDirection]
  | succ n ih =>
    rw [List.ofFn_succ, distributionDirections_cons, iteratedDistributionDirection, ih]
    rfl

end Erdos269Proof

end

/- Inlined local module HingeDistribution. -/
section




/-! A slope jump of a piecewise-affine function contributes its endpoint Dirac mass. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

theorem integral_hinge_second_derivative (u : ℝ) (f : ℝ → ℝ)
    (hC : ContDiff ℝ 2 f) (hcomp : HasCompactSupport f) :
    (∫ t, max 0 (t - u) * deriv (deriv f) t) = f u := by
  let g : ℝ → ℝ := fun t => (t - u) * deriv f t
  have hD : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1 + 1) f from hC).deriv'
  have hg : ContDiff ℝ 1 g := (contDiff_id.sub contDiff_const).mul hD
  have hgcomp : HasCompactSupport g := hcomp.deriv.mul_left
  have h₁ : IntegrableOn (deriv f) (Ioi u) :=
    (hD.continuous.integrable_of_hasCompactSupport hcomp.deriv).integrableOn
  have h₂ : IntegrableOn (deriv g) (Ioi u) :=
    ((hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport hgcomp.deriv).integrableOn
  have hderiv (t : ℝ) : (t - u) * deriv (deriv f) t = deriv g t - deriv f t := by
    have ht : HasDerivAt (fun x : ℝ => x - u) 1 t := (hasDerivAt_id t).sub_const u
    have hg' : HasDerivAt g (1 * deriv f t + (t - u) * deriv (deriv f) t) t :=
      ht.mul ((hD.differentiable one_ne_zero t).hasDerivAt)
    rw [hg'.deriv]
    ring
  have hindicator : (fun t => max 0 (t - u) * deriv (deriv f) t) =
      (Ioi u).indicator (fun t => (t - u) * deriv (deriv f) t) := by
    funext t
    by_cases ht : u < t
    · rw [indicator_of_mem (show t ∈ Ioi u from ht), max_eq_right (sub_nonneg.mpr ht.le)]
    · rw [indicator_of_notMem (show t ∉ Ioi u from ht), max_eq_left (sub_nonpos.mpr (le_of_not_gt ht)),
        zero_mul]
  rw [hindicator, integral_indicator measurableSet_Ioi]
  simp_rw [hderiv]
  rw [integral_sub h₂ h₁, hgcomp.integral_Ioi_deriv_eq hg,
    hcomp.integral_Ioi_deriv_eq (hC.of_le (by norm_num))]
  simp [g]

noncomputable def hingeDistribution (u : ℝ) : 𝓓'((⊤ : TopologicalSpace.Opens ℝ), ℝ) :=
  Distribution.ofFun ⊤ (fun t : ℝ => max 0 (t - u)) volume ⊤

theorem hingeDistribution_second_derivative (u : ℝ) :
    Distribution.lineDerivCLM 1 (Distribution.lineDerivCLM 1 (hingeDistribution u) :
      𝓓'((⊤ : TopologicalSpace.Opens ℝ), ℝ)) =
    (Distribution.delta u : 𝓓'((⊤ : TopologicalSpace.Opens ℝ), ℝ)) := by
  ext φ
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ 1 φ
  have hψ : (ψ : ℝ → ℝ) = deriv φ := by
    funext t
    rw [testFunction_directional_apply, fderiv_apply_one_eq_deriv]
  have hloc : LocallyIntegrableOn (fun t : ℝ => max 0 (t - u)) (⊤ : TopologicalSpace.Opens ℝ)
      volume := (continuous_const.max (continuous_id.sub continuous_const)).locallyIntegrable.locallyIntegrableOn _
  simp only [Distribution.lineDerivCLM_apply, neg_neg, hingeDistribution,
    Distribution.ofFun_apply hloc, Distribution.delta_apply, smul_eq_mul]
  change (∫ t, (TestFunction.lineDerivCLM ℝ 1 ψ : 𝓓(⊤, ℝ)) t * max 0 (t - u)) = φ u
  simp_rw [testFunction_directional_apply, fderiv_apply_one_eq_deriv, hψ, mul_comm]
  exact integral_hinge_second_derivative u φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport

end Erdos269Proof

end

/- Inlined local module AffineSplineDistribution. -/
section


/-! Second derivatives of continuous polygonal functions written as sums of hinges. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

theorem integral_deriv_compact_support_eq_zero {f : ℝ → ℝ}
    (hC : ContDiff ℝ 1 f) (hc : HasCompactSupport f) : (∫ t, deriv f t) = 0 := by
  apply integral_eq_zero_of_hasDerivAt_of_integrable
  · intro t
    exact (hC.differentiable one_ne_zero t).hasDerivAt
  · exact (hC.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  · exact hC.continuous.integrable_of_hasCompactSupport hc

theorem integral_affine_second_derivative (a b : ℝ) (f : ℝ → ℝ)
    (hC : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    (∫ t, (a * t + b) * deriv (deriv f) t) = 0 := by
  let g : ℝ → ℝ := fun t => (a * t + b) * deriv f t
  have hD : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1 + 1) f from hC).deriv'
  have hg : ContDiff ℝ 1 g := ((contDiff_const.mul contDiff_id).add contDiff_const).mul hD
  have hgc : HasCompactSupport g := hc.deriv.mul_left
  have hderiv (t : ℝ) : (a * t + b) * deriv (deriv f) t = deriv g t - a * deriv f t := by
    have ht : HasDerivAt (fun x : ℝ => a * x + b) a t := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id t).const_mul a).add_const b
    have hgt : HasDerivAt g (a * deriv f t + (a * t + b) * deriv (deriv f) t) t :=
      ht.mul ((hD.differentiable one_ne_zero t).hasDerivAt)
    rw [hgt.deriv]
    ring
  have h₁ : Integrable (deriv g) := (hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport hgc.deriv
  have h₂ : Integrable (deriv f) := hD.continuous.integrable_of_hasCompactSupport hc.deriv
  simp_rw [hderiv]
  rw [integral_sub h₁ (h₂.const_mul a), integral_const_mul,
    integral_deriv_compact_support_eq_zero hg hgc,
    integral_deriv_compact_support_eq_zero (hC.of_le (by norm_num)) hc]
  ring

theorem Distribution.secondDerivative_test_real (f : ℝ → ℝ)
    (h : LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens ℝ) volume)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    distributionDirections ([1, 1] : List ℝ) (Distribution.ofFun ⊤ f volume ⊤) φ =
      ∫ t, f t * deriv (deriv φ) t := by
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ 1 φ
  have hψ : (ψ : ℝ → ℝ) = deriv φ := by
    funext t
    rw [testFunction_directional_apply, fderiv_apply_one_eq_deriv]
  simp only [distributionDirections_cons, distributionDirections_nil,
    Distribution.lineDerivCLM_apply, neg_neg, Distribution.ofFun_apply h, smul_eq_mul]
  change (∫ t, (TestFunction.lineDerivCLM ℝ 1 ψ : 𝓓(⊤, ℝ)) t * f t) = _
  simp_rw [testFunction_directional_apply, fderiv_apply_one_eq_deriv, hψ, mul_comm]

theorem affineDistribution_second_derivative (a b : ℝ) :
    distributionDirections ([1, 1] : List ℝ)
      (Distribution.ofFun ⊤ (fun t : ℝ => a * t + b) volume ⊤) = 0 := by
  ext φ
  have hloc : LocallyIntegrableOn (fun t : ℝ => a * t + b) (⊤ : TopologicalSpace.Opens ℝ)
      volume := ((continuous_const.mul continuous_id).add continuous_const).locallyIntegrable.locallyIntegrableOn _
  rw [Distribution.secondDerivative_test_real _ hloc]
  exact integral_affine_second_derivative a b φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport

theorem continuousDistribution_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, Continuous (f i)) :
    (Distribution.ofFun ⊤ (∑ i ∈ s, f i) volume ⊤ : 𝓓'((⊤ : TopologicalSpace.Opens ℝ), ℝ)) =
      ∑ i ∈ s, Distribution.ofFun ⊤ (f i) volume ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf := h i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, Continuous (f j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hsum : Continuous (∑ j ∈ s, f j) := by
      simpa only [← Finset.sum_apply] using continuous_finsetSum s hs
    have hfi : LocallyIntegrableOn (f i) (⊤ : TopologicalSpace.Opens ℝ) volume :=
      hf.locallyIntegrable.locallyIntegrableOn _
    have hsi : LocallyIntegrableOn (∑ j ∈ s, f j) (⊤ : TopologicalSpace.Opens ℝ) volume :=
      hsum.locallyIntegrable.locallyIntegrableOn _
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Distribution.ofFun_add hfi hsi, ih hs]

theorem affineSplineDistribution_second_derivative {ι : Type*} (s : Finset ι)
    (a b : ℝ) (knot jump : ι → ℝ) :
    distributionDirections ([1, 1] : List ℝ)
      (Distribution.ofFun ⊤ ((fun t => a * t + b) +
        ∑ i ∈ s, jump i • (fun t : ℝ => max 0 (t - knot i))) volume ⊤) =
      ∑ i ∈ s, jump i • (Distribution.delta (knot i) : 𝓓'((⊤ : TopologicalSpace.Opens ℝ), ℝ)) := by
  have ha : Continuous (fun t : ℝ => a * t + b) := (continuous_const.mul continuous_id).add continuous_const
  have hterm (i : ι) : Continuous (jump i • (fun t : ℝ => max 0 (t - knot i))) :=
    continuous_const.smul (continuous_const.max (continuous_id.sub continuous_const))
  have hsum : Continuous (∑ i ∈ s, jump i • (fun t : ℝ => max 0 (t - knot i))) := by
    simpa only [← Finset.sum_apply] using continuous_finsetSum s (fun i _ => hterm i)
  have hai : LocallyIntegrableOn (fun t : ℝ => a * t + b) (⊤ : TopologicalSpace.Opens ℝ) volume :=
    ha.locallyIntegrable.locallyIntegrableOn _
  have hsi : LocallyIntegrableOn (∑ i ∈ s, jump i • (fun t : ℝ => max 0 (t - knot i)))
      (⊤ : TopologicalSpace.Opens ℝ) volume := hsum.locallyIntegrable.locallyIntegrableOn _
  rw [Distribution.ofFun_add hai hsi, continuousDistribution_finset_sum s _ (fun i _ => hterm i),
    map_add, affineDistribution_second_derivative, zero_add, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Distribution.ofFun_smul, map_smul]
  congr 1
  simpa only [distributionDirections_cons, distributionDirections_nil, hingeDistribution] using
    hingeDistribution_second_derivative (knot i)

end Erdos269Proof

end

/- Inlined local module FiberHingeIntegral. -/
section



/-! Fiberwise slope jumps give graph measures in a transverse derivative. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

theorem integral_affine_finset_hinges_second_derivative {ι : Type*} (s : Finset ι)
    (a b : ℝ) (knot jump : ι → ℝ) (f : ℝ → ℝ)
    (hC : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    (∫ t, (a * t + b + ∑ i ∈ s, jump i * max 0 (t - knot i)) * deriv (deriv f) t)
      = ∑ i ∈ s, jump i * f (knot i) := by
  have hD : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1 + 1) f from hC).deriv'
  have hintegrable (g : ℝ → ℝ) (hg : Continuous g) :
      Integrable (fun t => g t * deriv (deriv f) t) :=
    (hg.mul (hD.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hc.deriv.deriv.mul_left
  have ha : Continuous (fun t : ℝ => a * t + b) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hj (i : ι) : Continuous (fun t : ℝ => jump i * max 0 (t - knot i)) := by fun_prop
  have hsplit (t : ℝ) :
      (a * t + b + ∑ i ∈ s, jump i * max 0 (t - knot i)) * deriv (deriv f) t =
        (a * t + b) * deriv (deriv f) t +
          ∑ i ∈ s, jump i * max 0 (t - knot i) * deriv (deriv f) t := by
    rw [add_mul, Finset.sum_mul]
  simp_rw [hsplit]
  rw [integral_add (hintegrable _ ha) (by
    exact integrable_finsetSum _ (fun i _ => hintegrable _ (hj i))),
    integral_affine_second_derivative a b f hC hc, zero_add,
    integral_finsetSum _ (fun i _ => hintegrable _ (hj i))]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [mul_assoc, integral_const_mul, integral_hinge_second_derivative (knot i) f hC hc]

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem vertical_test_directional_apply (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ))
    (y : E) (t : ℝ) :
    (TestFunction.lineDerivCLM ℝ ((0 : E), (1 : ℝ)) φ : 𝓓(⊤, ℝ)) (y, t) =
      deriv (fun u : ℝ => φ (y, u)) t := by
  rw [testFunction_directional_apply]
  have hline : HasDerivAt (fun u : ℝ => (y, u)) ((0 : E), (1 : ℝ)) t :=
    (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
  exact (((φ.contDiff.differentiable (by simp) (y, t)).hasFDerivAt).comp_hasDerivAt t hline).deriv.symm

theorem vertical_test_slice_support (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ))
    (y : E) : HasCompactSupport (fun t : ℝ => φ (y, t)) := by
  have hv : ((0 : E), (1 : ℝ)) ≠ 0 := by simp
  simpa using compactSupport_affine_line φ.hasCompactSupport (y, (0 : ℝ)) hv

variable [MeasurableSpace E] [BorelSpace E]

theorem vertical_distribution_second_derivative_of_fiber_hinges
    {ι : Type*} (s : Finset ι) {μ : Measure E} [SigmaFinite μ] {f : E × ℝ → ℝ}
    (hf : LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens (E × ℝ)) (μ.prod volume))
    (a b : E → ℝ) (knot jump : E → ι → ℝ)
    (hfiber : ∀ᵐ y ∂μ, ∀ t : ℝ,
      f (y, t) = a y * t + b y + ∑ i ∈ s, jump y i * max 0 (t - knot y i))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    distributionDirections [((0 : E), (1 : ℝ)), (0, 1)]
      (Distribution.ofFun ⊤ f (μ.prod volume) ⊤) φ =
      ∫ y, ∑ i ∈ s, jump y i * φ (y, knot y i) ∂μ := by
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ) :=
    TestFunction.lineDerivCLM ℝ ((0 : E), (1 : ℝ)) φ
  let χ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ) :=
    TestFunction.lineDerivCLM ℝ ((0 : E), (1 : ℝ)) ψ
  simp only [distributionDirections_cons, distributionDirections_nil,
    Distribution.lineDerivCLM_apply, neg_neg, Distribution.ofFun_apply hf]
  change (∫ x, χ x • f x ∂(μ.prod volume)) = _
  rw [integral_prod _ (χ.integrable_smul hf)]
  apply integral_congr_ae
  filter_upwards [hfiber] with y hy
  have hχ (t : ℝ) : χ (y, t) = deriv (deriv (fun u : ℝ => φ (y, u))) t := by
    rw [show χ (y, t) = deriv (fun u : ℝ => ψ (y, u)) t from
      vertical_test_directional_apply ψ y t]
    congr 1
    exact funext (vertical_test_directional_apply φ y)
  have hC : ContDiff ℝ 2 (fun t : ℝ => φ (y, t)) :=
    (φ.contDiff.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  simpa only [hχ, hy, smul_eq_mul, mul_comm (deriv (deriv (fun u : ℝ => φ (y, u))) _)]
    using integral_affine_finset_hinges_second_derivative s (a y) (b y) (knot y) (jump y)
      (fun u => φ (y, u)) hC (vertical_test_slice_support φ y)

end Product

end Erdos269Proof

end

/- Inlined local module WeightedMinFiber. -/
section




/-! The weighted clock minimum has the finite slope-jump formula on each fiber. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

theorem forcingSubsetMinimum_affine_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (t : ℝ) :
    forcingSubsetMinimum (fun i => a i * t + b i) s = finiteAffineMin s hs a b t := by
  classical
  let phase : ι → ℝ := fun i => a i * t + b i
  have h : (s.image phase).Nonempty := hs.image _
  rw [forcingSubsetMinimum, dite_eq_left h, Finset.min'_eq_inf']
  simpa only [finiteAffineMin, Function.comp_def, id_eq, phase] using Finset.inf'_image h id

noncomputable def affineSubsetSlopeJump {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if hs : s.Nonempty then finiteAffineSlopeJump s hs a b t else 0

theorem forcingSubsetMinimum_affine_hinges {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∃ c d : ℝ, ∀ t : ℝ, forcingSubsetMinimum (fun i => a i * t + b i) s =
      c * t + d + finiteHingeSum (finiteAffineCrossings s a b) (affineSubsetSlopeJump s a b) t := by
  classical
  by_cases hs : s.Nonempty
  · have hj : affineSubsetSlopeJump s a b = finiteAffineSlopeJump s hs a b := by
      funext t
      simp only [affineSubsetSlopeJump, dite_eq_left hs]
    simpa only [forcingSubsetMinimum_affine_eq s hs, hj] using finiteAffineMin_eq_affine_add_hinges s hs a b
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
    exact ⟨0, 0, fun t => by simp [forcingSubsetMinimum, finiteAffineCrossings, finiteHingeSum]⟩

theorem forcingSubsetMinimum_affine_continuous {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Continuous (fun t : ℝ => forcingSubsetMinimum (fun i => a i * t + b i) s) := by
  obtain ⟨c, d, h⟩ := forcingSubsetMinimum_affine_hinges s a b
  simp_rw [h]
  unfold finiteHingeSum
  fun_prop

theorem integral_forcingSubsetMinimum_affine_second_derivative {ι : Type*}
    (s : Finset ι) (a b : ι → ℝ) {f : ℝ → ℝ}
    (hC : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    (∫ t, forcingSubsetMinimum (fun i => a i * t + b i) s * deriv (deriv f) t) =
      ∑ u ∈ finiteAffineCrossings s a b, affineSubsetSlopeJump s a b u * f u := by
  obtain ⟨c, d, h⟩ := forcingSubsetMinimum_affine_hinges s a b
  simp_rw [h, finiteHingeSum]
  exact integral_affine_finset_hinges_second_derivative _ c d id _ f hC hc

theorem integral_forcingWeightedMinimum_affine_second_derivative {ι : Type*}
    (s : Finset ι) (prime a b : ι → ℝ) {f : ℝ → ℝ}
    (hC : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    (∫ t, forcingWeightedMinimum prime (fun i => a i * t + b i) s * deriv (deriv f) t) =
      ∑ S ∈ s.powerset, (∏ i ∈ S, (prime i - 1)) *
        ∑ u ∈ finiteAffineCrossings S a b, affineSubsetSlopeJump S a b u * f u := by
  have hD : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1 + 1) f from hC).deriv'
  have hI (S : Finset ι) : Integrable (fun t =>
      forcingSubsetMinimum (fun i => a i * t + b i) S * deriv (deriv f) t) :=
    Continuous.integrable_of_hasCompactSupport
      ((forcingSubsetMinimum_affine_continuous S a b).mul (hD.continuous_deriv le_rfl))
      hc.deriv.deriv.mul_left
  simp_rw [forcingWeightedMinimum, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun S _ => (hI S).const_mul _)]
  simp_rw [integral_const_mul, integral_forcingSubsetMinimum_affine_second_derivative _ _ _ hC hc]

noncomputable def verticalWeightedMinimum {ι E : Type*} (s : Finset ι) (prime a : ι → ℝ)
    (b : E → ι → ℝ) (x : E × ℝ) : ℝ :=
  forcingWeightedMinimum prime (fun i => a i * x.2 + b x.1 i) s

theorem vertical_distribution_weightedMinimum_second_derivative
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Finset ι) {μ : Measure E} [SigmaFinite μ] (prime a : ι → ℝ) (b : E → ι → ℝ)
    (hf : LocallyIntegrableOn (verticalWeightedMinimum s prime a b)
      (⊤ : TopologicalSpace.Opens (E × ℝ)) (μ.prod volume))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    distributionDirections [((0 : E), (1 : ℝ)), (0, 1)]
      (Distribution.ofFun ⊤ (verticalWeightedMinimum s prime a b) (μ.prod volume) ⊤) φ =
      ∫ y, ∑ S ∈ s.powerset, (∏ i ∈ S, (prime i - 1)) *
        ∑ u ∈ finiteAffineCrossings S a (b y), affineSubsetSlopeJump S a (b y) u * φ (y, u) ∂μ := by
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ) :=
    TestFunction.lineDerivCLM ℝ ((0 : E), (1 : ℝ)) φ
  let χ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ) :=
    TestFunction.lineDerivCLM ℝ ((0 : E), (1 : ℝ)) ψ
  simp only [distributionDirections_cons, distributionDirections_nil,
    Distribution.lineDerivCLM_apply, neg_neg, Distribution.ofFun_apply hf]
  change (∫ x, χ x • verticalWeightedMinimum s prime a b x ∂(μ.prod volume)) = _
  rw [integral_prod _ (χ.integrable_smul hf)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    have hχ (t : ℝ) : χ (y, t) = deriv (deriv (fun u : ℝ => φ (y, u))) t := by
      rw [show χ (y, t) = deriv (fun u : ℝ => ψ (y, u)) t from
        vertical_test_directional_apply ψ y t]
      congr 1
      exact funext (vertical_test_directional_apply φ y)
    have hC : ContDiff ℝ 2 (fun t : ℝ => φ (y, t)) :=
      (φ.contDiff.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    simpa only [verticalWeightedMinimum, hχ, smul_eq_mul, mul_comm (deriv _ _)] using
      integral_forcingWeightedMinimum_affine_second_derivative s prime a (b y)
        hC (vertical_test_slice_support φ y)

end Erdos269Proof

end

/- Inlined local module WeightedMinJumps. -/
section


/-! The actual weighted-order jump is supported exactly on transverse crossings. -/

namespace Erdos269Proof

open Filter Set MeasureTheory
open scoped Topology

noncomputable def affineTransverseCrossings {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Finset ℝ := by
  classical
  exact ((s ×ˢ s).filter (fun p => a p.1 ≠ a p.2)).image
    (fun p => (b p.2 - b p.1) / (a p.1 - a p.2))

theorem affineTransverseCrossings_subset {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    affineTransverseCrossings s a b ⊆ finiteAffineCrossings s a b := by
  classical
  intro t ht
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, he⟩

theorem affineTransverseCrossings_mono {ι : Type*} {s S : Finset ι} (h : s ⊆ S)
    (a b : ι → ℝ) : affineTransverseCrossings s a b ⊆ affineTransverseCrossings S a b := by
  classical
  intro t ht
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp ht
  obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hm
  exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h h₁, h h₂⟩, hne⟩, he⟩

theorem affineSubsetSlopeJump_eq_zero_of_not_mem_crossings {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) {x : ℝ} (hx : x ∉ affineTransverseCrossings s a b) :
    affineSubsetSlopeJump s a b x = 0 := by
  classical
  unfold affineSubsetSlopeJump
  split
  · rename_i hs
    obtain ⟨il, hil, ir, hir, hl, hr, hj, _⟩ := finiteAffineMin_eventually s hs a b x
    rw [hj]
    apply sub_eq_zero.mpr
    by_contra hne
    apply hx
    apply Finset.mem_image.mpr
    refine ⟨(il, ir), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hil, hir⟩, Ne.symm hne⟩, ?_⟩
    change (b ir - b il) / (a il - a ir) = x
    rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm hne))]
    linear_combination hl - hr
  · rfl

noncomputable def forcingWeightedSlopeJump {ι : Type*} (s : Finset ι)
    (prime a b : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ S ∈ s.powerset, (∏ i ∈ S, (prime i - 1)) * affineSubsetSlopeJump S a b t

theorem integral_forcingWeightedMinimum_affine_crossings {ι : Type*}
    (s : Finset ι) (prime a b : ι → ℝ) {f : ℝ → ℝ}
    (hC : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    (∫ t, forcingWeightedMinimum prime (fun i => a i * t + b i) s * deriv (deriv f) t) =
      ∑ u ∈ affineTransverseCrossings s a b, forcingWeightedSlopeJump s prime a b u * f u := by
  classical
  rw [integral_forcingWeightedMinimum_affine_second_derivative s prime a b hC hc]
  have hsum (S : Finset ι) (hS : S ⊆ s) :
      ∑ u ∈ finiteAffineCrossings S a b, affineSubsetSlopeJump S a b u * f u =
        ∑ u ∈ affineTransverseCrossings s a b, affineSubsetSlopeJump S a b u * f u := by
    calc
      _ = ∑ u ∈ affineTransverseCrossings S a b, affineSubsetSlopeJump S a b u * f u := by
        symm
        apply Finset.sum_subset (affineTransverseCrossings_subset S a b)
        intro u _ hu
        rw [affineSubsetSlopeJump_eq_zero_of_not_mem_crossings S a b hu, zero_mul]
      _ = _ := by
        apply Finset.sum_subset (affineTransverseCrossings_mono hS a b)
        intro u _ hu
        rw [affineSubsetSlopeJump_eq_zero_of_not_mem_crossings S a b hu, zero_mul]
  calc
    _ = ∑ S ∈ s.powerset, ∑ u ∈ affineTransverseCrossings s a b,
        ((∏ i ∈ S, (prime i - 1)) * affineSubsetSlopeJump S a b u) * f u := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [hsum S (Finset.mem_powerset.mp hS), Finset.mul_sum]
      simp_rw [mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [forcingWeightedSlopeJump, Finset.sum_mul]

theorem forcingWeightedMinimum_eventually_hinge {ι : Type*} (s : Finset ι)
    (prime a b : ι → ℝ) (x : ℝ) :
    ∃ m : ℝ, ∀ᶠ t in 𝓝 x, forcingWeightedMinimum prime (fun i => a i * t + b i) s =
      forcingWeightedMinimum prime (fun i => a i * x + b i) s +
        m * (t - x) + forcingWeightedSlopeJump s prime a b x * max 0 (t - x) := by
  classical
  have hSubset (S : Finset ι) : ∃ m : ℝ, ∀ᶠ t in 𝓝 x,
      forcingSubsetMinimum (fun i => a i * t + b i) S =
      forcingSubsetMinimum (fun i => a i * x + b i) S + m * (t - x) +
        affineSubsetSlopeJump S a b x * max 0 (t - x) := by
    by_cases hS : S.Nonempty
    · obtain ⟨il, _, ir, _, _, _, hj, hloc⟩ := finiteAffineMin_eventually S hS a b x
      refine ⟨a il, ?_⟩
      simpa only [forcingSubsetMinimum_affine_eq S hS, affineSubsetSlopeJump, dite_eq_left hS, hj]
        using hloc
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
      refine ⟨0, Filter.Eventually.of_forall fun t => ?_⟩
      simp [forcingSubsetMinimum, affineSubsetSlopeJump]
  choose m hm using hSubset
  refine ⟨∑ S ∈ s.powerset, (∏ i ∈ S, (prime i - 1)) * m S, ?_⟩
  have hAll := (Filter.eventually_all_finset s.powerset).mpr (fun S _ => hm S)
  filter_upwards [hAll] with t ht
  simp only [forcingWeightedMinimum, forcingWeightedSlopeJump, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  rw [ht S hS]
  ring

end Erdos269Proof

end

/- Inlined local module WeightedMinWallGraphs. -/
section



/-! Distinct crossing graphs are disjoint off a Haar-null set of transverse base points. -/

namespace Erdos269Proof

open Filter MeasureTheory Set
open scoped Distributions

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def affineCrossingMaps (s : Finset ι) (a : ι → ℝ) (b : ι → E →L[ℝ] ℝ) :
    Finset (E →L[ℝ] ℝ) := by
  classical
  exact ((s ×ˢ s).filter (fun p => a p.1 ≠ a p.2)).image
    (fun p => (a p.1 - a p.2)⁻¹ • (b p.2 - b p.1))

theorem affineCrossingMaps_image_eq (s : Finset ι) (a : ι → ℝ) (b : ι → E →L[ℝ] ℝ)
    (y : E) :
    (affineCrossingMaps s a b).image (fun ℓ => ℓ y) =
      affineTransverseCrossings s a (fun i => b i y) := by
  classical
  simp only [affineCrossingMaps, affineTransverseCrossings, Finset.image_image,
    Function.comp_def, smul_apply, sub_apply, smul_eq_mul, div_eq_inv_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ae_evaluation_injOn_finset_clm (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (maps : Finset (E →L[ℝ] ℝ)) :
    ∀ᵐ y ∂μ, Set.InjOn (fun ℓ : E →L[ℝ] ℝ => ℓ y) ↑maps := by
  have hp (ℓ m : E →L[ℝ] ℝ) (hne : ℓ ≠ m) : ∀ᵐ y ∂μ, ℓ y ≠ m y := by
    let k := (ℓ - m).toLinearMap.ker
    have hneTop : k ≠ ⊤ := by
      intro h
      apply hne
      ext y
      have hy : y ∈ k := h ▸ Submodule.mem_top
      change (ℓ - m) y = 0 at hy
      exact sub_eq_zero.mp hy
    have hnull := Measure.addHaar_submodule μ k hneTop
    rw [ae_iff]
    rw [show {y | ¬ℓ y ≠ m y} = (k : Set E) by
      ext y
      change (¬ ℓ y ≠ m y) ↔ (ℓ - m) y = 0
      simp only [not_not, sub_apply, sub_eq_zero]]
    exact hnull
  have hpair : ∀ᵐ y ∂μ, ∀ ℓ ∈ maps, ∀ m ∈ maps, ℓ y = m y → ℓ = m := by
    rw [Filter.eventually_all_finset]
    intro ℓ hℓ
    rw [Filter.eventually_all_finset]
    intro m hm
    by_cases he : ℓ = m
    · exact Filter.Eventually.of_forall fun _ _ => he
    · exact (hp ℓ m he).mono (fun _ hy hy' => (hy hy').elim)
  exact hpair.mono (fun _ hy ℓ hℓ m hm h => hy ℓ hℓ m hm h)

theorem vertical_distribution_weightedMinimum_wall_graphs
    (s : Finset ι) (μ : Measure E) [Measure.IsAddHaarMeasure μ] (prime a : ι → ℝ)
    (b : ι → E →L[ℝ] ℝ)
    (hf : LocallyIntegrableOn (verticalWeightedMinimum s prime a (fun y i => b i y))
      (⊤ : TopologicalSpace.Opens (E × ℝ)) (μ.prod volume))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    distributionDirections [((0 : E), (1 : ℝ)), (0, 1)]
      (Distribution.ofFun ⊤ (verticalWeightedMinimum s prime a (fun y i => b i y)) (μ.prod volume) ⊤) φ =
      ∫ y, ∑ ℓ ∈ affineCrossingMaps s a b,
        forcingWeightedSlopeJump s prime a (fun i => b i y) (ℓ y) * φ (y, ℓ y) ∂μ := by
  rw [vertical_distribution_weightedMinimum_second_derivative s prime a _ hf φ]
  apply integral_congr_ae
  filter_upwards [ae_evaluation_injOn_finset_clm μ (affineCrossingMaps s a b)] with y hy
  let f : ℝ → ℝ := fun t => φ (y, t)
  have hC : ContDiff ℝ 2 f := (φ.contDiff.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hc : HasCompactSupport f := vertical_test_slice_support φ y
  rw [← integral_forcingWeightedMinimum_affine_second_derivative s prime a (fun i => b i y) hC hc,
    integral_forcingWeightedMinimum_affine_crossings s prime a (fun i => b i y) hC hc,
    ← affineCrossingMaps_image_eq s a b y]
  exact Finset.sum_image hy

end Erdos269Proof

end

/- Inlined local module OrdinaryWallClockGraph. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The physical crossing graph of a clock pair and its rational two-zero-row slice. -/

namespace Erdos269Proof

section ClockForms

variable {r : ℕ}

noncomputable def clockReferencePhaseForm
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref i : Fin r) : clockReferenceSection W ref →L[ℝ] ℝ :=
  (clockWallCovector u i ref).comp (clockReferenceSection W ref).subtypeL

theorem clockReferencePhaseForm_sub
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref i j : Fin r) :
    clockReferencePhaseForm W u ref i - clockReferencePhaseForm W u ref j =
      (clockWallCovector u i j).comp (clockReferenceSection W ref).subtypeL := by
  ext x
  simp only [clockReferencePhaseForm, sub_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, clockWallCovector_apply]
  ring

end ClockForms

section ClockGraph

variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [wallNormed : NormedSpace ℝ E]

variable (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
  (ref : Fin r) (split : clockReferenceSection W ref ≃L[ℝ] E × ℝ)

noncomputable def clockGraphSlope (i : Fin r) : ℝ :=
  transverseWallSlope split (clockReferencePhaseForm W u ref i)

noncomputable def clockGraphOffset (i : Fin r) : E →L[ℝ] ℝ :=
  transverseWallOffset split (clockReferencePhaseForm W u ref i)

noncomputable def clockWallGraph (p q : Fin r) : E →L[ℝ] ℝ :=
  transverseWallGraph split ((clockWallCovector u p q).comp (clockReferenceSection W ref).subtypeL)

theorem clockWallGraph_eq_crossing (p q : Fin r) :
    clockWallGraph W u ref split p q =
      (clockGraphSlope W u ref split p - clockGraphSlope W u ref split q)⁻¹ •
        (clockGraphOffset W u ref split q - clockGraphOffset W u ref split p) := by
  rw [clockWallGraph, ← clockReferencePhaseForm_sub, transverseWallGraph_sub]
  rfl

theorem clockWallGraph_mem_crossingMaps (labels : Finset (Fin r)) {p q : Fin r}
    (hp : p ∈ labels) (hq : q ∈ labels)
    (htrans : clockGraphSlope W u ref split p ≠ clockGraphSlope W u ref split q) :
    clockWallGraph W u ref split p q ∈
      affineCrossingMaps labels (clockGraphSlope W u ref split) (clockGraphOffset W u ref split) := by
  classical
  unfold affineCrossingMaps
  apply Finset.mem_image.mpr
  refine ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, htrans⟩, ?_⟩
  exact (clockWallGraph_eq_crossing W u ref split p q).symm

theorem clockWallGraph_transverse {p q : Fin r}
    (htrans : clockGraphSlope W u ref split p ≠ clockGraphSlope W u ref split q) :
    transverseWallSlope split
      ((clockWallCovector u p q).comp (clockReferenceSection W ref).subtypeL) ≠ 0 := by
  rw [← clockReferencePhaseForm_sub]
  change (clockReferencePhaseForm W u ref p - clockReferencePhaseForm W u ref q)
    (split.symm (0, 1)) ≠ 0
  rw [sub_apply]
  exact sub_ne_zero.mpr htrans

variable (p q : Fin r) (hu : u ∈ W) (hs : ∀ i, 0 < u i)

/-- The map identifying the rational slice with the crossing graph in product coordinates. -/
noncomputable def clockWallGraphLift : coordinateZeroSubspace W {p, q} →L[ℝ] E × ℝ :=
  split.toContinuousLinearMap.comp
    ((clockReferenceWall W u ref p q).subtypeL.comp
      (clockWallSliceToReference W u ref p q hu (hs ref).ne' (hs p).ne' (hs q).ne').toContinuousLinearMap)

/-- The first coordinate of the crossing graph is a continuous linear equivalence. -/
noncomputable def clockWallGraphBaseEquiv
    (htrans : clockGraphSlope W u ref split p ≠ clockGraphSlope W u ref split q) :
    coordinateZeroSubspace W {p, q} ≃L[ℝ] E :=
  (clockWallSliceToReference W u ref p q hu (hs ref).ne' (hs p).ne' (hs q).ne').trans
    (transverseWallBaseEquiv split
      ((clockWallCovector u p q).comp (clockReferenceSection W ref).subtypeL)
      (clockWallGraph_transverse W u ref split htrans))

theorem clockWallGraphLift_eq_graph
    (htrans : clockGraphSlope W u ref split p ≠ clockGraphSlope W u ref split q)
    (x : coordinateZeroSubspace W {p, q}) :
    let e := clockWallGraphBaseEquiv W u ref split p q hu hs htrans
    clockWallGraphLift W u ref split p q hu hs x = (e x, clockWallGraph W u ref split p q (e x)) :=
  transverseWallBaseEquiv_graph split
    ((clockWallCovector u p q).comp (clockReferenceSection W ref).subtypeL)
    (clockWallGraph_transverse W u ref split htrans) _

theorem clockWallGraphLift_injective :
    Function.Injective (clockWallGraphLift W u ref split p q hu hs) :=
  split.injective.comp (Subtype.val_injective.comp
    (clockWallSliceToReference W u ref p q hu (hs ref).ne' (hs p).ne' (hs q).ne').injective)

noncomputable def clockWallGraphValue (y : E) (i : Fin r) : ℝ :=
  clockGraphSlope W u ref split i * clockWallGraph W u ref split p q y +
    clockGraphOffset W u ref split i y

/-- Every difference of affine graph values is the corresponding normalized difference
in the same rational slice. -/
theorem clockWallGraph_value_sub
    (htrans : clockGraphSlope W u ref split p ≠ clockGraphSlope W u ref split q)
    (y : E) (i j : Fin r) :
    let e := clockWallGraphBaseEquiv W u ref split p q hu hs htrans
    let x : EuclideanSpace ℝ (Fin r) := e.symm y
    clockWallGraphValue W u ref split p q y i - clockWallGraphValue W u ref split p q y j =
      x i / u i - x j / u j := by
  let e := clockWallGraphBaseEquiv W u ref split p q hu hs htrans
  let z := e.symm y
  let x := clockWallSliceToReference W u ref p q hu (hs ref).ne' (hs p).ne' (hs q).ne' z
  have hsplit : split x = (y, clockWallGraph W u ref split p q y) := by
    have h := clockWallGraphLift_eq_graph W u ref split p q hu hs htrans z
    change split (x : clockReferenceSection W ref) = (e z, clockWallGraph W u ref split p q (e z)) at h
    simpa only [z, ContinuousLinearEquiv.apply_symm_apply] using h
  have hsymm : split.symm (y, clockWallGraph W u ref split p q y) = (x : clockReferenceSection W ref) :=
    split.symm_apply_eq.mpr hsplit.symm
  have hv (k : Fin r) :
      clockWallGraphValue W u ref split p q y k = clockReferencePhaseForm W u ref k x := by
    have h := transverseWall_eval split (clockReferencePhaseForm W u ref k) y
      (clockWallGraph W u ref split p q y)
    rw [hsymm] at h
    exact h.symm
  dsimp only
  rw [hv i, hv j, ← sub_apply, clockReferencePhaseForm_sub, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  change clockWallCovector u i j
    (clockWallSliceToReference W u ref p q hu (hs ref).ne' (hs p).ne' (hs q).ne' z) =
    (z : EuclideanSpace ℝ (Fin r)) i / u i - (z : EuclideanSpace ℝ (Fin r)) j / u j
  rw [clockWallSliceToReference_apply_coe, clockWallCovector_apply_reference u _
    (hs i).ne' (hs j).ne', clockWallCovector_apply]

/-- Comparing a label with the graph pair's first label gives its single rational coordinate. -/
theorem clockWallGraph_value_sub_anchor
    (htrans : clockGraphSlope W u ref split p ≠ clockGraphSlope W u ref split q)
    (y : E) (i : Fin r) :
    let x : EuclideanSpace ℝ (Fin r) := (clockWallGraphBaseEquiv W u ref split p q hu hs htrans).symm y
    clockWallGraphValue W u ref split p q y i - clockWallGraphValue W u ref split p q y p =
      x i / u i := by
  let z := (clockWallGraphBaseEquiv W u ref split p q hu hs htrans).symm y
  have hp := ((mem_coordinateZeroSubspace W {p, q} _).mp z.property).2 p (by simp)
  have hv := clockWallGraph_value_sub W u ref split p q hu hs htrans y i p
  dsimp only at hv ⊢
  change (z : EuclideanSpace ℝ (Fin r)) p = 0 at hp
  change clockWallGraphValue W u ref split p q y i - clockWallGraphValue W u ref split p q y p =
    (z : EuclideanSpace ℝ (Fin r)) i / u i - (z : EuclideanSpace ℝ (Fin r)) p / u p at hv
  rwa [hp, zero_div, sub_zero] at hv

/-- The same coordinate sign test works for any anchor tied with p at the graph point. -/
theorem clockWallGraph_anchor_signs
    (htrans : clockGraphSlope W u ref split p ≠ clockGraphSlope W u ref split q)
    (y : E) (i k : Fin r)
    (htie : clockWallGraphValue W u ref split p q y k = clockWallGraphValue W u ref split p q y p) :
    let x : EuclideanSpace ℝ (Fin r) := (clockWallGraphBaseEquiv W u ref split p q hu hs htrans).symm y
    (clockWallGraphValue W u ref split p q y k < clockWallGraphValue W u ref split p q y i ↔ 0 < x i) ∧
    (clockWallGraphValue W u ref split p q y i = clockWallGraphValue W u ref split p q y k ↔ x i = 0) := by
  let z := (clockWallGraphBaseEquiv W u ref split p q hu hs htrans).symm y
  have hv := clockWallGraph_value_sub_anchor W u ref split p q hu hs htrans y i
  dsimp only at hv ⊢
  rw [htie]
  constructor
  · rw [← sub_pos, hv, div_pos_iff_of_pos_right (hs i)]
  · rw [← sub_eq_zero, hv]
    simp [div_eq_zero_iff, (hs i).ne']

end ClockGraph

end Erdos269Proof



end

/- Inlined local module OrdinaryWallHaarChart. -/
section




/-! Coordinate Haar normalization and the determinant of a full-dimensional ray chart. -/

namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

theorem positiveOrthantMeasure_eq_restrict_volume (d : ℕ) :
    positiveOrthantMeasure d =
      (volume : Measure (Fin d → ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ioi (0 : ℝ)) := by
  exact (Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ))
    (fun _ => Set.Ioi (0 : ℝ))).symm

section BasisHaar

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

noncomputable def coneHaarConversion (b : Module.Basis (Fin d) ℝ V) (μ : Measure V) : ℝ :=
  (μ b.parallelepiped).toReal

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem coneHaarConversion_pos (b : Module.Basis (Fin d) ℝ V) (μ : Measure V)
    [IsAddHaarMeasure μ] : 0 < coneHaarConversion b μ := by
  exact ENNReal.toReal_pos
    (measure_pos_of_nonempty_interior μ b.parallelepiped.interior_nonempty').ne'
    (b.parallelepiped.isCompact.measure_ne_top (μ := μ))

theorem measure_eq_coneHaarConversion_smul (b : Module.Basis (Fin d) ℝ V) (μ : Measure V)
    [IsAddHaarMeasure μ] :
    μ = ENNReal.ofReal (coneHaarConversion b μ) • b.addHaar := by
  rw [coneHaarConversion, ENNReal.ofReal_toReal (b.parallelepiped.isCompact.measure_ne_top (μ := μ))]
  simpa only [Module.Basis.addHaar_def] using addHaarMeasure_unique μ b.parallelepiped

theorem basis_addHaar_map_volume (b : Module.Basis (Fin d) ℝ V) :
    Measure.map b.equivFunL.symm volume = b.addHaar := by
  let e : (Fin d → ℝ) ≃L[ℝ] V := b.equivFunL.symm
  have hstandard : (Pi.basisFun ℝ (Fin d)).addHaar = volume := by
    rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]
  have hmap : (Pi.basisFun ℝ (Fin d)).map e.toLinearEquiv = b := by
    ext i
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    change b.equivFun.symm (Pi.single i (1 : ℝ)) = b i
    rw [b.equivFun_symm_apply]
    simp [Pi.single_apply, ite_smul]
  rw [← hstandard, Module.Basis.map_addHaar, hmap]

theorem basis_addHaar_change_basis (b a : Module.Basis (Fin d) ℝ V) :
    b.addHaar = ENNReal.ofReal |b.det a| • a.addHaar := by
  calc
    b.addHaar = b.addHaar a.parallelepiped • a.addHaar := by
      simpa only [Module.Basis.addHaar_def] using addHaarMeasure_unique b.addHaar a.parallelepiped
    _ = _ := by rw [Module.Basis.coe_parallelepiped, Measure.addHaar_parallelepiped]

/-- Restricted Haar measure on a full-dimensional open simplicial cone has Jacobian
the absolute determinant of its rays in the chosen common basis. -/
theorem basis_addHaar_restrict_simplicialCone (b : Module.Basis (Fin d) ℝ V)
    (ray : Fin d → V) (h : LinearIndependent ℝ ray) :
    b.addHaar.restrict
      (simplicialConeParameter 0 ray '' (Set.univ.pi fun _ => Set.Ioi (0 : ℝ))) =
      ENNReal.ofReal |b.det ray| • simplicialConeMeasure 0 ray := by
  have hd : Fintype.card (Fin d) = Module.finrank ℝ V := by
    rw [Module.finrank_eq_card_basis b]
  let a := basisOfLinearIndependentOfCardEqFinrank' ray h hd
  have ha : (⇑a : Fin d → V) = ray := coe_basisOfLinearIndependentOfCardEqFinrank' ray h hd
  have he : (⇑a.equivFunL.symm : (Fin d → ℝ) → V) = simplicialConeParameter 0 ray := by
    funext c
    change a.equivFun.symm c = _
    rw [a.equivFun_symm_apply, ha]
    simp [simplicialConeParameter, Fintype.linearCombination_apply]
  have hma : a.addHaar = Measure.map (simplicialConeParameter 0 ray) volume := by
    rw [← he, basis_addHaar_map_volume]
  have hinj := (simplicialConeParameter_isClosedEmbedding 0 h).measurableEmbedding
  rw [basis_addHaar_change_basis b a, Measure.restrict_smul, ha, hma, hinj.restrict_map,
    Set.preimage_image_eq _ hinj.injective, ← positiveOrthantMeasure_eq_restrict_volume,
    simplicialConeMeasure]

end BasisHaar

end Erdos269Proof


end

/- Inlined local module OrdinaryWallGraphHaar. -/
section


/-! Pull base Haar back to the rational slice without changing the graph measure. -/

namespace Erdos269Proof

open Set MeasureTheory

section GraphMap

variable {R E : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def transverseGraphMap (g : E →L[ℝ] ℝ) : E →L[ℝ] E × ℝ :=
  (ContinuousLinearMap.id ℝ E).prod g

theorem transverseGraphMap_apply (g : E →L[ℝ] ℝ) (y : E) :
    transverseGraphMap g y = (y, g y) := rfl

variable [MeasurableSpace R] [BorelSpace R] [MeasurableSpace E] [BorelSpace E]

noncomputable def wallGraphPullback (e : R ≃L[ℝ] E) (μ : Measure E) : Measure R :=
  Measure.map e.symm μ

theorem wallGraphPullback_isAddHaarMeasure (e : R ≃L[ℝ] E) (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] : Measure.IsAddHaarMeasure (wallGraphPullback e μ) :=
  e.symm.isAddHaarMeasure_map μ

theorem wallGraphPullback_map_base (e : R ≃L[ℝ] E) (μ : Measure E) :
    Measure.map e (wallGraphPullback e μ) = μ := by
  rw [wallGraphPullback, Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
  have he : (e : R → E) ∘ (e.symm : E → R) = id := funext e.apply_symm_apply
  rw [he, Measure.map_id]

theorem wallGraphPullback_restrict (e : R ≃L[ℝ] E) (μ : Measure E) (C : Set R) :
    (wallGraphPullback e μ).restrict C = Measure.map e.symm (μ.restrict (e '' C)) := by
  have hEmb : MeasurableEmbedding (e.symm : E → R) := e.symm.toHomeomorph.measurableEmbedding
  rw [wallGraphPullback, hEmb.restrict_map,
    ← e.image_eq_preimage_symm C]

/-- The graph map sends the pulled-back wall measure to exactly the graph of base Haar. -/
theorem wallGraphPullback_map_graph (e : R ≃L[ℝ] E) (μ : Measure E) (g : E →L[ℝ] ℝ)
    (j : R →L[ℝ] E × ℝ) (hj : ∀ x, j x = (e x, g (e x))) :
    Measure.map j (wallGraphPullback e μ) = Measure.map (transverseGraphMap g) μ := by
  rw [wallGraphPullback, Measure.map_map j.continuous.measurable e.symm.continuous.measurable]
  have h : (j : R → E × ℝ) ∘ (e.symm : E → R) = transverseGraphMap g := by
    funext y
    simp [Function.comp_apply, hj, transverseGraphMap_apply]
  rw [h]

/-- Restricting the wall to a cell is exactly restricting the transverse base to its image. -/
theorem wallGraphPullback_map_graph_restrict (e : R ≃L[ℝ] E) (μ : Measure E) (g : E →L[ℝ] ℝ)
    (j : R →L[ℝ] E × ℝ) (hj : ∀ x, j x = (e x, g (e x))) (C : Set R) :
    Measure.map j ((wallGraphPullback e μ).restrict C) =
      Measure.map (transverseGraphMap g) (μ.restrict (e '' C)) := by
  rw [wallGraphPullback_restrict]
  exact wallGraphPullback_map_graph e (μ.restrict (e '' C)) g j hj

/-- Pulling back base Haar also gives the exact change of test-function pairing. -/
theorem wallGraphPullback_integral_restrict (e : R ≃L[ℝ] E) (μ : Measure E)
    (C : Set R) (f : R → ℝ) :
    (∫ x in C, f x ∂wallGraphPullback e μ) = ∫ y in e '' C, f (e.symm y) ∂μ := by
  have hEmb : MeasurableEmbedding (e.symm : E → R) := e.symm.toHomeomorph.measurableEmbedding
  rw [wallGraphPullback_restrict, hEmb.integral_map]

/-- The single chart-conversion scalar on the rational slice is the base Haar conversion
in the image of that chart. -/
theorem coneHaarConversion_wallGraphPullback {d : ℕ}
    (e : R ≃L[ℝ] E) (μ : Measure E) (b : Module.Basis (Fin d) ℝ R) :
    coneHaarConversion b (wallGraphPullback e μ) =
      coneHaarConversion (b.map e.toLinearEquiv) μ := by
  unfold coneHaarConversion wallGraphPullback
  have hEmb : MeasurableEmbedding (e.symm : E → R) := e.symm.toHomeomorph.measurableEmbedding
  rw [hEmb.map_apply,
    ← e.image_eq_preimage_symm (b.parallelepiped : Set R)]
  have h : (e : R → E) '' (b.parallelepiped : Set R) =
      ((b.map e.toLinearEquiv).parallelepiped : Set E) :=
    congrArg (fun K : TopologicalSpace.PositiveCompacts E => (K : Set E))
      (b.parallelepiped_map e.toLinearEquiv).symm
  rw [h]

end GraphMap

end Erdos269Proof


end

/- Inlined local module OrdinaryWallPullingChart. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The strictly positive coefficient chart agrees with the cone measure parameterization. -/

namespace Erdos269Proof

open Set

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem pullingFace_simplicialConeParameter_apply (ray : Fin n → V)
    (S : Finset (Fin n)) (c : Fin S.card → ℝ) :
    simplicialConeParameter (0 : V) (pullingFaceRayList ray S) c =
      ∑ i : S, c (S.equivFin i) • ray i := by
  simp only [simplicialConeParameter, zero_add, Fintype.linearCombination_apply]
  simpa [pullingFaceRayList] using
    (S.equivFin.symm.sum_comp (fun i : S => c (S.equivFin i) • ray i))

/-- The relative-interior pieces are exactly the images of positive orthants used for the
simplicial cone distributions. -/
theorem pullingFaceRelativeInterior_eq_simplicialConeParameter_image (ray : Fin n → V)
    {S : Finset (Fin n)} (hS : S ∈ pullingFaces ray) :
    pullingFaceRelativeInterior ray S =
      simplicialConeParameter (0 : V) (pullingFaceRayList ray S) ''
        ((Set.univ : Set (Fin S.card)).pi (fun _ => Set.Ioi (0 : ℝ))) := by
  classical
  ext x
  rw [mem_pullingFaceRelativeInterior_iff ray S (pullingFaces_linearIndependent ray hS)]
  constructor
  · rintro ⟨a, ha, hsup⟩
    let c (j : Fin S.card) : ℝ := a (S.equivFin.symm j : S)
    refine ⟨c, fun j _ => ?_, ?_⟩
    · have hj : (S.equivFin.symm j).val ∈ pullingSupport a :=
        hsup.symm ▸ (S.equivFin.symm j).property
      exact (mem_pullingSupport a _).mp hj
    · have hzero := fun i hi => pulling_coefficients_eq_zero_outside ha.1 hsup.le (i := i) hi
      rw [pullingFace_simplicialConeParameter_apply]
      simpa [c] using (pullingExpansion_restrict ray S a hzero).symm.trans ha.2
  · rintro ⟨c, hc, rfl⟩
    let a (i : Fin n) : ℝ := if hi : i ∈ S then c (S.equivFin ⟨i, hi⟩) else 0
    have hpos (i : S) : 0 < c (S.equivFin i) := hc _ (Set.mem_univ _)
    have hzero (i : Fin n) (hi : i ∉ S) : a i = 0 := by simp [a, hi]
    refine ⟨a, ⟨fun i => ?_, ?_⟩, ?_⟩
    · by_cases hi : i ∈ S
      · simpa [a, hi] using (hpos ⟨i, hi⟩).le
      · rw [hzero i hi]
    · rw [pullingExpansion_restrict ray S a hzero, pullingFace_simplicialConeParameter_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [show a i = c (S.equivFin i) from dite_eq_left i.property]
    · ext i
      rw [mem_pullingSupport]
      by_cases hi : i ∈ S
      · simp [a, hi, hpos ⟨i, hi⟩]
      · simp [a, hi]

/-- Normalizing a bounded integer ray to the signed coordinate section yields a rational point
with a uniformly bounded positive common denominator. -/
theorem coordinatePullingSection_bounded_rational_vertex {r : ℕ} {sign : Fin r → ℝ}
    (hs : ∀ i, sign i ≠ 0) {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    (z : Fin r → ℤ) (hz : z ≠ 0) (hzK : integerEuclideanCast r z ∈ coordinateSignCone W sign)
    {H : ℝ} (hH : ∀ i, |(z i : ℝ)| ≤ H) :
    ∃ q : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ (r : ℝ) * H ∧
      coordinatePullingSection sign (integerEuclideanCast r z) = q ∧
      ∀ i, ((coordinatePullingSection sign (integerEuclideanCast r z))⁻¹ •
          integerEuclideanCast r z) i = ((((z i : ℚ) / (q : ℚ)) : ℚ) : ℝ) := by
  let q : ℤ := ∑ i, if 0 < sign i then z i else -z i
  have hq : coordinatePullingSection sign (integerEuclideanCast r z) = (q : ℝ) :=
    coordinatePullingSection_integer sign z
  have hne : integerEuclideanCast r z ≠ 0 := fun h =>
    hz ((integerEuclideanCast_injective r) (h.trans (map_zero _).symm))
  have hpos := coordinatePullingSection_pos hs hzK hne
  rw [hq] at hpos
  have hpos' : (0 : ℤ) < q := by exact_mod_cast hpos
  have hqbound : (q : ℝ) ≤ (r : ℝ) * H := by
    rw [← hq, coordinatePullingSection_eq_sum_abs hs hzK]
    calc
      _ ≤ ∑ _i : Fin r, H := Finset.sum_le_sum (fun i _ => hH i)
      _ = _ := by simp
  refine ⟨q, by omega, hqbound, hq, fun i => ?_⟩
  rw [hq, PiLp.smul_apply, smul_eq_mul]
  push_cast
  change (q : ℝ)⁻¹ * (z i : ℝ) = (z i : ℝ) / (q : ℝ)
  rw [div_eq_mul_inv, mul_comm]

end Erdos269Proof

end

/- Inlined local module OrdinaryWallHaarPartition. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Haar restriction to a finite pulling subdivision and its null lower-dimensional spans. -/

namespace Erdos269Proof

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {n d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def pullingTopFaces (ray : Fin n → V) (d : ℕ) : Finset (Finset (Fin n)) :=
  (pullingFaces ray).filter (fun S => S.card = d)

theorem pullingTopFace_mem (ray : Fin n → V) (S : pullingTopFaces ray d) :
    S.val ∈ pullingFaces ray :=
  (Finset.mem_filter.mp S.property).1

theorem pullingTopFace_card (ray : Fin n → V) (S : pullingTopFaces ray d) :
    S.val.card = d :=
  (Finset.mem_filter.mp S.property).2

noncomputable def pullingTopFaceBasis (ray : Fin n → V) (b : Module.Basis (Fin d) ℝ V)
    (S : pullingTopFaces ray d) : Module.Basis (Fin S.val.card) ℝ V :=
  b.reindex (finCongr (pullingTopFace_card ray S).symm)

noncomputable def pullingTopFaceWeight [MeasurableSpace V] [BorelSpace V]
    (ray : Fin n → V) (b : Module.Basis (Fin d) ℝ V) (μ : Measure V)
    (S : pullingTopFaces ray d) : ℝ :=
  coneHaarConversion b μ *
    |(pullingTopFaceBasis ray b S).det (pullingFaceRayList ray S.val)|

section Haar

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem pullingFaceLowerSpan_haar_null
    (ray : Fin n → V) (μ : Measure V) [IsAddHaarMeasure μ]
    {S : Finset (Fin n)} (hS : S ∈ pullingFaces ray) (hlt : S.card < Module.finrank ℝ V) :
    μ (pullingFaceSpan ray S : Set V) = 0 := by
  apply Measure.addHaar_submodule μ
  intro h
  have heq := pullingFaceSpan_finrank ray S (pullingFaces_linearIndependent ray hS)
  rw [h, finrank_top] at heq
  omega

/-- Relative interiors of the full-dimensional pulling cones are a disjoint measurable
Haar partition of the hull, up to finitely many null lower-dimensional spans. -/
theorem pullingHaar_restrict_partition
    (ray : Fin n → V) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ i, 0 < ℓ (ray i))
    (b : Module.Basis (Fin d) ℝ V) (μ : Measure V) [IsAddHaarMeasure μ] :
    μ.restrict (PointedCone.hull ℝ (Set.range ray) : Set V) =
      ∑ S : pullingTopFaces ray d, μ.restrict (pullingFaceRelativeInterior ray S.val) := by
  classical
  have hdim : Module.finrank ℝ V = d := by simpa using Module.finrank_eq_card_basis b
  let Low := (pullingFaces ray).filter (fun S => S.card < d)
  let bad : Set V := ⋃ S : Low, (pullingFaceSpan ray S.val : Set V)
  have hNull : μ bad = 0 := by
    apply measure_iUnion_null
    intro S
    rcases Finset.mem_filter.mp S.property with ⟨hS, hcard⟩
    exact pullingFaceLowerSpan_haar_null ray μ hS (by rwa [hdim])
  have hAE : (PointedCone.hull ℝ (Set.range ray) : Set V) =ᵐ[μ]
      (⋃ S : pullingTopFaces ray d, pullingFaceRelativeInterior ray S.val) := by
    have hb : ∀ᵐ x ∂μ, x ∉ bad := by
      rw [ae_iff]
      simpa using hNull
    filter_upwards [hb] with x hx
    change (x ∈ PointedCone.hull ℝ (Set.range ray)) ↔ _
    simp only [Set.mem_iUnion]
    constructor
    · intro h
      have hcover := pullingFaces_interior_or_lower_span ray ℓ hℓ
        (W := ⊤) (fun _ => Submodule.mem_top) h
      rw [finrank_top, hdim] at hcover
      rcases hcover with ⟨S, hS, hSd, hxi⟩ | ⟨S, hS, hSd, hxi⟩
      · exact ⟨⟨S, Finset.mem_filter.mpr ⟨hS, hSd⟩⟩, hxi⟩
      · exact (hx (Set.mem_iUnion.mpr ⟨⟨S, Finset.mem_filter.mpr ⟨hS, hSd⟩⟩, hxi⟩)).elim
    · rintro ⟨S, hxi⟩
      have hS := pullingTopFace_mem ray S
      obtain ⟨c, hc, hsup⟩ := (mem_pullingFaceRelativeInterior_iff ray S.val
        (pullingFaces_linearIndependent ray hS) x).mp hxi
      have hmem := (mem_pullingFaceCone_iff ray S.val x).mpr ⟨c, hc, hsup.le⟩
      change x ∈ (PointedCone.hull ℝ (Set.range ray) : Set V)
      rw [pullingFaces_cover ray ℓ hℓ]
      exact Set.mem_iUnion.mpr ⟨S.val, Set.mem_iUnion.mpr ⟨hS, hmem⟩⟩
  have hdisj : Pairwise fun S T : pullingTopFaces ray d =>
      Disjoint (pullingFaceRelativeInterior ray S.val) (pullingFaceRelativeInterior ray T.val) :=
    fun S T h => pullingFaces_relativeInterior_disjoint ray
      (pullingTopFace_mem ray S) (pullingTopFace_mem ray T) (fun heq => h (Subtype.ext heq))
  have hm (S : pullingTopFaces ray d) : MeasurableSet (pullingFaceRelativeInterior ray S.val) := by
    have hS := pullingTopFace_mem ray S
    rw [pullingFaceRelativeInterior_eq_simplicialConeParameter_image ray hS]
    exact (simplicialConeParameter_isClosedEmbedding 0
      (pullingFaceRayList_linearIndependent ray hS)).measurableEmbedding.measurableSet_image.mpr
      (MeasurableSet.univ_pi (fun _ => measurableSet_Ioi))
  rw [Measure.restrict_congr_set hAE, Measure.restrict_iUnion hdisj hm, Measure.sum_fintype]

theorem pullingHaar_restrict_topFace
    (ray : Fin n → V) (b : Module.Basis (Fin d) ℝ V) (μ : Measure V) [IsAddHaarMeasure μ]
    (S : pullingTopFaces ray d) :
    μ.restrict (pullingFaceRelativeInterior ray S.val) =
      ENNReal.ofReal (pullingTopFaceWeight ray b μ S) • simplicialConeMeasure 0
        (pullingFaceRayList ray S.val) := by
  let bS := pullingTopFaceBasis ray b S
  have hbS : bS.addHaar = b.addHaar := Module.Basis.addHaar_reindex _
    (finCongr (pullingTopFace_card ray S).symm)
  have hS := pullingTopFace_mem ray S
  have hri := pullingFaceRelativeInterior_eq_simplicialConeParameter_image ray hS
  have hbase := basis_addHaar_restrict_simplicialCone bS _
    (pullingFaceRayList_linearIndependent ray hS)
  rw [← hri] at hbase
  conv_lhs =>
    rw [measure_eq_coneHaarConversion_smul b μ, Measure.restrict_smul, ← hbS, hbase,
      smul_smul, ← ENNReal.ofReal_mul (coneHaarConversion_pos b μ).le]
  rfl

/-- The exact Haar measure decomposition with one common conversion and an absolute
coordinate-ray determinant for each full-dimensional term. -/
theorem pullingHaar_restrict_eq_sum_cones
    (ray : Fin n → V) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ i, 0 < ℓ (ray i))
    (b : Module.Basis (Fin d) ℝ V) (μ : Measure V) [IsAddHaarMeasure μ] :
    μ.restrict (PointedCone.hull ℝ (Set.range ray) : Set V) =
      ∑ S : pullingTopFaces ray d,
        ENNReal.ofReal (pullingTopFaceWeight ray b μ S) •
          simplicialConeMeasure 0 (pullingFaceRayList ray S.val) := by
  rw [pullingHaar_restrict_partition ray ℓ hℓ b μ]
  exact Finset.sum_congr rfl (fun S _ => pullingHaar_restrict_topFace ray b μ S)

end Haar

end Erdos269Proof


end

/- Inlined local module ConePointDerivative. -/
section



/-! A product of all ray derivatives sends a finite cone combination to point distributions. -/

namespace Erdos269Proof

open Set
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem distributionDirections_isVanishingOn (vs : List E)
    {T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)} {s : Set E}
    (hT : Distribution.IsVanishingOn T s) :
    Distribution.IsVanishingOn (distributionDirections vs T) s := by
  induction vs generalizing T with
  | nil => simpa only [distributionDirections_nil]
  | cons v vs ih =>
    rw [distributionDirections_cons]
    exact ih (hT.lineDerivOp v)

theorem distributionDirections_delta_apply_eq_zero (vs : List E) (x : E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) (hx : x ∉ tsupport φ) :
    distributionDirections vs (Distribution.delta x : 𝓓'(⊤, ℝ)) φ = 0 := by
  apply distributionDirections_isVanishingOn vs (Distribution.isVanishingOn_delta x)
  exact subset_compl_singleton_iff.mpr hx

section Cone

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem distributionDirections_cone_to_point {n : ℕ}
    (x : E) {ray : Fin n → E} (h : LinearIndependent ℝ ray)
    {directions rest : List E} (hperm : directions.Perm (List.ofFn ray ++ rest)) :
    distributionDirections directions (simplicialConeDistribution x ray) =
      distributionDirections rest (Distribution.delta x : 𝓓'(⊤, ℝ)) := by
  rw [distributionDirections_perm hperm, distributionDirections_append,
    distributionDirections_ofFn, simplicialConeDistribution_derivative_all x h]

theorem distributionDirections_cone_sum_to_points {κ : Type*} (cones : Finset κ)
    (dim : κ → ℕ) (vertex : κ → E) (ray : ∀ c, Fin (dim c) → E) (weight : κ → ℝ)
    (directions : List E) (rest : κ → List E)
    (hlinear : ∀ c ∈ cones, LinearIndependent ℝ (ray c))
    (hperm : ∀ c ∈ cones, directions.Perm (List.ofFn (ray c) ++ rest c)) :
    distributionDirections directions (∑ c ∈ cones, weight c • simplicialConeDistribution (vertex c) (ray c)) =
      ∑ c ∈ cones, weight c • distributionDirections (rest c) (Distribution.delta (vertex c) : 𝓓'(⊤, ℝ)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun c hc => ?_)
  erw [map_smul, distributionDirections_cone_to_point (vertex c) (hlinear c hc) (hperm c hc)]

theorem distributionDirections_cone_sum_vanishes_away {κ : Type*} (cones : Finset κ)
    (dim : κ → ℕ) (vertex : κ → E) (ray : ∀ c, Fin (dim c) → E) (weight : κ → ℝ)
    (directions : List E) (rest : κ → List E)
    (hlinear : ∀ c ∈ cones, LinearIndependent ℝ (ray c))
    (hperm : ∀ c ∈ cones, directions.Perm (List.ofFn (ray c) ++ rest c))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) (hφ : ∀ c ∈ cones, vertex c ∉ tsupport φ) :
    distributionDirections directions (∑ c ∈ cones, weight c • simplicialConeDistribution (vertex c) (ray c)) φ = 0 := by
  rw [distributionDirections_cone_sum_to_points cones dim vertex ray weight directions rest hlinear hperm]
  simp only [sum_apply, smul_apply]
  exact Finset.sum_eq_zero (fun c hc => by
    rw [distributionDirections_delta_apply_eq_zero _ _ φ (hφ c hc), smul_zero])

end Cone

end Erdos269Proof

end

/- Inlined local module PointDistributionSymbol. -/
section



/-! The polynomial symbol of a constant-coefficient point distribution. -/

namespace Erdos269Proof

open Filter
open scoped Distributions Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem translated_exponential_fderiv (a : E →L[ℝ] ℝ) (x y v : E) (c : ℝ) :
    fderiv ℝ (fun z => c * Real.exp (a (z - x))) y v =
      (c * a v) * Real.exp (a (y - x)) := by
  have h₁ : HasFDerivAt (fun z => a (z - x)) a y := by
    simpa only [map_sub] using (a.hasFDerivAt (x := y)).sub_const (a x)
  rw [(h₁.exp.const_mul c).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem local_exponential_direction (a : E →L[ℝ] ℝ) (x v : E) (c : ℝ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (hφ : (φ : E → ℝ) =ᶠ[𝓝 x] fun y => c * Real.exp (a (y - x))) :
    ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(⊤, ℝ)) : E → ℝ) =ᶠ[𝓝 x]
      fun y => (c * a v) * Real.exp (a (y - x)) := by
  filter_upwards [hφ.fderiv (𝕜 := ℝ)] with y hy
  rw [testFunction_directional_apply, hy, translated_exponential_fderiv]

theorem pointDistribution_exponential_symbol (a : E →L[ℝ] ℝ) (x : E) (vs : List E)
    (c : ℝ) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (hφ : (φ : E → ℝ) =ᶠ[𝓝 x] fun y => c * Real.exp (a (y - x))) :
    distributionDirections vs (Distribution.delta x : 𝓓'(⊤, ℝ)) φ =
      ((-1 : ℝ) ^ vs.length) * c * (vs.map (fun v => a v)).prod := by
  induction vs generalizing c φ with
  | nil =>
    rw [distributionDirections_nil, Distribution.delta_apply]
    simpa using hφ.eq_of_nhds
  | cons v vs ih =>
    have hperm : (v :: vs).Perm (vs ++ [v]) := by
      change ([v] ++ vs).Perm (vs ++ [v])
      exact List.perm_append_comm
    rw [distributionDirections_perm hperm, distributionDirections_append,
      distributionDirections_cons, distributionDirections_nil, Distribution.lineDerivCLM_apply,
      ih (c * a v) _ (local_exponential_direction a x v c φ hφ)]
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    ring

theorem pointDistribution_sum_exponential_symbol {κ : Type*} (terms : Finset κ) (x : E)
    (order : ℕ) (directions : κ → List E) (amplitude : κ → ℝ)
    (horder : ∀ k ∈ terms, (directions k).length = order)
    (a : E →L[ℝ] ℝ) (c : ℝ) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (hφ : (φ : E → ℝ) =ᶠ[𝓝 x] fun y => c * Real.exp (a (y - x))) :
    (∑ k ∈ terms, amplitude k •
      distributionDirections (directions k) (Distribution.delta x : 𝓓'(⊤, ℝ))) φ =
      ((-1 : ℝ) ^ order * c) * ∑ k ∈ terms, amplitude k * ((directions k).map (fun v => a v)).prod := by
  simp only [sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [pointDistribution_exponential_symbol a x (directions k) c φ hφ, horder k hk]
  ring

end Erdos269Proof

end

/- Inlined local module PointDerivativeBumpScaling. -/
section



/-! Scaling smooth tests and the adjoints of homogeneous directional operators. -/

namespace Erdos269Proof

open MeasureTheory Set Topology Function
open scoped Distributions BigOperators ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def pointTestDirections : List E → 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) →
    𝓓((⊤ : TopologicalSpace.Opens E), ℝ)
  | [], φ => φ
  | v :: vs, φ => TestFunction.lineDerivCLM ℝ v (pointTestDirections vs φ)

theorem pointTestDirections_cons_apply (v : E) (vs : List E) (φ : 𝓓(⊤, ℝ)) (x : E) :
    pointTestDirections (v :: vs) φ x = fderiv ℝ (pointTestDirections vs φ) x v :=
  testFunction_directional_apply v (pointTestDirections vs φ) x

theorem distributionDirections_apply_pointTestDirections (vs : List E)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) (φ : 𝓓(⊤, ℝ)) :
    distributionDirections vs T φ = (-1 : ℝ) ^ vs.length * T (pointTestDirections vs φ) := by
  induction vs generalizing T with
  | nil => simp [pointTestDirections, distributionDirections_nil]
  | cons v vs ih =>
    rw [distributionDirections_cons, ih, Distribution.lineDerivCLM_apply, pointTestDirections,
      List.length_cons, pow_succ]
    ring

theorem pointTestDirections_ofFn_apply {n : ℕ} (dirs : Fin n → E) (φ : 𝓓(⊤, ℝ)) (x : E) :
    pointTestDirections (List.ofFn dirs) φ x = iteratedFDeriv ℝ n φ x dirs := by
  induction n generalizing x with
  | zero => simp [pointTestDirections]
  | succ n ih =>
    have hd : ContDiff ℝ (n + 1 : ℕ) (φ : E → ℝ) := φ.contDiff.of_le (by simp)
    have ha : DifferentiableAt ℝ (iteratedFDeriv ℝ n φ) x :=
      hd.contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
    rw [List.ofFn_succ, pointTestDirections_cons_apply, ha.iteratedFDeriv_succ_apply_left']
    rw [show (pointTestDirections (List.ofFn (fun i : Fin n => dirs i.succ)) φ : E → ℝ) =
      fun y => iteratedFDeriv ℝ n φ y (Fin.tail dirs) from funext (ih (fun i : Fin n => dirs i.succ))]

noncomputable def scalePointTest (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) {w : ℝ}
    (hw : 0 < w) : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) :=
  ⟨fun x => φ (w⁻¹ • x), φ.contDiff.comp (contDiff_id.const_smul _),
    φ.hasCompactSupport.comp_smul (inv_ne_zero hw.ne'), by simp⟩

theorem scalePointTest_apply (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) {w : ℝ}
    (hw : 0 < w) (x : E) : scalePointTest φ hw x = φ (w⁻¹ • x) := rfl

theorem scalePointTest_tsupport_subset {φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)} {w : ℝ}
    (hw : 0 < w) (hφ : tsupport φ ⊆ Metric.closedBall 0 1) :
    tsupport (scalePointTest φ hw) ⊆ Metric.closedBall 0 w := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hs : w⁻¹ • x ∈ Function.support φ := hx
  have hb := hφ (subset_closure hs)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)] at hb
  exact mem_closedBall_zero_iff.mpr (by
    rw [inv_mul_eq_div, div_le_one₀ hw] at hb
    exact hb)

theorem pointTestDirections_scale (vs : List E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) {w : ℝ} (hw : 0 < w) (x : E) :
    pointTestDirections vs (scalePointTest φ hw) x =
      (w⁻¹) ^ vs.length * pointTestDirections vs φ (w⁻¹ • x) := by
  induction vs generalizing x with
  | nil => simp [pointTestDirections, scalePointTest_apply]
  | cons v vs ih =>
    simp only [List.length_cons, pointTestDirections_cons_apply]
    have hfun : (pointTestDirections vs (scalePointTest φ hw) : E → ℝ) =
        fun y => (w⁻¹) ^ vs.length • pointTestDirections vs φ (w⁻¹ • y) := funext ih
    have hdiff : DifferentiableAt ℝ (fun y => pointTestDirections vs φ (w⁻¹ • y)) x :=
      ((pointTestDirections vs φ).contDiff.differentiable (by simp) (w⁻¹ • x)).comp x
        (differentiableAt_id.const_smul _)
    rw [hfun, fderiv_fun_const_smul hdiff, fderiv_comp_smul]
    simp only [smul_apply, smul_eq_mul, pow_succ, mul_assoc]

theorem pointTestDirections_tsupport_subset (vs : List E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    tsupport (pointTestDirections vs φ) ⊆ tsupport φ := by
  induction vs with
  | nil => exact fun _ hx => hx
  | cons v vs ih =>
    have he : (pointTestDirections (v :: vs) φ : E → ℝ) =
        fun x => fderiv ℝ (pointTestDirections vs φ) x v :=
      funext (pointTestDirections_cons_apply v vs φ)
    rw [he]
    exact (tsupport_fderiv_apply_subset ℝ v).trans ih

/-- The test-function adjoint of a homogeneous finite sum of directional products. -/
noncomputable def pointHomogeneousAdjoint {ι : Type*} {L : ℕ} (terms : Finset ι)
    (coeff : ι → ℝ) (dirs : ι → Fin L → E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) :=
  ∑ j ∈ terms, ((-1 : ℝ) ^ L * coeff j) • pointTestDirections (List.ofFn (dirs j)) φ

theorem pointHomogeneousAdjoint_apply {ι : Type*} {L : ℕ} (terms : Finset ι)
    (coeff : ι → ℝ) (dirs : ι → Fin L → E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) (x : E) :
    pointHomogeneousAdjoint terms coeff dirs φ x = ∑ j ∈ terms,
      ((-1 : ℝ) ^ L * coeff j) * pointTestDirections (List.ofFn (dirs j)) φ x := by
  classical
  induction terms using Finset.induction_on with
  | empty => simp [pointHomogeneousAdjoint]
  | insert j s hj ih =>
    simp only [pointHomogeneousAdjoint, Finset.sum_insert hj] at ih ⊢
    simp [ih, smul_eq_mul]

theorem pointHomogeneousAdjoint_scale {ι : Type*} {L : ℕ} (terms : Finset ι)
    (coeff : ι → ℝ) (dirs : ι → Fin L → E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) {w : ℝ} (hw : 0 < w) (x : E) :
    pointHomogeneousAdjoint terms coeff dirs (scalePointTest φ hw) x =
      (w⁻¹) ^ L * pointHomogeneousAdjoint terms coeff dirs φ (w⁻¹ • x) := by
  simp only [pointHomogeneousAdjoint_apply, pointTestDirections_scale, List.length_ofFn, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem pointHomogeneousAdjoint_tsupport_subset {ι : Type*} {L : ℕ} (terms : Finset ι)
    (coeff : ι → ℝ) (dirs : ι → Fin L → E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    tsupport (pointHomogeneousAdjoint terms coeff dirs φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hnot
  apply hx
  rw [pointHomogeneousAdjoint_apply]
  apply Finset.sum_eq_zero
  intro j _
  have h : x ∉ tsupport (pointTestDirections (List.ofFn (dirs j)) φ) :=
    fun hx' => hnot ((pointTestDirections_tsupport_subset (List.ofFn (dirs j)) φ) hx')
  exact mul_eq_zero_of_right _ (notMem_support.mp (fun hx' => h (subset_closure hx')))

theorem pointHomogeneousAdjoint_abs_le {ι : Type*} {L : ℕ} (terms : Finset ι)
    (coeff : ι → ℝ) (dirs : ι → Fin L → E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) (x : E) :
    |pointHomogeneousAdjoint terms coeff dirs φ x| ≤
      (∑ j ∈ terms, |coeff j| * ∏ i, ‖dirs j i‖) * ‖iteratedFDeriv ℝ L φ x‖ := by
  rw [pointHomogeneousAdjoint_apply, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [pointTestDirections_ofFn_apply, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
    ← Real.norm_eq_abs (iteratedFDeriv ℝ L φ x (dirs j))]
  have h := (iteratedFDeriv ℝ L φ x).le_opNorm (dirs j)
  calc
    _ ≤ |coeff j| * (‖iteratedFDeriv ℝ L φ x‖ * ∏ i, ‖dirs j i‖) :=
      mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

section Haar

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem pointHomogeneousAdjoint_l1_scale {ι : Type*} {L : ℕ} (terms : Finset ι)
    (coeff : ι → ℝ) (dirs : ι → Fin L → E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) {w : ℝ} (hw : 0 < w) :
    (∫ x, |pointHomogeneousAdjoint terms coeff dirs (scalePointTest φ hw) x| ∂μ) =
      w ^ ((Module.finrank ℝ E : ℝ) - (L : ℝ)) *
        ∫ x, |pointHomogeneousAdjoint terms coeff dirs φ x| ∂μ := by
  simp_rw [pointHomogeneousAdjoint_scale _ _ _ φ hw, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hw.le) L)]
  rw [integral_const_mul]
  let g : E → ℝ := fun x => |pointHomogeneousAdjoint terms coeff dirs φ x|
  change w⁻¹ ^ L * (∫ x, g (w⁻¹ • x) ∂μ) = _ * ∫ x, g x ∂μ
  rw [Measure.integral_comp_inv_smul_of_nonneg μ g hw.le, smul_eq_mul,
    Real.rpow_sub hw, Real.rpow_natCast, Real.rpow_natCast, inv_pow]
  ring

theorem pointHomogeneousAdjoint_l1_le {ι : Type*} {L : ℕ} (terms : Finset ι)
    (coeff : ι → ℝ) (dirs : ι → Fin L → E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) {w : ℝ} (hw : 0 < w) :
    (∫ x, |pointHomogeneousAdjoint terms coeff dirs (scalePointTest φ hw) x| ∂μ) ≤
      w ^ ((Module.finrank ℝ E : ℝ) - (L : ℝ)) *
        (∑ j ∈ terms, |coeff j| * ∏ i, ‖dirs j i‖) *
        ∫ x, ‖iteratedFDeriv ℝ L φ x‖ ∂μ := by
  let M := ∑ j ∈ terms, |coeff j| * ∏ i, ‖dirs j i‖
  have hc := (φ.contDiff.continuous_iteratedFDeriv (m := L) (by simp)).norm
  have hs : HasCompactSupport (fun x => ‖iteratedFDeriv ℝ L φ x‖) :=
    (φ.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) L).norm
  have hint : Integrable (fun x => ‖iteratedFDeriv ℝ L φ x‖) μ := hc.integrable_of_hasCompactSupport hs
  have h := integral_mono_of_nonneg (μ := μ) (f := fun x => |pointHomogeneousAdjoint terms coeff dirs φ x|)
    (g := fun x => M * ‖iteratedFDeriv ℝ L φ x‖) (Filter.Eventually.of_forall (fun x => abs_nonneg _))
    (hint.const_mul M) (Filter.Eventually.of_forall (pointHomogeneousAdjoint_abs_le terms coeff dirs φ))
  rw [integral_const_mul] at h
  rw [pointHomogeneousAdjoint_l1_scale μ terms coeff dirs φ hw, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hw.le _)

end Haar

end Erdos269Proof

end

/- Inlined local module PointDerivativeBumpJets. -/
section



/-! A compact smooth test isolating one coordinate derivative at the origin. -/

namespace Erdos269Proof

open MeasureTheory Set Topology Filter
open scoped Distributions BigOperators ContDiff Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  [DecidableEq ι]

noncomputable def pointCoordinateDirection (coord : E ≃L[ℝ] (ι → ℝ)) (i : ι) : E :=
  coord.symm (Pi.single i 1)

noncomputable def pointCoordinateMonomial (coord : E ≃L[ℝ] (ι → ℝ)) (α : ι → ℕ)
    (x : E) : ℝ :=
  ∏ i, (coord x i) ^ (α i) / ((α i).factorial : ℝ)

omit [DecidableEq ι] in
theorem pointCoordinateMonomial_contDiff (coord : E ≃L[ℝ] (ι → ℝ)) (α : ι → ℕ) :
    ContDiff ℝ ∞ (pointCoordinateMonomial coord α) := by
  unfold pointCoordinateMonomial
  apply contDiff_prod
  intro i _
  exact (((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff.comp coord.contDiff).pow _).div_const _

omit [DecidableEq ι] in
theorem pointCoordinateMonomial_zero (coord : E ≃L[ℝ] (ι → ℝ)) (α : ι → ℕ) :
    pointCoordinateMonomial coord α 0 = if α = 0 then 1 else 0 := by
  classical
  by_cases h : α = 0
  · subst α
    simp [pointCoordinateMonomial]
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra! h'
      exact h (funext h')
    rw [ite_eq_right h, pointCoordinateMonomial]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

theorem fderiv_pointCoordinateMonomial (coord : E ≃L[ℝ] (ι → ℝ))
    (α : ι → ℕ) (i : ι) (x : E) :
    fderiv ℝ (pointCoordinateMonomial coord α) x (pointCoordinateDirection coord i) =
      if α i = 0 then 0 else pointCoordinateMonomial coord (Function.update α i (α i - 1)) x := by
  let C := ∏ j ∈ (Finset.univ : Finset ι).erase i, (coord x j) ^ α j / ((α j).factorial : ℝ)
  have hline (t : ℝ) : pointCoordinateMonomial coord α (x + t • pointCoordinateDirection coord i) =
      (coord x i + t) ^ α i / ((α i).factorial : ℝ) * C := by
    rw [pointCoordinateMonomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [map_add, map_smul, pointCoordinateDirection, ContinuousLinearEquiv.apply_symm_apply,
      Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    apply congrArg (((coord x i + t) ^ α i / ((α i).factorial : ℝ)) * ·)
    apply Finset.prod_congr rfl
    intro j hj
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), mul_zero, add_zero]
  have hu : HasDerivAt (fun t : ℝ => coord x i + t) 1 0 := (hasDerivAt_id' 0).const_add _
  have hv := ((hu.pow (α i)).div_const ((α i).factorial : ℝ)).mul_const C
  have hdiff : DifferentiableAt ℝ (pointCoordinateMonomial coord α) x :=
    (pointCoordinateMonomial_contDiff coord α).differentiable (by simp) x
  rw [← hdiff.lineDeriv_eq_fderiv]
  change deriv (fun t : ℝ => pointCoordinateMonomial coord α (x + t • pointCoordinateDirection coord i)) 0 = _
  have hder : deriv (fun t : ℝ => (coord x i + t) ^ α i / ((α i).factorial : ℝ) * C) 0 =
      ((α i : ℝ) * (coord x i + 0) ^ (α i - 1) * 1 / ((α i).factorial : ℝ)) * C := hv.deriv
  rw [funext hline, hder]
  simp only [add_zero, mul_one]
  by_cases hz : α i = 0
  · simp [hz]
  · rw [ite_eq_right hz]
    have hC : pointCoordinateMonomial coord (Function.update α i (α i - 1)) x =
        (coord x i) ^ (α i - 1) / (((α i - 1).factorial : ℕ) : ℝ) * C := by
      rw [pointCoordinateMonomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        Function.update_self]
      apply congrArg (((coord x i) ^ (α i - 1) / (((α i - 1).factorial : ℕ) : ℝ)) * ·)
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hC]
    have hα : 0 < α i := Nat.pos_of_ne_zero hz
    have hfact : ((α i).factorial : ℝ) = (α i : ℝ) * ((α i - 1).factorial : ℝ) := by
      have h := Nat.factorial_succ (α i - 1)
      rw [show α i - 1 + 1 = α i by omega] at h
      exact_mod_cast h
    have hαR : (α i : ℝ) ≠ 0 := by exact_mod_cast hz
    have hfR : ((α i - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (α i - 1)
    rw [hfact]
    field_simp

theorem pointTestDirections_monomial_eventuallyEq (coord : E ≃L[ℝ] (ι → ℝ))
    (α : ι → ℕ) (indices : List ι) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (hφ : (φ : E → ℝ) =ᶠ[𝓝 0] pointCoordinateMonomial coord α) :
    (pointTestDirections (indices.map (pointCoordinateDirection coord)) φ : E → ℝ) =ᶠ[𝓝 0]
      fun x => if ∀ i, indices.count i ≤ α i then
        pointCoordinateMonomial coord (fun i => α i - indices.count i) x else 0 := by
  classical
  induction indices with
  | nil => simpa [pointTestDirections] using hφ
  | cons j rest ih =>
    have heq : (pointTestDirections ((j :: rest).map (pointCoordinateDirection coord)) φ : E → ℝ) =
        fun x => fderiv ℝ (pointTestDirections (rest.map (pointCoordinateDirection coord)) φ)
          x (pointCoordinateDirection coord j) :=
      funext (pointTestDirections_cons_apply _ _ φ)
    rw [heq]
    by_cases hr : ∀ i, rest.count i ≤ α i
    · simp only [ite_eq_left hr] at ih
      let β (i : ι) := α i - rest.count i
      have hrel : ∀ i, (j :: rest).count i ≤ α i ↔
          (if i = j then 1 ≤ β j else True) := by
        intro i
        by_cases hi : i = j
        · subst i
          simp only [List.count_cons_self, ite_true, β]
          omega
        · simp only [List.count_cons_of_ne (Ne.symm hi), hr i, hi, ite_false]
      filter_upwards [ih.fderiv (𝕜 := ℝ)] with x hx
      rw [hx, fderiv_pointCoordinateMonomial]
      have he : (∀ i, (j :: rest).count i ≤ α i) ↔ 1 ≤ β j := by
        constructor
        · intro h
          simpa using (hrel j).mp (h j)
        · intro h i
          apply (hrel i).mpr
          by_cases hi : i = j <;> simp [hi, h]
      by_cases hz : β j = 0
      · have hcons : ¬ ∀ i, (j :: rest).count i ≤ α i := by rw [he, hz]; omega
        rw [ite_eq_left hz, ite_eq_right hcons]
      · have hcons : ∀ i, (j :: rest).count i ≤ α i := he.mpr (Nat.pos_of_ne_zero hz)
        rw [ite_eq_right hz, ite_eq_left hcons]
        congr 1
        funext i
        by_cases hi : i = j
        · subst i
          simp only [Function.update_self, List.count_cons_self]
          omega
        · simp [Function.update_of_ne hi, List.count_cons_of_ne (Ne.symm hi)]
    · simp only [ite_eq_right hr] at ih
      have hcons : ¬ ∀ i, (j :: rest).count i ≤ α i := fun h =>
        hr (fun i => (List.count_le_count_cons (a := i) (b := j)).trans (h i))
      simp only [ite_eq_right hcons]
      filter_upwards [ih.fderiv (𝕜 := ℝ)] with x hx
      rw [hx]
      simp

theorem pointTestDirections_monomial_at_zero (coord : E ≃L[ℝ] (ι → ℝ))
    (α : ι → ℕ) (indices : List ι) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (hφ : (φ : E → ℝ) =ᶠ[𝓝 0] pointCoordinateMonomial coord α) :
    pointTestDirections (indices.map (pointCoordinateDirection coord)) φ 0 =
      if (fun i => indices.count i) = α then 1 else 0 := by
  classical
  have he := (pointTestDirections_monomial_eventuallyEq coord α indices φ hφ).eq_of_nhds
  rw [he]
  by_cases h : ∀ i, indices.count i ≤ α i
  · rw [ite_eq_left h, pointCoordinateMonomial_zero]
    have hcond : (fun i => α i - indices.count i) = 0 ↔ (fun i => indices.count i) = α := by
      constructor
      · intro hzero
        funext i
        have heq := congrFun hzero i
        change α i - indices.count i = 0 at heq
        exact (h i).antisymm (Nat.sub_eq_zero_iff_le.mp heq)
      · intro heq
        funext i
        rw [show indices.count i = α i from congrFun heq i, Nat.sub_self]
        rfl
    simp only [hcond]
  · rw [ite_eq_right h, ite_eq_right (fun heq => h (fun i => (congrFun heq i).le))]

end Erdos269Proof

end

/- Inlined local module PointDerivativeBumpTest. -/
section


/-! The unit test family and its exact homogeneous point coefficients. -/

namespace Erdos269Proof

open MeasureTheory Set Topology Filter Function
open scoped Distributions BigOperators ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_pointUnitBump [FiniteDimensional ℝ E] :
    ∃ ρ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ),
      tsupport ρ ⊆ Metric.closedBall 0 1 ∧
        (ρ : E → ℝ) =ᶠ[𝓝 0] fun _ => 1 := by
  obtain ⟨r, hr, hsubset⟩ := Euclidean.nhds_basis_closedBall.mem_iff.mp
    (Metric.ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1))
  let e := toEuclidean (E := E)
  let b : ContDiffBump (e 0) :=
    ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f : E → ℝ := fun x => b (e x)
  have hsup : tsupport f ⊆ Metric.closedBall 0 1 := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hb : e x ∈ support b := hx
    rw [b.support_eq] at hb
    have he : x ∈ Euclidean.closedBall 0 r := by
      change dist (e x) (e 0) ≤ r
      exact (Metric.mem_ball.mp hb).le
    exact Metric.ball_subset_closedBall (hsubset he)
  let ρ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) :=
    ⟨f, b.contDiff.comp e.contDiff,
      (isCompact_closedBall (0 : E) 1).of_isClosed_subset (isClosed_tsupport _) hsup, by simp⟩
  exact ⟨ρ, hsup, b.eventuallyEq_one.comp_tendsto e.continuous.continuousAt⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def coordinatePointTest (ρ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (coord : E ≃L[ℝ] (ι → ℝ)) (α : ι → ℕ) : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) :=
  ⟨fun x => ρ x * pointCoordinateMonomial coord α x,
    ρ.contDiff.mul (pointCoordinateMonomial_contDiff coord α),
    ρ.hasCompactSupport.mul_right, by simp⟩

omit [DecidableEq ι] in
theorem coordinatePointTest_tsupport_subset (ρ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (coord : E ≃L[ℝ] (ι → ℝ)) (α : ι → ℕ) :
    tsupport (coordinatePointTest ρ coord α) ⊆ tsupport ρ :=
  tsupport_mul_subset_left

omit [DecidableEq ι] in
theorem coordinatePointTest_eventuallyEq (ρ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (coord : E ≃L[ℝ] (ι → ℝ)) (α : ι → ℕ)
    (hρ : (ρ : E → ℝ) =ᶠ[𝓝 0] fun _ => 1) :
    (coordinatePointTest ρ coord α : E → ℝ) =ᶠ[𝓝 0] pointCoordinateMonomial coord α := by
  filter_upwards [hρ] with x hx
  change ρ x * pointCoordinateMonomial coord α x = _
  rw [hx, one_mul]

theorem pointDistribution_scaled_coordinate_coefficient {J : Type*}
    (terms : Finset J) (coefficient : J → ℝ) (labels : J → List ι)
    (coord : E ≃L[ℝ] (ι → ℝ)) (α : ι → ℕ) (k : ℕ) (j₀ : J)
    (hj₀ : j₀ ∈ terms)
    (horder : ∀ j ∈ terms, (labels j).length = k)
    (hsel : ∀ j ∈ terms, (fun i => (labels j).count i) = α ↔ j = j₀)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (hφ : (φ : E → ℝ) =ᶠ[𝓝 0] pointCoordinateMonomial coord α) {w : ℝ} (hw : 0 < w) :
    |(∑ j ∈ terms, coefficient j • distributionDirections
        ((labels j).map (pointCoordinateDirection coord))
        (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)))
        (scalePointTest φ hw)| = |coefficient j₀| * w ^ (-(k : ℝ)) := by
  classical
  have hterm (j : J) (hj : j ∈ terms) :
      distributionDirections ((labels j).map (pointCoordinateDirection coord))
          (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) (scalePointTest φ hw) =
        (-1 : ℝ) ^ k * ((w⁻¹) ^ k * (if j = j₀ then 1 else 0)) := by
    rw [distributionDirections_apply_pointTestDirections, Distribution.delta_apply,
      pointTestDirections_scale, smul_zero, List.length_map, horder j hj,
      pointTestDirections_monomial_at_zero coord α (labels j) φ hφ]
    simp only [hsel j hj]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem j₀ hj₀]
  · rw [hterm _ hj₀, ite_eq_left rfl, mul_one, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hw.le) k), Real.rpow_neg hw.le,
      Real.rpow_natCast, inv_pow]
  · intro j hj hne
    simp [hterm j hj, hne]

section Haar

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E)

omit [BorelSpace E] in
/-- The derivative integral of the unit test has a bound uniform over the finite family. -/
theorem exists_pointCoordinateTestFamily (coord : E ≃L[ℝ] (ι → ℝ)) (k L : ℕ) :
    ∃ probe : (ι → ℕ) → 𝓓((⊤ : TopologicalSpace.Opens E), ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ α : ι → ℕ, (∀ i, α i ≤ k) →
        tsupport (probe α) ⊆ Metric.closedBall 0 1 ∧
        (probe α : E → ℝ) =ᶠ[𝓝 0] pointCoordinateMonomial coord α ∧
        (∫ x, ‖iteratedFDeriv ℝ L (probe α) x‖ ∂μ) ≤ C := by
  classical
  obtain ⟨ρ, hρ, hlocal⟩ := exists_pointUnitBump (E := E)
  let probe := coordinatePointTest ρ coord
  let s : Finset (ι → ℕ) := Fintype.piFinset (fun _ : ι => Finset.range (k + 1))
  let bound (α : ι → ℕ) : ℝ := ∫ x, ‖iteratedFDeriv ℝ L (probe α) x‖ ∂μ
  have hnonneg (α : ι → ℕ) : 0 ≤ bound α := integral_nonneg (fun _ => norm_nonneg _)
  let C := 1 + ∑ α ∈ s, bound α
  have hsum : 0 ≤ ∑ α ∈ s, bound α := Finset.sum_nonneg (fun α _ => hnonneg α)
  refine ⟨probe, C, add_pos_of_pos_of_nonneg zero_lt_one hsum, ?_⟩
  intro α ha
  refine ⟨(coordinatePointTest_tsupport_subset ρ coord α).trans hρ,
    coordinatePointTest_eventuallyEq ρ coord α hlocal, ?_⟩
  have hm : α ∈ s := Fintype.mem_piFinset.mpr (fun i =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (ha i)))
  change bound α ≤ C
  exact (Finset.single_le_sum (fun β _ => hnonneg β) hm).trans (le_add_of_nonneg_left zero_le_one)

end Haar

end Erdos269Proof

end
