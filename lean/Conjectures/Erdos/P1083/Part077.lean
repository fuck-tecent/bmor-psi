import Mathlib
import Conjectures.Erdos.P1083.Part072
import Conjectures.Erdos.P1083.Part073

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackC.CanonicalPairProjection
noncomputable section
open Classical
noncomputable section
namespace DistinctDistances.TrackC
set_option maxHeartbeats 1000000 in
theorem canonical_pair_w_projection (x y : E 3) (s ω d₀ d₁ : ℝ)
    (hgraph : ((x+y) 2)/2 = s ∧ ((x-y) 0)/2 = d₀-ω*((x+y) 1)/2 ∧
      ((x-y) 1)/2 = d₁+ω*((x+y) 0)/2) :
    wCoord '' (pairFlatSet x y ∩ Set.range (canonicalMotionParameter s ω d₀ d₁)) =
      {w : E 3 | w 2 = ω} := by
  ext w
  constructor
  · rintro ⟨z,⟨hz,⟨u,rfl⟩⟩,rfl⟩
    simp [wCoord,canonicalMotionParameter]
  · intro hw
    change w 2 = ω at hw
    let u : E 3 := WithLp.toLp 2 ![-w 1,w 0,(x-y) 2/2+w 1*(x+y) 0/2-w 0*(x+y) 1/2]
    let z := canonicalMotionParameter s ω d₀ d₁ u
    have hcoord : wCoord z = w := by
      ext i
      fin_cases i <;> simp [z,wCoord,canonicalMotionParameter,u,← hw]
    have hpair : z ∈ pairFlatSet x y := by
      obtain ⟨hs,h₀,h₁⟩ := hgraph
      simp only [PiLp.add_apply,PiLp.sub_apply] at hs h₀ h₁
      have hs₀ := congrArg (fun q : ℝ => w 0*q) hs
      have hs₁ := congrArg (fun q : ℝ => w 1*q) hs
      change (1/2 : ℝ) • (x-y) = cross3 (wCoord z) ((1/2 : ℝ) • (x+y))+cCoord z
      ext i
      fin_cases i
      all_goals simp [z,wCoord,cCoord,canonicalMotionParameter,cross3,u]
      all_goals nlinarith only [h₀,h₁,hs₀,hs₁]
    exact ⟨z,⟨hpair,Set.mem_range_self u⟩,hcoord⟩
theorem rotated_pair_w_projection (R : E 3 ≃ₗᵢ[ℝ] E 3)
    (hR : LinearMap.det R.toLinearMap = 1) (x y : E 3) (s ω d₀ d₁ : ℝ)
    (hgraph : ((R x+R y) 2)/2 = s ∧ ((R x-R y) 0)/2 = d₀-ω*((R x+R y) 1)/2 ∧
      ((R x-R y) 1)/2 = d₁+ω*((R x+R y) 0)/2) :
    wCoord '' (pairFlatSet x y ∩
      (sixRotate R.symm '' Set.range (canonicalMotionParameter s ω d₀ d₁))) =
        {w : E 3 | inner ℝ (motionChartAxis R) w = ω} := by
  ext w
  constructor
  · rintro ⟨z,hz,hw⟩
    have hfull : w ∈ wCoord ''
        (sixRotate R.symm '' Set.range (canonicalMotionParameter s ω d₀ d₁)) :=
      ⟨z,hz.2,hw⟩
    rw [canonical_rotated_w_projection] at hfull
    exact hfull
  · intro hw
    change inner ℝ (motionChartAxis R) w = ω at hw
    rw [motionChartAxis_inner] at hw
    have hcan : R w ∈ wCoord ''
        (pairFlatSet (R x) (R y) ∩ Set.range (canonicalMotionParameter s ω d₀ d₁)) := by
      rw [canonical_pair_w_projection (R x) (R y) s ω d₀ d₁ hgraph]
      exact hw
    obtain ⟨z,hzPair,hzW⟩ := hcan
    have hrotate := pair_flat_rotate R.symm (proper_rotation_symm R hR) (R x) (R y)
    simp only [R.symm_apply_apply] at hrotate
    refine ⟨sixRotate R.symm z,⟨?_,?_⟩,?_⟩
    · rw [hrotate]
      exact Set.mem_image_of_mem _ hzPair.1
    · exact Set.mem_image_of_mem _ hzPair.2
    · rw [wCoord_sixRotate,hzW,R.symm_apply_apply]
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.MotionChartData
noncomputable section
open Classical
noncomputable section
namespace DistinctDistances.TrackC
structure MotionChartData (g : Motion 3) where
  frame : E 3 ≃ₗᵢ[ℝ] E 3
  proper : LinearMap.det frame.toLinearMap = 1
  s : ℝ
  omega : ℝ
  d₀ : ℝ
  d₁ : ℝ
  graph : ∀ x : E 3, ((x+motionConjugate frame g x) 2)/2 = s ∧
    ((x-motionConjugate frame g x) 0)/2 = d₀-omega*((x+motionConjugate frame g x) 1)/2 ∧
    ((x-motionConjugate frame g x) 1)/2 = d₁+omega*((x+motionConjugate frame g x) 0)/2
def MotionChartData.parameterSet {g : Motion 3} (c : MotionChartData g) : Set (E 6) :=
  sixRotate c.frame.symm '' Set.range (canonicalMotionParameter c.s c.omega c.d₀ c.d₁)
theorem MotionChartData.intrinsic_graph {g : Motion 3} (c : MotionChartData g) :
    ∀ x : E 3, inner ℝ (motionChartAxis c.frame) (x+g x) = 2*c.s ∧
      motionOrthogonalPart (motionChartAxis c.frame) (x-g x) =
        c.omega • cross3 (motionChartAxis c.frame) (x+g x)+2 • motionChartOffset c.frame c.d₀ c.d₁ :=
  canonical_graph_intrinsic c.frame c.proper g c.s c.omega c.d₀ c.d₁ c.graph
theorem MotionChartData.intrinsic_flat {g : Motion 3} (c : MotionChartData g) :
    c.parameterSet = {z : E 6 | inner ℝ (motionChartAxis c.frame) (wCoord z) = c.omega ∧
      motionOrthogonalPart (motionChartAxis c.frame) (cCoord z) =
        motionChartOffset c.frame c.d₀ c.d₁+c.s • cross3 (motionChartAxis c.frame) (wCoord z)} :=
  canonical_flat_intrinsic c.frame c.proper c.s c.omega c.d₀ c.d₁
theorem MotionChartData.w_projection {g : Motion 3} (c : MotionChartData g) :
    wCoord '' c.parameterSet = {w : E 3 | inner ℝ (motionChartAxis c.frame) w = c.omega} :=
  canonical_rotated_w_projection c.frame c.s c.omega c.d₀ c.d₁
theorem MotionChartData.pair_w_projection {g : Motion 3} (c : MotionChartData g)
    (x y : E 3) (hxy : g x = y) :
    wCoord '' (pairFlatSet x y ∩ c.parameterSet) =
      {w : E 3 | inner ℝ (motionChartAxis c.frame) w = c.omega} := by
  apply rotated_pair_w_projection c.frame c.proper x y c.s c.omega c.d₀ c.d₁
  have h := c.graph (c.frame x)
  simpa only [motionConjugate_apply,c.frame.symm_apply_apply,hxy] using h
theorem normalized_single_motion (g : Motion 3) (S : Finset (E 3))
    (hrev : reverseMotion g) (haxis : Module.finrank ℝ (axis g) = 1)
    (havoid : axisAvoidsTriples g S) :
    ∃ (c : MotionChartData g) (F : Flat 6 3),
      (F.1 : Set (E 6)) = c.parameterSet ∧ MotionFlatModel g S F := by
  obtain ⟨R,hR,hRAxis⟩ := spatial_axis_frame (axis g) haxis
  let gr := motionConjugate R g
  have hrrev : reverseMotion gr := reverse_motion_conjugate R hR g hrev
  have hraxis : axis gr = Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)} := by
    rw [axis_motionConjugate]
    exact hRAxis
  obtain ⟨s,ω,d₀,d₁,hgraph⟩ := canonical_reversing_graph gr hrrev hraxis
  let c : MotionChartData g := ⟨R,hR,s,ω,d₀,d₁,hgraph⟩
  obtain ⟨T,hT⟩ := canonical_physical_equiv gr hraxis
  have havoidR : axisAvoidsTriples gr (S.image R) := axis_avoidance_conjugate R g S havoid
  have hproj := canonical_projection_triples gr (S.image R) hraxis havoidR
  obtain ⟨Fc,hFc,hFcModel⟩ := canonical_motion_flat_model_with_range gr (S.image R) s ω d₀ d₁ T
    (fun x hx => by simpa only [canonicalPhysicalPoint] using hT x)
    (fun x hx => hgraph x)
    (by
      intro x hx y hy z hz htri
      simpa only [hT] using hproj x hx y hy z hz htri)
  obtain ⟨F,hF,hFModel⟩ := motion_flat_model_rotate R.symm (proper_rotation_symm R hR)
    gr (S.image R) Fc hFcModel
  refine ⟨c,F,?_,?_⟩
  · rw [hF,hFc]
    rfl
  · simpa [gr,Finset.image_image,Function.comp_def] using hFModel
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.MotionChartDistinctness
noncomputable section
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem motionOrthogonalPart_neg (a : E 3) : motionOrthogonalPart (-a) = motionOrthogonalPart a := by
  ext x
  simp [inner_neg_left,neg_smul,smul_neg]
theorem cross3_neg_left (a x : E 3) : cross3 (-a) x = -cross3 a x := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring
theorem MotionChartData.linear_intrinsic {g : Motion 3} (c : MotionChartData g) (x : E 3) :
    inner ℝ (motionChartAxis c.frame) (x+g.linearIsometryEquiv x) = 0 ∧
      motionOrthogonalPart (motionChartAxis c.frame) (x-g.linearIsometryEquiv x) =
        c.omega • cross3 (motionChartAxis c.frame) (x+g.linearIsometryEquiv x) := by
  let a := motionChartAxis c.frame
  let D := motionChartOffset c.frame c.d₀ c.d₁
  have hg : g x = g.linearIsometryEquiv x+g 0 := by
    have h := g.map_vadd (0 : E 3) x
    simpa only [vadd_eq_add,add_zero] using h
  obtain ⟨haxisx,hperpx⟩ := c.intrinsic_graph x
  obtain ⟨haxis0,hperp0⟩ := c.intrinsic_graph 0
  have hzero : motionOrthogonalPart a (-g 0) = c.omega • cross3 a (g 0)+2 • D := by
    simpa only [zero_sub,zero_add] using hperp0
  constructor
  · rw [hg] at haxisx
    simp only [inner_add_right] at haxisx
    simp only [zero_add] at haxis0
    rw [inner_add_right]
    linarith
  · calc
      motionOrthogonalPart a (x-g.linearIsometryEquiv x) =
          motionOrthogonalPart a (x-g x)-motionOrthogonalPart a (-g 0) := by
        rw [← map_sub,hg]
        congr 1
        abel
      _ = (c.omega • cross3 a (x+g x)+2 • D)-(c.omega • cross3 a (g 0)+2 • D) := by
        rw [hperpx,hzero]
      _ = c.omega • (cross3 a (x+g x)-cross3 a (g 0)) := by
        rw [smul_sub]
        abel
      _ = c.omega • cross3 a (x+g.linearIsometryEquiv x) := by
        rw [← cross3_sub_right,hg]
        congr 2
        abel
theorem MotionChartData.same_linear_of_plane {g h : Motion 3}
    (c : MotionChartData g) (d : MotionChartData h)
    (hplane : {w : E 3 | inner ℝ (motionChartAxis c.frame) w = c.omega} =
      {w : E 3 | inner ℝ (motionChartAxis d.frame) w = d.omega}) :
    g.linearIsometryEquiv = h.linearIsometryEquiv := by
  have hplane' : {w : E 3 | inner ℝ w (motionChartAxis c.frame) = c.omega} =
      {w : E 3 | inner ℝ w (motionChartAxis d.frame) = d.omega} := by
    simpa only [real_inner_comm] using hplane
  obtain hnormal | hnormal := unit_normal_planes_eq (motionChartAxis c.frame)
    (motionChartAxis d.frame) c.omega d.omega (motionChartAxis_unit c.frame)
    (motionChartAxis_unit d.frame) hplane'
  · obtain ⟨ha,hω⟩ := hnormal
    apply LinearIsometryEquiv.ext
    intro x
    obtain ⟨hcaxis,hcperp⟩ := c.linear_intrinsic x
    obtain ⟨hdaxis,hdperp⟩ := d.linear_intrinsic x
    rw [ha] at hcaxis
    rw [ha,hω] at hcperp
    apply intrinsic_graph_point_unique (motionChartAxis d.frame) d.omega x
      (g.linearIsometryEquiv x) (h.linearIsometryEquiv x)
    · exact hcaxis.trans hdaxis.symm
    · rw [hcperp,hdperp]
      simp
  · obtain ⟨ha,hω⟩ := hnormal
    apply LinearIsometryEquiv.ext
    intro x
    obtain ⟨hcaxis,hcperp⟩ := c.linear_intrinsic x
    obtain ⟨hdaxis,hdperp⟩ := d.linear_intrinsic x
    have hcaxis' : inner ℝ (motionChartAxis d.frame) (x+g.linearIsometryEquiv x) = 0 := by
      simpa only [ha,inner_neg_left,neg_eq_zero] using hcaxis
    have hcperp' : motionOrthogonalPart (motionChartAxis d.frame) (x-g.linearIsometryEquiv x) =
        d.omega • cross3 (motionChartAxis d.frame) (x+g.linearIsometryEquiv x) := by
      simpa only [ha,hω,motionOrthogonalPart_neg,cross3_neg_left,neg_smul,smul_neg,neg_neg] using hcperp
    apply intrinsic_graph_point_unique (motionChartAxis d.frame) d.omega x
      (g.linearIsometryEquiv x) (h.linearIsometryEquiv x)
    · exact hcaxis'.trans hdaxis.symm
    · rw [hcperp',hdperp]
      simp
theorem motion_eq_of_same_linear_match (g h : Motion 3)
    (hlin : g.linearIsometryEquiv = h.linearIsometryEquiv) (x : E 3) (hx : g x = h x) : g = h := by
  ext z : 1
  have hpoint : (z-x)+ᵥ x = z := by change (z-x)+x = z;abel
  have hg := g.map_vadd x (z-x)
  have hh := h.map_vadd x (z-x)
  rw [hpoint] at hg hh
  calc
    g z = g.linearIsometryEquiv (z-x)+ᵥ g x := hg
    _ = h.linearIsometryEquiv (z-x)+ᵥ h x := by rw [hlin,hx]
    _ = h z := hh.symm
theorem MotionChartData.same_motion_of_pair_section {g h : Motion 3}
    (c : MotionChartData g) (d : MotionChartData h) (x y : E 3)
    (hg : g x = y) (hh : h x = y)
    (hsection : pairFlatSet x y ∩ c.parameterSet = pairFlatSet x y ∩ d.parameterSet) : g = h := by
  have hplane := congrArg (fun U : Set (E 6) => wCoord '' U) hsection
  rw [c.pair_w_projection x y hg,d.pair_w_projection x y hh] at hplane
  exact motion_eq_of_same_linear_match g h (c.same_linear_of_plane d hplane) x (hg.trans hh.symm)
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.MotionChartWholeDistinctness
noncomputable section
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem cross3_smul_self_right (a : E 3) (t : ℝ) : cross3 a (t • a) = 0 := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring
theorem MotionChartData.parameter_witnesses {g : Motion 3} (c : MotionChartData g) :
    let a := motionChartAxis c.frame
    let D := motionChartOffset c.frame c.d₀ c.d₁
    let v := c.frame.symm (EuclideanSpace.single (0 : Fin 3) 1)
    ∃ z₀ ∈ c.parameterSet, ∃ z₁ ∈ c.parameterSet,
      wCoord z₀ = c.omega • a ∧ cCoord z₀ = D ∧
      cCoord z₁ = D+c.s • v ∧ cross3 a (wCoord z₁) = v ∧ inner ℝ a v = 0 := by
  let e₀ : E 3 := EuclideanSpace.single (0 : Fin 3) 1
  let z₀ := sixRotate c.frame.symm (canonicalMotionParameter c.s c.omega c.d₀ c.d₁ 0)
  let z₁ := sixRotate c.frame.symm (canonicalMotionParameter c.s c.omega c.d₀ c.d₁ e₀)
  refine ⟨z₀,⟨canonicalMotionParameter c.s c.omega c.d₀ c.d₁ 0,Set.mem_range_self 0,rfl⟩,
    z₁,⟨canonicalMotionParameter c.s c.omega c.d₀ c.d₁ e₀,Set.mem_range_self e₀,rfl⟩,?_,?_,?_,?_,?_⟩
  · apply c.frame.injective
    rw [wCoord_sixRotate,c.frame.apply_symm_apply,map_smul,motionChartAxis_map]
    ext i
    fin_cases i <;> simp [canonicalMotionParameter,wCoord,PiLp.single_apply]
  · change cCoord (sixRotate c.frame.symm (canonicalMotionParameter c.s c.omega c.d₀ c.d₁ 0)) =
      motionChartOffset c.frame c.d₀ c.d₁
    rw [cCoord_sixRotate]
    change c.frame.symm (cCoord (canonicalMotionParameter c.s c.omega c.d₀ c.d₁ 0)) =
      c.frame.symm (WithLp.toLp 2 ![c.d₀,c.d₁,0])
    apply congrArg c.frame.symm
    ext i
    fin_cases i <;> simp [cCoord,canonicalMotionParameter]
  · apply c.frame.injective
    rw [cCoord_sixRotate,c.frame.apply_symm_apply,map_add,map_smul]
    simp only [motionChartOffset,c.frame.apply_symm_apply]
    ext i
    fin_cases i <;> simp [e₀,canonicalMotionParameter,cCoord,PiLp.single_apply] <;> ring
  · apply c.frame.injective
    rw [cross3_rotation c.frame c.proper,motionChartAxis_map,wCoord_sixRotate,c.frame.apply_symm_apply]
    ext i
    fin_cases i <;> simp [cross3,canonicalMotionParameter,wCoord,e₀,PiLp.single_apply]
  · rw [motionChartAxis_inner]
    simp [e₀]
theorem MotionChartData.recover_parameters {g h : Motion 3}
    (c : MotionChartData g) (d : MotionChartData h) (k : ℝ)
    (hsets : c.parameterSet = d.parameterSet)
    (hperp : motionOrthogonalPart (motionChartAxis d.frame) =
      motionOrthogonalPart (motionChartAxis c.frame))
    (hcross : ∀ w : E 3,d.s • cross3 (motionChartAxis d.frame) w =
      k • cross3 (motionChartAxis c.frame) w) :
    motionChartOffset c.frame c.d₀ c.d₁ = motionChartOffset d.frame d.d₀ d.d₁ ∧ c.s = k := by
  let a := motionChartAxis c.frame
  let D := motionChartOffset c.frame c.d₀ c.d₁
  let D' := motionChartOffset d.frame d.d₀ d.d₁
  let v := c.frame.symm (EuclideanSpace.single (0 : Fin 3) 1)
  obtain ⟨z₀,hz₀,z₁,hz₁,hw₀,hc₀,hc₁,hcross₁,hv⟩ := c.parameter_witnesses
  have hDperp : motionOrthogonalPart a D = D := by simp [a,D,motionChartOffset_perp]
  have hvperp : motionOrthogonalPart a v = v := by
    have hv' : inner ℝ a v = 0 := hv
    simp only [motionOrthogonalPart_apply,hv',zero_smul,sub_zero]
  have hz₀d : z₀ ∈ d.parameterSet := hsets ▸ hz₀
  have hz₁d : z₁ ∈ d.parameterSet := hsets ▸ hz₁
  rw [d.intrinsic_flat] at hz₀d hz₁d
  have hD : D = D' := by
    have h := hz₀d.2
    rw [hperp,hcross,hc₀,hw₀,cross3_smul_self_right,smul_zero,add_zero,hDperp] at h
    exact h
  have hscalar : c.s • v = k • v := by
    have h := hz₁d.2
    rw [hperp,hcross,hc₁,hcross₁,map_add,map_smul,hDperp,hvperp] at h
    change D+c.s • v = D'+k • v at h
    rw [← hD] at h
    exact add_left_cancel h
  have hk : c.s = k := by
    have h := congrArg (fun u : E 3 => (c.frame u) 0) hscalar
    simpa [v,map_smul,PiLp.single_apply] using h
  exact ⟨hD,hk⟩
theorem MotionChartData.same_motion_of_parameterSet {g h : Motion 3}
    (c : MotionChartData g) (d : MotionChartData h)
    (hsets : c.parameterSet = d.parameterSet) : g = h := by
  have hplanes := congrArg (fun U : Set (E 6) => wCoord '' U) hsets
  rw [c.w_projection,d.w_projection] at hplanes
  have hplanes' : {w : E 3 | inner ℝ w (motionChartAxis c.frame) = c.omega} =
      {w : E 3 | inner ℝ w (motionChartAxis d.frame) = d.omega} := by
    simpa only [real_inner_comm] using hplanes
  obtain hnormal | hnormal := unit_normal_planes_eq (motionChartAxis c.frame)
    (motionChartAxis d.frame) c.omega d.omega (motionChartAxis_unit c.frame)
    (motionChartAxis_unit d.frame) hplanes'
  · obtain ⟨ha,hω⟩ := hnormal
    have hperp : motionOrthogonalPart (motionChartAxis d.frame) =
        motionOrthogonalPart (motionChartAxis c.frame) := by rw [ha]
    have hcross : ∀ w : E 3,d.s • cross3 (motionChartAxis d.frame) w =
        d.s • cross3 (motionChartAxis c.frame) w := by intro w;rw [ha]
    obtain ⟨hD,hs⟩ := c.recover_parameters d d.s hsets hperp hcross
    ext x : 1
    obtain ⟨hcaxis,hcperp⟩ := c.intrinsic_graph x
    obtain ⟨hdaxis,hdperp⟩ := d.intrinsic_graph x
    rw [ha,hs] at hcaxis
    rw [ha,hω,hD] at hcperp
    apply intrinsic_graph_point_unique (motionChartAxis d.frame) d.omega x (g x) (h x)
    · exact hcaxis.trans hdaxis.symm
    · rw [hcperp,hdperp]
      abel
  · obtain ⟨ha,hω⟩ := hnormal
    have hperp : motionOrthogonalPart (motionChartAxis d.frame) =
        motionOrthogonalPart (motionChartAxis c.frame) := by rw [ha,motionOrthogonalPart_neg]
    have hb : motionChartAxis d.frame = -motionChartAxis c.frame := by rw [ha];simp
    have hcross : ∀ w : E 3,d.s • cross3 (motionChartAxis d.frame) w =
        (-d.s) • cross3 (motionChartAxis c.frame) w := by
      intro w
      rw [hb,cross3_neg_left,smul_neg,neg_smul]
    obtain ⟨hD,hs⟩ := c.recover_parameters d (-d.s) hsets hperp hcross
    ext x : 1
    obtain ⟨hcaxis,hcperp⟩ := c.intrinsic_graph x
    obtain ⟨hdaxis,hdperp⟩ := d.intrinsic_graph x
    have hcaxis' : inner ℝ (motionChartAxis d.frame) (x+g x) = 2*d.s := by
      rw [ha,hs,inner_neg_left] at hcaxis
      linarith
    have hcperp' : motionOrthogonalPart (motionChartAxis d.frame) (x-g x) =
        d.omega • cross3 (motionChartAxis d.frame) (x+g x)+
          2 • motionChartOffset d.frame d.d₀ d.d₁ := by
      simpa only [ha,hω,hD,motionOrthogonalPart_neg,cross3_neg_left,neg_smul,smul_neg,neg_neg] using hcperp
    apply intrinsic_graph_point_unique (motionChartAxis d.frame) d.omega x (g x) (h x)
    · exact hcaxis'.trans hdaxis.symm
    · rw [hcperp',hdperp]
      abel
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.NormalizedMotionFamily
noncomputable section
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem normalized_motion_flats_construct (X Y : Finset (E 3)) (G : Finset (Motion 3))
    (hG : ∀ g ∈ G, reverseMotion g ∧ Module.finrank ℝ (axis g) = 1 ∧
      axisAvoidsTriples g (matchPoints X Y g)) :
    ∃ F : Motion 3 → Flat 6 3,
      Set.InjOn F (G : Set (Motion 3)) ∧
      (∀ g ∈ G, MotionFlatModel g (matchPoints X Y g) (F g)) ∧
      (∀ x ∈ X, ∀ y ∈ Y, ∀ g ∈ G, ∀ g' ∈ G,
        g x = y → g' x = y → g ≠ g' →
          pairFlatSet x y ∩ ((F g).1 : Set (E 6)) ≠
            pairFlatSet x y ∩ ((F g').1 : Set (E 6))) := by
  have hex (g : Motion 3) (hg : g ∈ G) :
      ∃ (c : MotionChartData g) (F : Flat 6 3),
        (F.1 : Set (E 6)) = c.parameterSet ∧ MotionFlatModel g (matchPoints X Y g) F :=
    normalized_single_motion g (matchPoints X Y g) (hG g hg).1 (hG g hg).2.1 (hG g hg).2.2
  choose chart flat hflat hmodel using hex
  obtain ⟨F₀,hF₀,hnull₀⟩ := canonical_motion_null_flat 0 0 0 0
  let F : Motion 3 → Flat 6 3 := fun g => if hg : g ∈ G then flat g hg else F₀
  have hF (g : Motion 3) (hg : g ∈ G) : F g = flat g hg := by simp only [F,dif_pos hg]
  have hFset (g : Motion 3) (hg : g ∈ G) : ((F g).1 : Set (E 6)) = (chart g hg).parameterSet := by
    rw [hF g hg]
    exact hflat g hg
  refine ⟨F,?_,?_,?_⟩
  · intro g hg h hh heq
    have hsets : (chart g hg).parameterSet = (chart h hh).parameterSet := by
      rw [← hFset g hg,← hFset h hh]
      exact congrArg (fun Q : Flat 6 3 => (Q.1 : Set (E 6))) heq
    exact (chart g hg).same_motion_of_parameterSet (chart h hh) hsets
  · intro g hg
    rw [hF g hg]
    exact hmodel g hg
  · intro x hx y hy g hg h hh hxy hxy' hne hsections
    rw [hFset g hg,hFset h hh] at hsections
    exact hne ((chart g hg).same_motion_of_pair_section (chart h hh) x y hxy hxy' hsections)
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.DualGradient
noncomputable section
namespace DistinctDistances.TrackC
theorem motion_triple_gradient_zero (g : Motion 3) (S : Finset (E 3))
    (G : Flat 6 3) (hmodel : MotionFlatModel g S G) (f : Poly 6)
    (hfG : onPolynomial f G)
    (hpair : ∀ x ∈ S, ∀ u ∈ pairFlatSet x (g x), evalR f u = 0)
    (z : E 6) (hzG : z ∈ G.1) (x₀ x₁ x₂ : E 3)
    (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (htri : ¬ Collinear ℝ ({x₀,x₁,x₂} : Set (E 3)))
    (hz₀ : z ∈ pairFlatSet x₀ (g x₀)) (hz₁ : z ∈ pairFlatSet x₁ (g x₁))
    (hz₂ : z ∈ pairFlatSet x₂ (g x₂)) : raisedGradient f z = 0 := by
  let v := raisedGradient f z
  have hvG : v ∈ G.1.direction := raised_gradient_null_flat G hmodel.1 f hfG z hzG
  have hshift (x : E 3) (hx : x ∈ S) (hz : z ∈ pairFlatSet x (g x)) :
      v+z ∈ pairFlatSet x (g x) := by
    obtain ⟨F,hF,hnull⟩ := pair_flat_geometry x (g x)
    have hzF : z ∈ F.1 := by
      change z ∈ (F.1 : Set (E 6))
      rw [hF]
      exact hz
    have hfF : onPolynomial f F := by
      intro u hu
      apply hpair x hx u
      have hu' : u ∈ (F.1 : Set (E 6)) := hu
      rw [hF] at hu'
      exact hu'
    have hvF := raised_gradient_null_flat F hnull f hfF z hzF
    have hpoint : v+z ∈ F.1 := by
      simpa only [vadd_eq_add] using F.1.vadd_mem_of_mem_direction hvF hzF
    change v+z ∈ (F.1 : Set (E 6)) at hpoint
    rw [hF] at hpoint
    exact hpoint
  exact motion_model_direction_transverse g S G hmodel z v hzG hvG x₀ x₁ x₂
    hx₀ hx₁ hx₂ htri hz₀ hz₁ hz₂ (hshift x₀ hx₀ hz₀) (hshift x₁ hx₁ hz₁) (hshift x₂ hx₂ hz₂)
set_option maxHeartbeats 1000000 in
theorem partials_zero_of_raised_gradient_zero (f : Poly 6) (z : E 6)
    (hzero : raisedGradient f z = 0) :
    ∀ i : Fin 6, evalR (MvPolynomial.pderiv i f) z = 0 := by
  intro i
  fin_cases i
  · have h := congrArg (fun v : E 6 => v 3) hzero
    simpa [raisedGradient,Fin.addCases] using h
  · have h := congrArg (fun v : E 6 => v 4) hzero
    simpa [raisedGradient,Fin.addCases] using h
  · have h := congrArg (fun v : E 6 => v 5) hzero
    simpa [raisedGradient,Fin.addCases] using h
  · have h := congrArg (fun v : E 6 => v 0) hzero
    simpa [raisedGradient,Fin.addCases] using h
  · have h := congrArg (fun v : E 6 => v 1) hzero
    simpa [raisedGradient,Fin.addCases] using h
  · have h := congrArg (fun v : E 6 => v 2) hzero
    simpa [raisedGradient,Fin.addCases] using h
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.DualArrangementConstruction
noncomputable section
open Classical
noncomputable section
namespace DistinctDistances.TrackC
private theorem collinear_affine_image (T : E 3 ≃ᵃ[ℝ] E 3)
    (a b c : E 3) (h : Collinear ℝ ({a,b,c} : Set (E 3))) :
    Collinear ℝ ({T a,T b,T c} : Set (E 3)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  obtain ⟨p,v,hv⟩ := h
  refine ⟨T p,T.linear v,?_⟩
  intro x hx
  have hx' : ∃ y ∈ ({a,b,c} : Set (E 3)), T y = x := by
    rcases Set.mem_insert_iff.mp hx with hxa | hx
    · exact ⟨a,by simp,hxa.symm⟩
    · rcases Set.mem_insert_iff.mp hx with hxb | hxc
      · exact ⟨b,by simp,hxb.symm⟩
      · exact ⟨c,by simp,(Set.mem_singleton_iff.mp hxc).symm⟩
  obtain ⟨y,hy,rfl⟩ := hx'
  obtain ⟨r,hr⟩ := hv y hy
  refine ⟨r,?_⟩
  rw [hr,T.map_vadd]
  simp
private theorem dual_partial_degree_le (f : Poly 6) (i : Fin 6) :
    (MvPolynomial.pderiv i f).totalDegree ≤ f.totalDegree := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro m hm
  have hcoeff : (MvPolynomial.pderiv i f).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hcoeff
  have hmem : m + Finsupp.single i 1 ∈ f.support := by
    rw [MvPolynomial.mem_support_iff]
    intro hzero
    simp [hzero] at hcoeff
  have hsum : m.sum (fun _ e => e) ≤ (m + Finsupp.single i 1).sum (fun _ e => e) := by
    simp [Finsupp.sum_add_index']
  exact hsum.trans (MvPolynomial.le_totalDegree hmem)
theorem dual_arrangement_large (η₁ η₂ ρ C : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hanchors : ∀ (S : Finset (E 3)) (ℓ : ℝ), C ≤ ℓ →
      ℓ/4 ≤ (S.card : ℝ) →
      (∀ l : Line 3, ((pointsOn S l).card : ℝ) < η₁*ℓ) →
      (∀ H : Plane 3, ((pointsOn S H).card : ℝ) < η₂*ℓ) →
      ∃ A : Finset (E 3), A ⊆ S ∧ ρ*ℓ ≤ (A.card : ℝ) ∧
        ∀ x ∈ A, ∃ P : Finset (Plane 3), ρ*ℓ^2 ≤ (P.card : ℝ) ∧
          ∀ H ∈ P, x ∈ H.1 ∧ ∃ y ∈ S, ∃ z ∈ S,
            y ∈ H.1 ∧ z ∈ H.1 ∧ ¬ Collinear ℝ ({x,y,z} : Set (E 3)))
    (g : Motion 3) (S : Finset (E 3)) (G : Flat 6 3) (f : Poly 6) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (hlarge : C ≤ ℓ) (hSlo : ℓ/4 ≤ (S.card : ℝ))
    (hShi : (S.card : ℝ) < 2*ℓ)
    (hline : ∀ l : Line 3, ((pointsOn S l).card : ℝ) < η₁*ℓ)
    (hplane : ∀ H : Plane 3, ((pointsOn S H).card : ℝ) < η₂*ℓ)
    (hmodel : MotionFlatModel g S G) (hdeg : (f.totalDegree : ℝ) < ρ*ℓ/4)
    (hfG : onPolynomial f G)
    (hpair : ∀ x ∈ S, ∀ z ∈ pairFlatSet x (g x), evalR f z = 0) :
    ∀ i : Fin 6, onPolynomial (MvPolynomial.pderiv i f) G := by
  obtain ⟨hnull,T,φ,hφ,hrange,hinter,hnoncol⟩ := hmodel
  have hmodel' : MotionFlatModel g S G :=
    ⟨hnull,T,φ,hφ,hrange,hinter,hnoncol⟩
  let S' := S.image T
  obtain ⟨hcard,hline',hplane'⟩ := affine_cloud_caps T S (η₁*ℓ) (η₂*ℓ) hline hplane
  have hS'lo : ℓ/4 ≤ (S'.card : ℝ) := by simpa [S',hcard] using hSlo
  have hS'hi : (S'.card : ℝ) < 2*ℓ := by simpa [S',hcard] using hShi
  have hproj : ∀ a ∈ S', ∀ b ∈ S', ∀ c ∈ S',
      ¬ Collinear ℝ ({a,b,c} : Set (E 3)) →
        ¬ Collinear ℝ ({WithLp.toLp 2 ![a 0,a 1],WithLp.toLp 2 ![b 0,b 1],
          WithLp.toLp 2 ![c 0,c 1]} : Set (E 2)) := by
    intro a ha b hb c hc htri
    obtain ⟨a₀,ha₀,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀,hb₀,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c₀,hc₀,rfl⟩ := Finset.mem_image.mp hc
    apply hnoncol a₀ ha₀ b₀ hb₀ c₀ hc₀
    intro hcol
    exact htri (collinear_affine_image T a₀ b₀ c₀ hcol)
  obtain ⟨A,hAS,hA,hAP⟩ := hanchors S' ℓ hlarge hS'lo hline' hplane'
  have hcert : ∀ x ∈ A, ∃ (Z : Finset (E 3)) (L : Finset (Line 3)),
      ρ*ℓ^2 ≤ (Z.card : ℝ) ∧ (L.card : ℝ) ≤ 2*ℓ ∧
      (∀ l ∈ L, (l.1 : Set (E 3)) ⊆ graphDualPlane x) ∧
      (∀ u ∈ Z, 2 ≤ (L.filter (fun l => u ∈ l.1)).card) ∧
      (∀ l ∈ L, ((Z.filter (fun u => u ∈ l.1)).card : ℝ) ≤ 2*ℓ) ∧
      (∀ u ∈ Z, ∀ i : Fin 6, evalR (MvPolynomial.pderiv i f) (φ u) = 0) := by
    intro x hx
    have hxS := hAS hx
    obtain ⟨P,hPcard,hP⟩ := hAP x hx
    obtain ⟨Z,hZcard,hZ⟩ := graph_dual_spanned_points S' x hxS hproj P hP
    have hZ' : ∀ u ∈ Z, u ∈ graphDualPlane x ∧ ∃ y ∈ S', ∃ z ∈ S',
        ¬ Collinear ℝ ({WithLp.toLp 2 ![x 0,x 1],WithLp.toLp 2 ![y 0,y 1],
          WithLp.toLp 2 ![z 0,z 1]} : Set (E 2)) ∧
          u ∈ graphDualPlane y ∧ u ∈ graphDualPlane z := by
      intro u hu
      obtain ⟨hux,y,hy,z,hz,htri,huy,huz⟩ := hZ u hu
      exact ⟨hux,y,hy,z,hz,hproj x hxS y hy z hz htri,huy,huz⟩
    obtain ⟨L,hLcard,hLplane,hleft,hright⟩ := graph_dual_anchor_lines S' x Z hZ'
    refine ⟨Z,L,?_,?_,hLplane,hleft,?_,?_⟩
    · simpa [hZcard] using hPcard
    · exact (show (L.card : ℝ) ≤ S'.card by exact_mod_cast hLcard).trans hS'hi.le
    · intro l hl
      exact (show ((Z.filter (fun u => u ∈ l.1)).card : ℝ) ≤ S'.card by
        exact_mod_cast hright l hl).trans hS'hi.le
    · intro u hu
      obtain ⟨hux,y,hy,z,hz,htri,huy,huz⟩ := hZ u hu
      obtain ⟨a,ha,hax⟩ := Finset.mem_image.mp hxS
      obtain ⟨b,hb,hby⟩ := Finset.mem_image.mp hy
      obtain ⟨c,hc,hcz⟩ := Finset.mem_image.mp hz
      have habc : ¬ Collinear ℝ ({a,b,c} : Set (E 3)) := by
        intro hcol
        apply htri
        simpa [hax,hby,hcz] using collinear_affine_image T a b c hcol
      have huG : φ u ∈ G.1 := by
        change φ u ∈ (G.1 : Set (E 6))
        rw [← hrange]
        exact Set.mem_range_self u
      have hupair (a : E 3) (ha : a ∈ S) (hua : u ∈ graphDualPlane (T a)) :
          φ u ∈ pairFlatSet a (g a) := by
        have hh := Set.mem_image_of_mem φ hua
        rw [← hinter a ha] at hh
        exact hh.1
      apply partials_zero_of_raised_gradient_zero
      exact motion_triple_gradient_zero g S G hmodel' f hfG hpair (φ u) huG
        a b c ha hb hc habc (hupair a ha (by simpa [hax] using hux))
        (hupair b hb (by simpa [hby] using huy)) (hupair c hc (by simpa [hcz] using huz))
  intro i
  have hdi : ((MvPolynomial.pderiv i f).totalDegree : ℝ) < ρ*ℓ/4 :=
    (show ((MvPolynomial.pderiv i f).totalDegree : ℝ) ≤ f.totalDegree by
      exact_mod_cast dual_partial_degree_le f i).trans_lt hdeg
  apply polynomial_on_mapped_anchor_family φ hφ G hrange A (MvPolynomial.pderiv i f)
    ℓ ρ hℓ hρ hρ1 hA _ hdi
  intro x hx
  obtain ⟨Z,L,hZ,hL,hplane,hleft,hright,hzero⟩ := hcert x hx
  exact ⟨Z,L,hZ,hL,hplane,hleft,hright,fun u hu => hzero u hu i⟩
theorem dual_arrangement_construct (δ γ δp γp : ℝ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hδp : 0 < δp) (hγp : 0 < γp)
    (hBeck : ∀ S : Finset (E 3), 2 ≤ S.card → cloudLineCap S (δ*S.card) →
      γ*S.card ≤ (anchors S γ).card)
    (hProj : ∀ D : Finset (PFlat ℝ 3 1), 2 ≤ D.card →
      (∀ V : PFlat ℝ 3 2, ((D.filter (fun u => u.1 ≤ V.1)).card : ℝ) ≤ δp*D.card) →
      let Q : Set (PFlat ℝ 3 2) := {V | 2 ≤ (D.filter (fun u => u.1 ≤ V.1)).card}
      Q.Finite ∧ γp*(D.card : ℝ)^2 ≤ Q.ncard) :
    ∃ η₁ η₂ ε : ℝ, 0 < η₁ ∧ 0 < η₂ ∧ 0 < ε ∧ η₁ ≤ η₂/100 ∧ η₂ < 1 ∧
      ∀ (g : Motion 3) (S : Finset (E 3)) (G : Flat 6 3) (f : Poly 6) (ℓ : ℝ),
        0 < ℓ → ℓ/4 ≤ (S.card : ℝ) → (S.card : ℝ) < 2*ℓ →
        (∀ l : Line 3, ((pointsOn S l).card : ℝ) < η₁*ℓ) →
        (∀ H : Plane 3, ((pointsOn S H).card : ℝ) < η₂*ℓ) →
        MotionFlatModel g S G → (f.totalDegree : ℝ) < ε*ℓ → onPolynomial f G →
        (∀ x ∈ S, ∀ z ∈ pairFlatSet x (g x), evalR f z = 0) →
        ∀ i : Fin 6, onPolynomial (MvPolynomial.pderiv i f) G := by
  obtain ⟨η₁,η₂,ρ,hη₁,hη₂,hρ,hη,hη₂1,hρ1,hanchors⟩ :=
    beck_anchor_planes δ γ δp γp hδ hγ hδp hγp hBeck hProj
  let C := 8+8/γ
  have hC : 0 < C := by dsimp [C]; positivity
  let ε := min (ρ/8) (1/C)
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨η₁,η₂,ε,hη₁,hη₂,hε,hη,hη₂1,?_⟩
  intro g S G f ℓ hℓ hSlo hShi hline hplane hmodel hdeg hfG hpair
  by_cases hlarge : C ≤ ℓ
  · have hdegbig : (f.totalDegree : ℝ) < ρ*ℓ/4 := by
      have he : ε ≤ ρ/8 := min_le_left _ _
      have hm := mul_le_mul_of_nonneg_right he hℓ.le
      nlinarith [mul_pos hρ hℓ]
    exact dual_arrangement_large η₁ η₂ ρ C hρ hρ1 hanchors
      g S G f ℓ hℓ hlarge hSlo hShi hline hplane hmodel hdegbig hfG hpair
  · have hsmall : ℓ < C := lt_of_not_ge hlarge
    have hd1 : (f.totalDegree : ℝ) < 1 := by
      have he : ε ≤ 1/C := min_le_right _ _
      have hm := mul_le_mul_of_nonneg_right he hℓ.le
      have hq : ℓ/C < 1 := (div_lt_one hC).mpr hsmall
      have hm' : ε*ℓ ≤ ℓ/C := by simpa [div_eq_mul_inv,mul_comm] using hm
      exact hdeg.trans_le hm' |>.trans hq
    have hd0 : f.totalDegree = 0 := by
      have : f.totalDegree < 1 := by exact_mod_cast hd1
      omega
    have hfC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    intro i z hz
    rw [hfC,MvPolynomial.pderiv_C]
    simp [evalR]
end DistinctDistances.TrackC
end
end
