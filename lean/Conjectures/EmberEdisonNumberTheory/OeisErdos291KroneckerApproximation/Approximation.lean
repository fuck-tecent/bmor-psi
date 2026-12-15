import Mathlib

/-!
# Simultaneous approximation for Wu–Yan Lemma 4

Source: B.-L. Wu and X.-H. Yan, On the denominators of harmonic numbers. IV,
Comptes Rendus Mathématique 360 (2022), 53–57, Lemma 4.
DOI 10.5802/crmath.282.

The independence hypothesis uses `Option ι` to include the constant coordinate `1`.
The torus-density argument uses the Fourier series of the continuous distance to
the closure of the integer orbit. Its translation invariance forces every
nonconstant Fourier coefficient to vanish. The resulting constant is zero at
the origin, so the orbit closure is the whole torus.

-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace WuYan

variable {ι : Type*} [Fintype ι]

/-- Rational independence of `1` and the coordinates excludes integer-valued
nonzero integer linear combinations of the coordinates. -/
theorem sum_int_mul_ne_int_of_linearIndependent
    {α : ι → ℝ}
    (hα : LinearIndependent ℚ ((fun j : Option ι => match j with | none => (1 : ℝ) | some i => α i)))
    (n : ι → ℤ) (hn : n ≠ 0) (m : ℤ) :
    ∑ i, (n i : ℝ) * α i ≠ (m : ℝ) := by
  classical
  intro hm
  let g : Option ι → ℚ := fun j : Option ι => match j with | none => -(m : ℚ) | some i => (n i : ℚ)
  have hrel : ∑ i, g i • (fun j : Option ι => match j with | none => (1 : ℝ) | some i => α i) i = 0 := by
    simp only [g, Fintype.sum_option, Option.elim_none, Option.elim_some,
      Rat.smul_def, Rat.cast_neg, Rat.cast_intCast, mul_one]
    linarith
  have hg := Fintype.linearIndependent_iff.mp hα g hrel
  apply hn
  funext i
  have hi : (n i : ℚ) = 0 := by
    simpa only [g, Option.elim_some] using hg (some i)
  exact_mod_cast hi

/-- A multivariate Fourier monomial evaluates the canonical circle character
on the corresponding integer linear combination. -/
theorem mFourier_eq_toCircle_sum (n : ι → ℤ) (x : UnitAddTorus ι) :
    UnitAddTorus.mFourier n x =
      (AddCircle.toCircle (∑ i, n i • x i) : ℂ) := by
  classical
  have hs : ∀ s : Finset ι,
      (AddCircle.toCircle (∑ i ∈ s, n i • x i) : ℂ) =
        ∏ i ∈ s, (AddCircle.toCircle (n i • x i) : ℂ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi,
        AddCircle.toCircle_add, Circle.coe_mul, ih]
  exact (hs Finset.univ).symm

/-- The nontrivial Fourier characters are nontrivial on an independent vector. -/
theorem mFourier_ne_one_of_linearIndependent
    {α : ι → ℝ}
    (hα : LinearIndependent ℚ ((fun j : Option ι => match j with | none => (1 : ℝ) | some i => α i)))
    (n : ι → ℤ) (hn : n ≠ 0) :
    UnitAddTorus.mFourier n (fun i => (α i : UnitAddCircle)) ≠ 1 := by
  classical
  intro h
  rw [mFourier_eq_toCircle_sum] at h
  have hc :
      AddCircle.toCircle (∑ i, n i • (α i : UnitAddCircle)) =
        AddCircle.toCircle (0 : UnitAddCircle) := by
    apply Circle.coe_injective
    simpa only [AddCircle.toCircle_zero, Circle.coe_one] using h
  have hz := AddCircle.injective_toCircle one_ne_zero hc
  have hsum :
      (∑ i, n i • (α i : UnitAddCircle)) =
        ((∑ i, (n i : ℝ) * α i : ℝ) : UnitAddCircle) := by
    simp only [← AddCircle.coe_zsmul, zsmul_eq_mul]
    exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
      (fun i => (n i : ℝ) * α i) Finset.univ).symm
  rw [hsum] at hz
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  apply sum_int_mul_ne_int_of_linearIndependent hα n hn m
  simpa only [zsmul_eq_mul, mul_one] using hm.symm

/-- Fourier monomials turn translations into multiplication. -/
theorem mFourier_add_argument (n : ι → ℤ) (x y : UnitAddTorus ι) :
    UnitAddTorus.mFourier n (x + y) =
      UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply, Pi.add_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, ← Finset.prod_mul_distrib]

section Fourier

-- These are the normalization and measure instances used by AddCircleMulti.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- A continuous function invariant under a vector with no trivial nonzero
Fourier character is constant. -/
theorem continuousMap_eq_zero_value_of_add_invariant
    {x : UnitAddTorus ι}
    (hx : ∀ n : ι → ℤ, n ≠ 0 → UnitAddTorus.mFourier n x ≠ 1)
    (f : C(UnitAddTorus ι, ℂ)) (hf : ∀ y, f (x + y) = f y) :
    ∀ y, f y = f 0 := by
  classical
  have hcoeff : ∀ n : ι → ℤ, n ≠ 0 → UnitAddTorus.mFourierCoeff f n = 0 := by
    intro n hn
    have heval :
        (fun y => UnitAddTorus.mFourier (-n) (x + y) * f (x + y)) =
          fun y => UnitAddTorus.mFourier (-n) x *
            (UnitAddTorus.mFourier (-n) y * f y) := by
      funext y
      rw [mFourier_add_argument, hf]
      ring
    have htrans := integral_add_left_eq_self (μ := (volume : Measure (UnitAddTorus ι)))
      (fun y => UnitAddTorus.mFourier (-n) y * f y) x
    rw [heval, integral_const_mul] at htrans
    have hmul :
        UnitAddTorus.mFourier (-n) x * UnitAddTorus.mFourierCoeff f n =
          UnitAddTorus.mFourierCoeff f n := by
      simpa only [UnitAddTorus.mFourierCoeff, smul_eq_mul] using htrans
    have hzero :
        (UnitAddTorus.mFourier (-n) x - 1) *
          UnitAddTorus.mFourierCoeff f n = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left
      (fun h => hx (-n) (neg_ne_zero.mpr hn) (sub_eq_zero.mp h))
  have hs : Summable (UnitAddTorus.mFourierCoeff f) :=
    (hasSum_single (0 : ι → ℤ) hcoeff).summable
  have hconstant : ∀ y, f y = UnitAddTorus.mFourierCoeff f 0 := by
    intro y
    have hseries := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs y
    have hsingle : HasSum
        (fun n => UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n y)
        (UnitAddTorus.mFourierCoeff f 0) := by
      simpa only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply,
        smul_eq_mul, mul_one] using
        (hasSum_single
          (f := fun n : ι → ℤ =>
            UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n y)
          (0 : ι → ℤ) (fun n hn => by rw [hcoeff n hn, zero_smul]))
    exact hseries.unique hsingle
  intro y
  exact (hconstant y).trans (hconstant 0).symm

/-- A vector whose nonzero Fourier characters are nontrivial generates a dense
integer orbit on the finite unit torus. -/
theorem denseRange_zsmul_unitAddTorus_of_mFourier_ne_one
    {x : UnitAddTorus ι}
    (hx : ∀ n : ι → ℤ, n ≠ 0 → UnitAddTorus.mFourier n x ≠ 1) :
    DenseRange (fun n : ℤ => n • x) := by
  let H : AddSubgroup (UnitAddTorus ι) := (AddSubgroup.zmultiples x).topologicalClosure
  have hxH : x ∈ H :=
    (AddSubgroup.zmultiples x).le_topologicalClosure (AddSubgroup.mem_zmultiples x)
  let f : C(UnitAddTorus ι, ℂ) :=
    ⟨fun y => (Metric.infDist y (H : Set (UnitAddTorus ι)) : ℂ),
      Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt _)⟩
  have hf : ∀ y, f (x + y) = f y := by
    intro y
    have himage :
        (fun z => x + z) '' (H : Set (UnitAddTorus ι)) = H := by
      ext z
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact H.add_mem hxH ha
      · intro hz
        refine ⟨-x + z, H.add_mem (H.neg_mem hxH) hz, ?_⟩
        abel
    have hi := Metric.infDist_image (isometry_add_left x)
      (x := y) (t := (H : Set (UnitAddTorus ι)))
    rw [himage] at hi
    exact congrArg (fun r : ℝ => (r : ℂ)) hi
  have hconstant := continuousMap_eq_zero_value_of_add_invariant hx f hf
  have hfzero : f 0 = 0 := by
    change (Metric.infDist (0 : UnitAddTorus ι) (H : Set (UnitAddTorus ι)) : ℂ) = 0
    rw [Metric.infDist_zero_of_mem H.zero_mem, Complex.ofReal_zero]
  intro y
  have hyzero : Metric.infDist y (H : Set (UnitAddTorus ι)) = 0 := by
    apply Complex.ofReal_injective
    exact (hconstant y).trans hfzero
  have hyH : y ∈ H :=
    ((AddSubgroup.zmultiples x).isClosed_topologicalClosure.mem_iff_infDist_zero
      ⟨0, H.zero_mem⟩).mpr hyzero
  change y ∈ closure (↑(AddSubgroup.zmultiples x) : Set (UnitAddTorus ι)) at hyH
  rw [AddSubgroup.coe_zmultiples] at hyH
  exact hyH

end Fourier

/-- Rational independence of `1` and a finite real family gives a dense torus orbit. -/
theorem denseRange_zsmul_of_linearIndependent
    {α : ι → ℝ}
    (hα : LinearIndependent ℚ ((fun j : Option ι => match j with | none => (1 : ℝ) | some i => α i))) :
    DenseRange (fun n : ℤ => n • (fun i => (α i : UnitAddCircle))) :=
  denseRange_zsmul_unitAddTorus_of_mFourier_ne_one
    (mFourier_ne_one_of_linearIndependent hα)

/-- A dense integer torus orbit supplies simultaneous real approximation witnesses
with a natural multiplier exceeding any prescribed natural lower bound. -/
theorem exists_simultaneous_approximation_of_denseRange
    (α : ι → ℝ)
    (hα : DenseRange (fun n : ℤ => n • (fun i => (α i : UnitAddCircle))))
    (θ : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ ∃ z : ι → ℤ,
      ∀ i, |(q : ℝ) * α i - (z i : ℝ) - θ i| < ε := by
  let x : UnitAddTorus ι := fun i => (α i : UnitAddCircle)
  let y : UnitAddTorus ι := fun i => (θ i : UnitAddCircle)
  have hy : y ∈ (AddSubgroup.zmultiples x).topologicalClosure := by
    change y ∈ closure (↑(AddSubgroup.zmultiples x) : Set (UnitAddTorus ι))
    rw [AddSubgroup.coe_zmultiples]
    exact hα y
  have hcluster : MapClusterPt y atTop (fun q : ℕ => q • x) :=
    mapClusterPt_atTop_nsmul_iff_mem_topologicalClosure_zmultiples.mpr hy
  have hfreq : ∃ᶠ q : ℕ in atTop, q • x ∈ Metric.ball y ε :=
    hcluster.frequently (Metric.ball_mem_nhds y hε)
  obtain ⟨q, hN, hq⟩ := Filter.frequently_atTop'.mp hfreq N
  refine ⟨q, hN, fun i => round ((q : ℝ) * α i - θ i), ?_⟩
  intro i
  have hi := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hq) i
  have hdist :
      dist (((q : ℝ) * α i : ℝ) : UnitAddCircle) (θ i : UnitAddCircle) < ε := by
    simpa only [x, y, Pi.smul_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul] using hi
  have hnorm : ‖(((q : ℝ) * α i - θ i : ℝ) : UnitAddCircle)‖ < ε := by
    simpa only [dist_eq_norm, ← AddCircle.coe_sub] using hdist
  rw [UnitAddCircle.norm_eq] at hnorm
  have heq :
      (q : ℝ) * α i - (round ((q : ℝ) * α i - θ i) : ℝ) - θ i =
        ((q : ℝ) * α i - θ i) - (round ((q : ℝ) * α i - θ i) : ℝ) := by
    ring
  rw [heq]
  exact hnorm

/-- Wu–Yan Lemma 4 in a finite-index form with arbitrarily large natural multipliers. -/
theorem exists_simultaneous_approximation
    {α : ι → ℝ}
    (hα : LinearIndependent ℚ ((fun j : Option ι => match j with | none => (1 : ℝ) | some i => α i)))
    (θ : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ ∃ z : ι → ℤ,
      ∀ i, |(q : ℝ) * α i - (z i : ℝ) - θ i| < ε :=
  exists_simultaneous_approximation_of_denseRange α
    (denseRange_zsmul_of_linearIndependent hα) θ hε N

end WuYan
