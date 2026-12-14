import Mathlib

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.NumberTheory.PiExponent.Polynomials.HomogeneousPrimeFactor
noncomputable section
namespace OAI
namespace PiExponentJets.W22
local instance ddLocal30x3z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Finite σ]
omit [Finite σ] in
theorem homogeneous_colon_singleton
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsHomogeneous d) :
    (I.colon {f}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  intro n a ha
  apply Submodule.mem_colon_singleton.mpr
  have haf : a * f ∈ I := by simpa only [smul_eq_mul] using
    (Submodule.mem_colon_singleton.mp ha)
  have h := hI (n + d) haf
  rw [DirectSum.coe_decompose_mul_add_of_right_mem
    (MvPolynomial.homogeneousSubmodule σ k) hf] at h
  exact h
theorem exists_homogeneous_prime_colon
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hproper : I ≠ ⊤) :
    ∃ (d : ℕ) (f : MvPolynomial σ k), f.IsHomogeneous d ∧ f ∉ I ∧
      (I.colon {f}).IsPrime := by
  classical
  let candidates : Ideal (MvPolynomial σ k) → Prop := fun P =>
    ∃ d f, f.IsHomogeneous d ∧ f ∉ I ∧ P = I.colon {f}
  have hnonempty : ∃ P, candidates P := by
    refine ⟨I.colon {(1 : MvPolynomial σ k)}, 0, 1, ?_, ?_, rfl⟩
    · exact MvPolynomial.isHomogeneous_one σ k
    · exact fun h => hproper (Ideal.eq_top_of_isUnit_mem I h isUnit_one)
  obtain ⟨P, hP, hmax⟩ := exists_maximal_of_wellFoundedGT candidates hnonempty
  obtain ⟨d, f, hf, hfI, rfl⟩ := hP
  refine ⟨d, f, hf, hfI, ?_⟩
  apply (homogeneous_colon_singleton I hI hf).isPrime_of_homogeneous_mem_or_mem
  · intro htop
    have h : (1 : MvPolynomial σ k) ∈ I.colon {f} := by
      rw [htop]
      trivial
    exact hfI (by simpa only [Submodule.mem_colon_singleton, one_smul] using h)
  · intro a b ha hb hab
    by_cases hbI : b ∈ I.colon {f}
    · exact Or.inr hbI
    · left
      obtain ⟨e, he⟩ := hb
      have hb' : b.IsHomogeneous e := he
      have hbf : (b * f).IsHomogeneous (e + d) := hb'.mul hf
      have hbfI : b * f ∉ I := by
        simpa only [Submodule.mem_colon_singleton, smul_eq_mul] using hbI
      have hle : I.colon {f} ≤ I.colon {b * f} := by
        intro r hr
        apply Submodule.mem_colon_singleton.mpr
        have hrf : r * f ∈ I := by
          simpa only [smul_eq_mul] using (Submodule.mem_colon_singleton.mp hr)
        simpa only [smul_eq_mul, mul_left_comm r b f] using I.mul_mem_left b hrf
      have hback : I.colon {b * f} ≤ I.colon {f} :=
        hmax ⟨e + d, b * f, hbf, hbfI, rfl⟩ hle
      apply hback
      apply Submodule.mem_colon_singleton.mpr
      simpa only [smul_eq_mul, mul_assoc] using (Submodule.mem_colon_singleton.mp hab)
end PiExponentJets.W22
end OAI
end

-- DistinctDistances.TrackC.Basic
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ
abbrev Flat (d k : ℕ) :=
  {H : AffineSubspace ℝ (E d) // (H : Set (E d)).Nonempty ∧ Module.finrank ℝ H.direction = k}
abbrev Line (d : ℕ) := Flat d 1
abbrev Plane (d : ℕ) := Flat d 2
abbrev PFlat (K : Type*) [Field K] (n k : ℕ) :=
  {L : Submodule K (Fin n → K) // Module.finrank K L = k}
abbrev Motion (d : ℕ) := AffineIsometryEquiv ℝ (E d) (E d)
def FiniteCardBound {α : Type*} (S : Set α) (b : ℝ) : Prop :=
  S.Finite ∧ (S.ncard : ℝ) ≤ b
noncomputable def pointsOn {d k : ℕ} (X : Finset (E d)) (H : Flat d k) :
    Finset (E d) := by
  classical
  exact X.filter (fun x => x ∈ H.1)
noncomputable def pointsIn {d : ℕ} (X : Finset (E d)) (S : Set (E d)) :
    Finset (E d) := by
  classical
  exact X.filter (fun x => x ∈ S)
noncomputable def lineMultiplicity {d : ℕ} (L : Finset (Line d)) (x : E d) : ℕ := by
  classical
  exact (L.filter (fun l => x ∈ l.1)).card
noncomputable def incidences {d : ℕ} (X : Finset (E d)) (L : Finset (Line d)) : ℕ :=
  ∑ x ∈ X, lineMultiplicity L x
def richPoints {d : ℕ} (L : Finset (Line d)) (k : ℕ) : Set (E d) :=
  {x | k ≤ lineMultiplicity L x}
def richLines {d : ℕ} (X : Finset (E d)) (k : ℝ) : Set (Line d) :=
  {l | k ≤ (pointsOn X l).card}
def planeCap (L : Finset (Line 3)) (B : ℝ) : Prop :=
  ∀ H : Plane 3, ((L.filter (fun l => l.1 ≤ H.1)).card : ℝ) ≤ B
def cloudLineCap {d : ℕ} (X : Finset (E d)) (B : ℝ) : Prop :=
  ∀ l : Line d, ((pointsOn X l).card : ℝ) ≤ B
noncomputable def positiveDistances {d : ℕ} (X : Finset (E d)) : Finset ℝ := by
  classical
  exact X.offDiag.image (fun xy => dist xy.1 xy.2)
noncomputable def matchPoints {d : ℕ} (X Y : Finset (E d)) (g : Motion d) :
    Finset (E d) := by
  classical
  exact X.filter (fun x => g x ∈ Y)
noncomputable def matchCount {d : ℕ} (X Y : Finset (E d)) (g : Motion d) : ℕ :=
  (matchPoints X Y g).card
def richMotions {d : ℕ} (X Y : Finset (E d)) (k : ℝ) : Set (Motion d) :=
  {g | k ≤ (matchCount X Y g : ℝ)}
def FiniteSquareBound {d : ℕ} (X Y : Finset (E d)) (k b : ℝ) : Prop :=
  (richMotions X Y k).Finite ∧
    ∀ G : Finset (Motion d), (∀ g ∈ G, g ∈ richMotions X Y k) →
      ∑ g ∈ G, (matchCount X Y g : ℝ) ^ 2 ≤ b
def evalR {d : ℕ} (f : Poly d) (x : E d) : ℝ := MvPolynomial.eval x f
def zeroSet {d : ℕ} (f : Poly d) : Set (E d) := {x | evalR f x = 0}
def onPolynomial {d k : ℕ} (f : Poly d) (H : Flat d k) : Prop :=
  ∀ x ∈ H.1, evalR f x = 0
def gradient (f : Poly 3) (x : E 3) : Fin 3 → ℝ :=
  fun i => evalR (MvPolynomial.pderiv i f) x
def hessian (f : Poly 3) (x : E 3) (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    u i * v j * evalR (MvPolynomial.pderiv i (MvPolynomial.pderiv j f)) x
def criticalPoint (f : Poly 3) (x : E 3) : Prop :=
  evalR f x = 0 ∧ ∀ i, gradient f x i = 0
def regularPoint (f : Poly 3) (x : E 3) : Prop :=
  evalR f x = 0 ∧ ∃ i, gradient f x i ≠ 0
def flatPoint (f : Poly 3) (x : E 3) : Prop :=
  regularPoint f x ∧ ∀ u v : Fin 3 → ℝ,
    (∑ i : Fin 3, gradient f x i * u i) = 0 →
    (∑ i : Fin 3, gradient f x i * v i) = 0 → hessian f x u v = 0
def criticalLine (f : Poly 3) (l : Line 3) : Prop :=
  ∀ x ∈ l.1, criticalPoint f x
def flatLine (f : Poly 3) (l : Line 3) : Prop :=
  onPolynomial f l ∧ ¬ criticalLine f l ∧
    ∀ x ∈ l.1, regularPoint f x → flatPoint f x
def inPlaneComponent (f : Poly 3) (l : Line 3) : Prop :=
  ∃ p : Poly 3, p.totalDegree = 1 ∧ p ∣ f ∧ onPolynomial p l
def mapsLine (g : Motion 3) (l l' : Line 3) : Prop :=
  g '' (l.1 : Set (E 3)) = (l'.1 : Set (E 3))
def parallel (l l' : Line 3) : Prop := l.1.direction = l'.1.direction
noncomputable def lineSeparation (l l' : Line 3) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ l.1, ∃ y ∈ l'.1, r = dist x y}
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.PolynomialCalculus
noncomputable section
open scoped BigOperators
namespace DistinctDistances.TrackC
@[simp] theorem evalR_C (d : ℕ) (c : ℝ) :
    evalR (MvPolynomial.C c : Poly d) = (fun _ : E d => c) := by
  funext x
  simp [evalR]
@[simp] theorem evalR_add {d : ℕ} (f g : Poly d) :
    evalR (f + g) = evalR f + evalR g := by
  funext x
  simp [evalR]
@[simp] theorem evalR_mul_X {d : ℕ} (f : Poly d) (j : Fin d) :
    evalR (f * MvPolynomial.X j) = evalR f * (fun x : E d => x j) := by
  funext x
  simp [evalR]
noncomputable def coordinateL (d : ℕ) (i : Fin d) : E d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap
@[simp] theorem coordinateL_apply (d : ℕ) (i : Fin d) (x : E d) :
    coordinateL d i x = x i := rfl
noncomputable def polynomialDifferential {d : ℕ} (f : Poly d) (x : E d) : E d →L[ℝ] ℝ :=
  ∑ i : Fin d, evalR (MvPolynomial.pderiv i f) x • coordinateL d i
@[simp] theorem polynomialDifferential_apply {d : ℕ} (f : Poly d) (x v : E d) :
    polynomialDifferential f x v = ∑ i : Fin d, evalR (MvPolynomial.pderiv i f) x * v i := by
  simp [polynomialDifferential]
private theorem polynomialDifferential_add {d : ℕ} (f g : Poly d) (x : E d) :
    polynomialDifferential (f + g) x = polynomialDifferential f x + polynomialDifferential g x := by
  ext v
  simp [polynomialDifferential_apply, evalR, add_mul, Finset.sum_add_distrib]
private theorem polynomialDifferential_mul_X {d : ℕ} (f : Poly d) (j : Fin d) (x : E d) :
    polynomialDifferential (f * MvPolynomial.X j) x =
      x j • polynomialDifferential f x + evalR f x • coordinateL d j := by
  ext v
  simp [polynomialDifferential_apply, evalR, MvPolynomial.pderiv_X,
    Pi.single_apply, apply_ite, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
    Finset.mul_sum, mul_assoc, add_comm]
theorem polynomial_hasFDerivAt (d : ℕ) (f : Poly d) (x : E d) :
    HasFDerivAt (evalR f) (polynomialDifferential f x) x := by
  induction f using MvPolynomial.induction_on generalizing x with
  | C c =>
    simpa [evalR, polynomialDifferential] using (hasFDerivAt_const c x :
      HasFDerivAt (fun _ : E d => c) (0 : E d →L[ℝ] ℝ) x)
  | add f g hf hg =>
    simpa [evalR_add, polynomialDifferential_add] using (hf x).add (hg x)
  | mul_X f j hf =>
    have hcoord : HasFDerivAt (fun z : E d => z j) (coordinateL d j) x :=
      (coordinateL d j).hasFDerivAt
    simpa [evalR_mul_X, polynomialDifferential_mul_X, evalR, add_comm] using (hf x).mul hcoord
theorem polynomial_contDiff (d : ℕ) (f : Poly d) (n : WithTop ℕ∞) :
    ContDiff ℝ n (evalR f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa only [evalR_C] using (contDiff_const : ContDiff ℝ n (fun _ : E d => c))
  | add f g hf hg =>
    rw [evalR_add]
    change ContDiff ℝ n (fun z : E d => evalR f z + evalR g z)
    exact hf.add hg
  | mul_X f j hf =>
    have hcoord : ContDiff ℝ n (fun z : E d => z j) := (coordinateL d j).contDiff
    rw [evalR_mul_X]
    change ContDiff ℝ n (fun z : E d => evalR f z * z j)
    convert! hf.mul hcoord using 1
theorem polynomial_hasStrictFDerivAt (d : ℕ) (f : Poly d) (x : E d) :
    HasStrictFDerivAt (evalR f) (polynomialDifferential f x) x := by
  exact (polynomial_contDiff d f 1).contDiffAt.hasStrictFDerivAt'
    (polynomial_hasFDerivAt d f x) one_ne_zero
theorem polynomial_pderiv_commute (d : ℕ) (f : Poly d) (i j : Fin d) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  by_cases hij : i = j
  · subst j
    rfl
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f k hf =>
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp_all [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        apply_ite, add_comm, add_left_comm, add_assoc]
theorem polynomialDifferential_single (d : ℕ) (f : Poly d) (x : E d) (i : Fin d) :
    polynomialDifferential f x (EuclideanSpace.single i 1) =
      evalR (MvPolynomial.pderiv i f) x := by
  simp [polynomialDifferential_apply, EuclideanSpace.single, Pi.single_apply]
theorem regular_polynomial_differential_surjective (f : Poly 3) (x : E 3)
    (hx : regularPoint f x) : Function.Surjective (polynomialDifferential f x) := by
  obtain ⟨i, hi⟩ := hx.2
  change evalR (MvPolynomial.pderiv i f) x ≠ 0 at hi
  intro t
  refine ⟨(t / evalR (MvPolynomial.pderiv i f) x) • EuclideanSpace.single i 1, ?_⟩
  rw [map_smul, polynomialDifferential_single, smul_eq_mul, div_mul_cancel₀ _ hi]
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.SurfaceCharts
noncomputable section
open scoped Topology
namespace DistinctDistances.TrackC
private theorem scalar_kernel_complemented (D : E 3 →L[ℝ] ℝ)
    (hD : Function.Surjective D) : D.ker.ClosedComplemented := by
  obtain ⟨w, hw⟩ := hD 1
  let P : E 3 →L[ℝ] E 3 := ContinuousLinearMap.id ℝ (E 3) - D.smulRight w
  have hP (v : E 3) : P v ∈ D.ker := by
    change D (P v) = 0
    simp [P, hw]
  refine ⟨P.codRestrict D.ker hP, ?_⟩
  intro v
  apply Subtype.ext
  change P v = v
  have hv : D v = 0 := v.property
  simp [P, hv]
noncomputable def polynomialSurfaceData (f : Poly 3) (x : E 3)
    (hx : regularPoint f x) :
    ImplicitFunctionData ℝ (E 3) ℝ (polynomialDifferential f x).ker :=
  HasStrictFDerivAt.implicitFunctionDataOfComplemented (evalR f) (polynomialDifferential f x)
    (polynomial_hasStrictFDerivAt 3 f x)
    (LinearMap.range_eq_top.mpr (regular_polynomial_differential_surjective f x hx))
    (scalar_kernel_complemented _ (regular_polynomial_differential_surjective f x hx))
@[simp] theorem polynomialSurfaceData_pt (f : Poly 3) (x : E 3) (hx : regularPoint f x) :
    (polynomialSurfaceData f x hx).pt = x := rfl
@[simp] theorem polynomialSurfaceData_leftFun (f : Poly 3) (x : E 3) (hx : regularPoint f x) :
    (polynomialSurfaceData f x hx).leftFun = evalR f := rfl
theorem polynomialSurfaceData_rightDeriv_subtype (f : Poly 3) (x : E 3)
    (hx : regularPoint f x) :
    (polynomialSurfaceData f x hx).rightDeriv.comp (polynomialDifferential f x).ker.subtypeL =
      ContinuousLinearMap.id ℝ (polynomialDifferential f x).ker := by
  apply ContinuousLinearMap.ext
  intro u
  change (Classical.choose (scalar_kernel_complemented (polynomialDifferential f x)
    (regular_polynomial_differential_surjective f x hx))) u = u
  exact Classical.choose_spec (scalar_kernel_complemented (polynomialDifferential f x)
    (regular_polynomial_differential_surjective f x hx)) u
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.SurfacePatch
noncomputable section
open Filter
open scoped Topology ContDiff
namespace DistinctDistances.TrackC
@[simp] theorem polynomialSurfaceData_rightFun_self (f : Poly 3) (x : E 3)
    (hx : regularPoint f x) : (polynomialSurfaceData f x hx).rightFun x = 0 := by
  simp [polynomialSurfaceData, HasStrictFDerivAt.implicitFunctionDataOfComplemented]
noncomputable def polynomialSurfaceParam (f : Poly 3) (x : E 3) (hx : regularPoint f x) :
    (polynomialDifferential f x).ker → E 3 :=
  (polynomialSurfaceData f x hx).implicitFunction 0
@[simp] theorem polynomialSurfaceParam_zero (f : Poly 3) (x : E 3) (hx : regularPoint f x) :
    polynomialSurfaceParam f x hx 0 = x := by
  have h := (polynomialSurfaceData f x hx).implicitFunction_apply_image.self_of_nhds
  simpa [polynomialSurfaceParam, hx.1] using h
theorem polynomialSurfaceParam_hasStrictFDerivAt (f : Poly 3) (x : E 3)
    (hx : regularPoint f x) : HasStrictFDerivAt (polynomialSurfaceParam f x hx)
      (polynomialDifferential f x).ker.subtypeL 0 := by
  let φ := polynomialSurfaceData f x hx
  have hright : φ.rightDeriv.comp (polynomialDifferential f x).ker.subtypeL =
      ContinuousLinearMap.id ℝ (polynomialDifferential f x).ker :=
    polynomialSurfaceData_rightDeriv_subtype f x hx
  have hleft : φ.leftDeriv.comp (polynomialDifferential f x).ker.subtypeL = 0 := by
    ext u
    exact u.property
  have h := φ.hasStrictFDerivAt_implicitFunction _ hright hleft
  simpa [φ, polynomialSurfaceParam, hx.1] using h
theorem polynomialSurfaceParam_eventually_zero (f : Poly 3) (x : E 3)
    (hx : regularPoint f x) : ∀ᶠ u in 𝓝 (0 : (polynomialDifferential f x).ker),
      evalR f (polynomialSurfaceParam f x hx u) = 0 := by
  let φ := polynomialSurfaceData f x hx
  have hbase : φ.prodFun φ.pt = (0, 0) := by
    simp [φ, ImplicitFunctionData.prodFun, hx.1]
  have h := φ.leftFun_implicitFunction
  rw [hbase] at h
  have ht : Tendsto (fun u : (polynomialDifferential f x).ker => ((0 : ℝ), u))
      (𝓝 0) (𝓝 (0, 0)) := by
    simpa only [nhds_prod_eq, id_eq] using
      (tendsto_const_nhds.prodMk (tendsto_id : Tendsto (fun u : (polynomialDifferential f x).ker => u)
        (𝓝 0) (𝓝 0)))
  simpa [φ, polynomialSurfaceParam] using ht.eventually h
theorem polynomialSurfaceParam_eventually_rightFun (f : Poly 3) (x : E 3)
    (hx : regularPoint f x) : ∀ᶠ u in 𝓝 (0 : (polynomialDifferential f x).ker),
      (polynomialSurfaceData f x hx).rightFun (polynomialSurfaceParam f x hx u) = u := by
  let φ := polynomialSurfaceData f x hx
  have hbase : φ.prodFun φ.pt = (0, 0) := by
    simp [φ, ImplicitFunctionData.prodFun, hx.1]
  have h := φ.rightFun_implicitFunction
  rw [hbase] at h
  have ht : Tendsto (fun u : (polynomialDifferential f x).ker => ((0 : ℝ), u))
      (𝓝 0) (𝓝 (0, 0)) := by
    simpa only [nhds_prod_eq, id_eq] using
      (tendsto_const_nhds.prodMk (tendsto_id : Tendsto (fun u : (polynomialDifferential f x).ker => u)
        (𝓝 0) (𝓝 0)))
  simpa [φ, polynomialSurfaceParam] using ht.eventually h
theorem polynomialSurfaceParam_contDiffAt (f : Poly 3) (x : E 3)
    (hx : regularPoint f x) :
    ContDiffAt ℝ ∞ (polynomialSurfaceParam f x hx) 0 := by
  let φ := polynomialSurfaceData f x hx
  have hrightFun : φ.rightFun = (fun y : E 3 => φ.rightDeriv (y-x)) := rfl
  have hright : ContDiff ℝ ∞ φ.rightFun := by
    rw [hrightFun]
    have hshift : ContDiff ℝ ∞ (fun y : E 3 => y-x) :=
      (contDiff_id : ContDiff ℝ ∞ (id : E 3 → E 3)).sub contDiff_const
    exact φ.rightDeriv.contDiff.comp hshift
  have hsmooth : ContDiff ℝ ∞ φ.prodFun := by
    change ContDiff ℝ ∞ (fun y : E 3 => (evalR f y, φ.rightFun y))
    exact (polynomial_contDiff 3 f ∞).prodMk hright
  let L := φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv
    φ.range_leftDeriv φ.range_rightDeriv φ.isCompl_ker
  have hderiv : HasFDerivAt φ.prodFun (L : E 3 →L[ℝ] ℝ × (polynomialDifferential f x).ker) x :=
    φ.hasStrictFDerivAt.hasFDerivAt
  have hbase : φ.prodFun x = (0, 0) := by
    simp [φ, ImplicitFunctionData.prodFun, hx.1]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hinv := hsmooth.contDiffAt.to_localInverse hderiv hn
  rw [hbase] at hinv
  have hpair : ContDiffAt ℝ ∞
      (fun u : (polynomialDifferential f x).ker => ((0 : ℝ), u)) 0 :=
    contDiff_const.contDiffAt.prodMk contDiff_id.contDiffAt
  have hcomp := hinv.comp 0 hpair
  convert! hcomp using 1
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.FlatDifferential
noncomputable section
open scoped BigOperators
namespace DistinctDistances.TrackC
noncomputable def hessianRow (f : Poly 3) (x : E 3) (i : Fin 3) (v : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, v j * evalR (MvPolynomial.pderiv i (MvPolynomial.pderiv j f)) x
private theorem hessian_sub_left (f : Poly 3) (x : E 3) (u w v : Fin 3 → ℝ) :
    hessian f x (u-w) v = hessian f x u v - hessian f x w v := by
  simp [hessian, sub_mul, Finset.sum_sub_distrib]
private theorem hessian_smul_left (f : Poly 3) (x : E 3) (a : ℝ) (u v : Fin 3 → ℝ) :
    hessian f x (a • u) v = a * hessian f x u v := by
  simp [hessian, Finset.mul_sum, mul_assoc]
private theorem hessian_single_left (f : Poly 3) (x : E 3) (i : Fin 3) (v : Fin 3 → ℝ) :
    hessian f x (Pi.single i 1) v = hessianRow f x i v := by
  simp [hessian, hessianRow, Pi.single_apply, ite_mul]
theorem flat_hessian_normal (f : Poly 3) (x : E 3) (hflat : flatPoint f x)
    (v : Fin 3 → ℝ) (hv : ∑ k : Fin 3, gradient f x k * v k = 0) (i j : Fin 3) :
    gradient f x i * hessianRow f x j v = gradient f x j * hessianRow f x i v := by
  classical
  let u : Fin 3 → ℝ := gradient f x i • Pi.single j 1 - gradient f x j • Pi.single i 1
  have hu : ∑ k : Fin 3, gradient f x k * u k = 0 := by
    simp [u, Pi.single_apply, mul_sub, sub_mul, mul_ite, ite_mul, Finset.sum_sub_distrib,
      mul_assoc, mul_comm]
  have h := hflat.2 u v hu hv
  rw [show u = gradient f x i • Pi.single j 1 - gradient f x j • Pi.single i 1 from rfl,
    hessian_sub_left, hessian_smul_left, hessian_smul_left,
    hessian_single_left, hessian_single_left] at h
  exact sub_eq_zero.mp h
theorem flat_differential_normal (f : Poly 3) (x : E 3) (hflat : flatPoint f x)
    (v : E 3) (hv : polynomialDifferential f x v = 0) (i j : Fin 3) :
    gradient f x i * polynomialDifferential (MvPolynomial.pderiv j f) x v =
      gradient f x j * polynomialDifferential (MvPolynomial.pderiv i f) x v := by
  have h := flat_hessian_normal f x hflat v
    (by simpa [polynomialDifferential_apply, gradient, mul_comm] using hv) i j
  simpa [polynomialDifferential_apply, hessianRow, polynomial_pderiv_commute, mul_comm] using h
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.NormalRatios
noncomputable section
namespace DistinctDistances.TrackC
noncomputable def normalRatio (f : Poly 3) (i j : Fin 3) (x : E 3) : ℝ :=
  gradient f x j / gradient f x i
noncomputable def normalRatioDifferential (f : Poly 3) (i j : Fin 3) (x : E 3) :
    E 3 →L[ℝ] ℝ :=
  (gradient f x i)⁻¹ • polynomialDifferential (MvPolynomial.pderiv j f) x +
    (-(gradient f x j) / (gradient f x i)^2) •
      polynomialDifferential (MvPolynomial.pderiv i f) x
theorem normalRatio_hasFDerivAt (f : Poly 3) (x : E 3) (i j : Fin 3)
    (hi : gradient f x i ≠ 0) :
    HasFDerivAt (normalRatio f i j) (normalRatioDifferential f i j x) x := by
  have hnum := polynomial_hasFDerivAt 3 (MvPolynomial.pderiv j f) x
  have hden := polynomial_hasFDerivAt 3 (MvPolynomial.pderiv i f) x
  have hinv := (hasFDerivAt_inv hi).comp x hden
  have h := hnum.mul hinv
  convert! h using 1
  ext v
  simp [normalRatioDifferential, gradient, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, div_eq_mul_inv, Function.comp_def]
  simp only [Fin.sum_univ_succ]
  ring
theorem normalRatioDifferential_tangent_zero (f : Poly 3) (x : E 3)
    (hflat : flatPoint f x) (i j : Fin 3) (hi : gradient f x i ≠ 0)
    (v : E 3) (hv : polynomialDifferential f x v = 0) :
    normalRatioDifferential f i j x v = 0 := by
  have h := flat_differential_normal f x hflat v hv i j
  simp only [normalRatioDifferential, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp [hi]
  nlinarith [h]
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.SurfaceNormals
noncomputable section
open Filter
open scoped Topology
namespace DistinctDistances.TrackC
theorem surfaceParam_normalRatio_hasFDerivAt_zero (f : Poly 3) (x : E 3)
    (hx : regularPoint f x) (u : (polynomialDifferential f x).ker) (i j : Fin 3)
    (hψ : DifferentiableAt ℝ (polynomialSurfaceParam f x hx) u)
    (hzero : ∀ᶠ v in 𝓝 u, evalR f (polynomialSurfaceParam f x hx v) = 0)
    (hflat : flatPoint f (polynomialSurfaceParam f x hx u))
    (hi : gradient f (polynomialSurfaceParam f x hx u) i ≠ 0) :
    HasFDerivAt (𝕜 := ℝ) (fun v => normalRatio f i j (polynomialSurfaceParam f x hx v)) 0 u := by
  let ψ := polynomialSurfaceParam f x hx
  let z := ψ u
  have hψderiv : HasFDerivAt (𝕜 := ℝ) ψ (fderiv ℝ ψ u) u := hψ.hasFDerivAt
  have hchain := (polynomial_hasFDerivAt 3 f z).comp u hψderiv
  have hconst : HasFDerivAt (𝕜 := ℝ) (fun v => evalR f (ψ v)) 0 u :=
    (hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq hzero
  have hkernel : (polynomialDifferential f z).comp (fderiv ℝ ψ u) = 0 :=
    hchain.unique hconst
  have hnormal := (normalRatio_hasFDerivAt f z i j hi).comp u hψderiv
  have hnormalzero : (normalRatioDifferential f i j z).comp (fderiv ℝ ψ u) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply normalRatioDifferential_tangent_zero f z hflat i j hi
    have h := congrArg (fun D : (polynomialDifferential f x).ker →L[ℝ] ℝ => D v) hkernel
    simpa using h
  simpa only [hnormalzero, Function.comp_def] using hnormal
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.ConstantNormal
noncomputable section
open Filter
open scoped Topology
namespace DistinctDistances.TrackC
theorem surface_normalRatio_const_on_ball (f : Poly 3) (x : E 3)
    (hx : regularPoint f x) (i j : Fin 3) (r : ℝ) (hr : 0 < r)
    (hψ : ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      DifferentiableAt ℝ (polynomialSurfaceParam f x hx) u)
    (hflat : ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      flatPoint f (polynomialSurfaceParam f x hx u))
    (hi : ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      gradient f (polynomialSurfaceParam f x hx u) i ≠ 0) :
    ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      normalRatio f i j (polynomialSurfaceParam f x hx u) = normalRatio f i j x := by
  let s := Metric.ball (0 : (polynomialDifferential f x).ker) r
  let N := fun u => normalRatio f i j (polynomialSurfaceParam f x hx u)
  have hderiv (u) (hu : u ∈ s) : HasFDerivAt (𝕜 := ℝ) N 0 u := by
    apply surfaceParam_normalRatio_hasFDerivAt_zero f x hx u i j (hψ u hu)
    · filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
      exact (hflat v hv).1.1
    · exact hflat u hu
    · exact hi u hu
  have hdiff : DifferentiableOn ℝ N s := fun u hu =>
    (hderiv u hu).differentiableAt.differentiableWithinAt
  have hzero : ∀ u ∈ s, fderivWithin ℝ N s u = 0 := by
    intro u hu
    exact (hderiv u hu).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hu)
  intro u hu
  have hconst := (convex_ball (0 : (polynomialDifferential f x).ker) r).is_const_of_fderivWithin_eq_zero hdiff hzero hu (Metric.mem_ball_self hr)
  simpa [N] using hconst
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.FixedTangents
noncomputable section
open Filter
open scoped Topology BigOperators
namespace DistinctDistances.TrackC
theorem normalRatio_equal_tangent (f : Poly 3) (x y : E 3) (i : Fin 3)
    (hxi : gradient f x i ≠ 0) (hyi : gradient f y i ≠ 0)
    (hN : ∀ j : Fin 3, normalRatio f i j y = normalRatio f i j x)
    (v : E 3) (hv : polynomialDifferential f y v = 0) :
    polynomialDifferential f x v = 0 := by
  have hcross (j : Fin 3) : gradient f y j * gradient f x i =
      gradient f x j * gradient f y i :=
    (div_eq_div_iff hyi hxi).mp (hN j)
  have hsum : gradient f y i * polynomialDifferential f x v =
      gradient f x i * polynomialDifferential f y v := by
    simp only [polynomialDifferential_apply]
    simp only [gradient] at hcross ⊢
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have h := congrArg (fun t : ℝ => t * v j) (hcross j)
    simpa [mul_assoc, mul_comm, mul_left_comm] using h.symm
  rw [hv, mul_zero] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left hyi
theorem surfaceParam_derivative_tangent (f : Poly 3) (x : E 3) (hx : regularPoint f x)
    (u : (polynomialDifferential f x).ker)
    (hψ : DifferentiableAt ℝ (polynomialSurfaceParam f x hx) u)
    (hzero : ∀ᶠ w in 𝓝 u, evalR f (polynomialSurfaceParam f x hx w) = 0)
    (v : (polynomialDifferential f x).ker) :
    polynomialDifferential f (polynomialSurfaceParam f x hx u)
      (fderiv ℝ (polynomialSurfaceParam f x hx) u v) = 0 := by
  let ψ := polynomialSurfaceParam f x hx
  have hchain := (polynomial_hasFDerivAt 3 f (ψ u)).comp u hψ.hasFDerivAt
  have hconst : HasFDerivAt (𝕜 := ℝ) (fun w => evalR f (ψ w)) 0 u :=
    (hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq hzero
  have hD : (polynomialDifferential f (ψ u)).comp (fderiv ℝ ψ u) = 0 :=
    hchain.unique hconst
  have h := congrArg (fun D : (polynomialDifferential f x).ker →L[ℝ] ℝ => D v) hD
  simpa using h
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.AffinePatch
noncomputable section
open Filter
open scoped Topology
namespace DistinctDistances.TrackC
theorem surface_param_in_tangent_plane (f : Poly 3) (x : E 3)
    (hx : regularPoint f x) (i : Fin 3) (r : ℝ) (hr : 0 < r)
    (hψ : ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      DifferentiableAt ℝ (polynomialSurfaceParam f x hx) u)
    (hflat : ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      flatPoint f (polynomialSurfaceParam f x hx u))
    (hi : ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      gradient f (polynomialSurfaceParam f x hx u) i ≠ 0) :
    ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      polynomialDifferential f x (polynomialSurfaceParam f x hx u - x) = 0 := by
  let s := Metric.ball (0 : (polynomialDifferential f x).ker) r
  let q := fun u => polynomialDifferential f x (polynomialSurfaceParam f x hx u)
  have hxi : gradient f x i ≠ 0 := by
    simpa using hi 0 (Metric.mem_ball_self hr)
  have hN (j : Fin 3) := surface_normalRatio_const_on_ball f x hx i j r hr hψ hflat hi
  have hderiv (u) (hu : u ∈ s) : HasFDerivAt (𝕜 := ℝ) q 0 u := by
    have hzero : ∀ᶠ w in 𝓝 u, evalR f (polynomialSurfaceParam f x hx w) = 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with w hw
      exact (hflat w hw).1.1
    have hcomp := (polynomialDifferential f x).hasFDerivAt.comp u (hψ u hu).hasFDerivAt
    have hD : (polynomialDifferential f x).comp
        (fderiv ℝ (polynomialSurfaceParam f x hx) u) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      apply normalRatio_equal_tangent f x (polynomialSurfaceParam f x hx u) i hxi (hi u hu)
        (fun j => hN j u hu)
      exact surfaceParam_derivative_tangent f x hx u (hψ u hu) hzero v
    simpa only [hD, Function.comp_def] using hcomp
  have hdiff : DifferentiableOn ℝ q s := fun u hu =>
    (hderiv u hu).differentiableAt.differentiableWithinAt
  have hzero : ∀ u ∈ s, fderivWithin ℝ q s u = 0 := by
    intro u hu
    exact (hderiv u hu).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hu)
  intro u hu
  have hconst := (convex_ball (0 : (polynomialDifferential f x).ker) r).is_const_of_fderivWithin_eq_zero
    hdiff hzero hu (Metric.mem_ball_self hr)
  change polynomialDifferential f x (polynomialSurfaceParam f x hx u) =
    polynomialDifferential f x (polynomialSurfaceParam f x hx 0) at hconst
  rw [polynomialSurfaceParam_zero] at hconst
  rw [map_sub, hconst, sub_self]
theorem surface_param_eq_add_on_ball (f : Poly 3) (x : E 3)
    (hx : regularPoint f x) (i : Fin 3) (r : ℝ) (hr : 0 < r)
    (hψ : ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      DifferentiableAt ℝ (polynomialSurfaceParam f x hx) u)
    (hflat : ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      flatPoint f (polynomialSurfaceParam f x hx u))
    (hi : ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      gradient f (polynomialSurfaceParam f x hx u) i ≠ 0)
    (hproj : ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      (polynomialSurfaceData f x hx).rightFun (polynomialSurfaceParam f x hx u) = u) :
    ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      polynomialSurfaceParam f x hx u = x + (u : E 3) := by
  intro u hu
  have hT := surface_param_in_tangent_plane f x hx i r hr hψ hflat hi u hu
  let w : (polynomialDifferential f x).ker :=
    ⟨polynomialSurfaceParam f x hx u - x, hT⟩
  have hright := hproj u hu
  change (polynomialSurfaceData f x hx).rightDeriv (w : E 3) = u at hright
  have hId := congrArg (fun D : (polynomialDifferential f x).ker →L[ℝ]
      (polynomialDifferential f x).ker => D w)
    (polynomialSurfaceData_rightDeriv_subtype f x hx)
  change (polynomialSurfaceData f x hx).rightDeriv (w : E 3) = w at hId
  have hw : w = u := hId.symm.trans hright
  have hval := congrArg (fun v : (polynomialDifferential f x).ker => (v : E 3)) hw
  change polynomialSurfaceParam f x hx u - x = (u : E 3) at hval
  simpa only [add_comm] using sub_eq_iff_eq_add.mp hval
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.FlatPatch
noncomputable section
open Filter
open scoped Topology ContDiff
namespace DistinctDistances.TrackC
theorem flat_surface_tangent_patch (f : Poly 3) (x : E 3) (hx : regularPoint f x)
    (hflat : ∀ᶠ y in 𝓝 x, regularPoint f y → flatPoint f y) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      evalR f (x + (u : E 3)) = 0 := by
  obtain ⟨i, hi⟩ := hx.2
  let ψ := polynomialSurfaceParam f x hx
  have hψcont : ContinuousAt ψ 0 :=
    (polynomialSurfaceParam_hasStrictFDerivAt f x hx).continuousAt
  have hψtendsto : Tendsto ψ (𝓝 0) (𝓝 x) := by
    simpa [ψ] using hψcont.tendsto
  have hC1 : ContDiffAt ℝ 1 ψ 0 :=
    (polynomialSurfaceParam_contDiffAt f x hx).of_le (by simp)
  have hψdiff : ∀ᶠ u in 𝓝 (0 : (polynomialDifferential f x).ker),
      DifferentiableAt ℝ ψ u :=
    (hC1.eventually (by simp)).mono (fun u hu => hu.differentiableAt one_ne_zero)
  have hgcont : ContinuousAt (fun u => gradient f (ψ u) i) 0 := by
    change ContinuousAt ((evalR (MvPolynomial.pderiv i f)) ∘ ψ) 0
    exact (polynomial_contDiff 3 (MvPolynomial.pderiv i f) 0).continuous.continuousAt.comp hψcont
  have hg : ∀ᶠ u in 𝓝 (0 : (polynomialDifferential f x).ker), gradient f (ψ u) i ≠ 0 :=
    hgcont.eventually_ne (by simpa [ψ] using hi)
  have hz := polynomialSurfaceParam_eventually_zero f x hx
  have hproj := polynomialSurfaceParam_eventually_rightFun f x hx
  have hflatmap := hψtendsto.eventually hflat
  have hall : ∀ᶠ u in 𝓝 (0 : (polynomialDifferential f x).ker),
      DifferentiableAt ℝ ψ u ∧ flatPoint f (ψ u) ∧ gradient f (ψ u) i ≠ 0 ∧
      (polynomialSurfaceData f x hx).rightFun (ψ u) = u := by
    filter_upwards [hψdiff, hg, hz, hproj, hflatmap] with u hdu hgu hzu hpu hfu
    refine ⟨hdu, hfu ⟨hzu, i, hgu⟩, hgu, hpu⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨r, hr, ?_⟩
  intro u hu
  have heq := surface_param_eq_add_on_ball f x hx i r hr
    (fun v hv => (hball hv).1)
    (fun v hv => (hball hv).2.1)
    (fun v hv => (hball hv).2.2.1)
    (fun v hv => (hball hv).2.2.2) u hu
  have hzero := (hball hu).2.1.1.1
  change evalR f (polynomialSurfaceParam f x hx u) = 0 at hzero
  rw [heq] at hzero
  exact hzero
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.VectorRestriction
noncomputable section
namespace DistinctDistances.TrackC
noncomputable def polynomialVectorRestriction (f : Poly 3) (x v : E 3) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) f
theorem eval_polynomialVectorRestriction (f : Poly 3) (x v : E 3) (t : ℝ) :
    (polynomialVectorRestriction f x v).eval t = evalR f (x + t • v) := by
  let χ : Fin 3 → Polynomial ℝ :=
    fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X
  have h : (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C χ) =
      MvPolynomial.eval (x + t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp [χ]
      ring
  exact congrArg (fun H : Poly 3 →+* ℝ => H f) h
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.PlaneExtension
noncomputable section
open Filter
open scoped Topology
namespace DistinctDistances.TrackC
theorem plane_patch_extension (f : Poly 3) (x : E 3) (r : ℝ) (hr : 0 < r)
    (hpatch : ∀ u ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r,
      evalR f (x + (u : E 3)) = 0) :
    ∀ v : (polynomialDifferential f x).ker, evalR f (x + (v : E 3)) = 0 := by
  intro v
  let ε := r / (‖v‖ + 1)
  have hden : 0 < ‖v‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hr hden
  let p := polynomialVectorRestriction f x v
  have hroot (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) : p.IsRoot t := by
    have ht_abs : |t| < ε := abs_lt.mpr ht
    have hnorm : ‖t • v‖ < r := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
        _ < ε * (‖v‖ + 1) := mul_lt_mul_of_pos_right ht_abs hden
        _ = r := div_mul_cancel₀ r hden.ne'
    have hvball : t • v ∈ Metric.ball (0 : (polynomialDifferential f x).ker) r := by
      simpa only [Metric.mem_ball, dist_zero_right] using hnorm
    have hz := hpatch (t • v) hvball
    change (polynomialVectorRestriction f x (v : E 3)).eval t = 0
    rw [eval_polynomialVectorRestriction]
    simpa using hz
  have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.Ioo_infinite (by linarith : -ε < ε)).mono (fun t ht => hroot t ht))
  have h := congrArg (Polynomial.eval 1) hp
  simpa [p, eval_polynomialVectorRestriction] using h
theorem flat_surface_on_tangent_plane (f : Poly 3) (x : E 3) (hx : regularPoint f x)
    (hflat : ∀ᶠ y in 𝓝 x, regularPoint f y → flatPoint f y) :
    ∀ v : (polynomialDifferential f x).ker, evalR f (x + (v : E 3)) = 0 := by
  obtain ⟨r, hr, hpatch⟩ := flat_surface_tangent_patch f x hx hflat
  exact plane_patch_extension f x r hr hpatch
end DistinctDistances.TrackC
end
