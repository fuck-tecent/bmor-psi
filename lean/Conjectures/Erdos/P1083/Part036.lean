import Mathlib
import Conjectures.Erdos.P1083.Part033

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackA.PoolingCutSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open OAI.QuarticPowerFree
def pooling_cut_components {n : ℕ} (V : AffineVariety n) (f : Poly n) :
    AffineFamily.Family n :=
  Finset.univ.image (fun W : (V.cut f).Component => W.variety)
theorem pooling_cut_components_mem {n : ℕ} (V W : AffineVariety n) (f : Poly n)
    (hW : W ∈ pooling_cut_components V f) :
    W.IsComponentOf (V.ideal ⊔ Ideal.span {f}) := by
  obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hW
  have hp := P.property
  change P.val ∈ (V.ideal ⊔ Ideal.span {f}).radical.minimalPrimes at hp
  rwa [Ideal.radical_minimalPrimes] at hp
theorem pooling_cut_components_pure {n : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (f : Poly n) (hf : f ∉ V.ideal) (k : ℕ) (hdim : V.dimension = k+1) :
    AffineFamily.IsPure (pooling_cut_components V f) k := by
  letI : V.ideal.IsPrime := hV
  intro W hW
  have hp := pooling_cut_components_mem V W f hW
  letI : W.ideal.IsPrime := hp.isPrime
  exact ⟨hp.isPrime, proper_cut_component_dimension V.ideal W.ideal f hf hp hdim⟩
set_option maxHeartbeats 800000 in
theorem pooling_cut_components_degree {n : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (f : Poly n) (hf : f ∉ V.ideal) (k : ℕ) (hdim : V.dimension = k+1) :
    AffineFamily.degree (pooling_cut_components V f) ≤ (f.totalDegree : ℚ) * V.degree := by
  letI : V.ideal.IsPrime := hV
  let F := pooling_cut_components V f
  have h := proper_cut_sum_affineDegree_le V.ideal f hf hdim
    (fun W : F => W.val.ideal)
    (fun W => pooling_cut_components_mem V W.val f W.property)
    (by intro W Z he; exact Subtype.ext (AffineVariety.ext he))
  change (∑ W ∈ F, W.degree) ≤ _
  rw [← Finset.sum_coe_sort F]
  exact h
theorem pooling_cut_point {n : ℕ} (V : AffineVariety n) (f : Poly n) (x : Point n)
    (hx : x ∈ V.points) (hf : MvPolynomial.eval x f = 0) :
    ∃ W ∈ pooling_cut_components V f, x ∈ W.points := by
  have hcut : x ∈ (V.cut f).points := by
    rw [AffineVariety.cut, AffineVariety.points_ofIdeal]
    have hspan : Ideal.span {f} ≤ MvPolynomial.vanishingIdeal ℂ {x} := by
      apply Ideal.span_le.mpr
      rintro g rfl
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x g).mpr
        (by simpa only [MvPolynomial.aeval_eq_eval] using hf)
    have hV : V.ideal ≤ MvPolynomial.vanishingIdeal ℂ {x} := by
      intro g hg
      exact fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hx g hg
    intro g hg
    exact (sup_le hV hspan hg) x (Set.mem_singleton x)
  have hIx : (V.cut f).ideal ≤ MvPolynomial.vanishingIdeal ℂ {x} := by
    intro g hg
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x g).mpr (hcut g hg)
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hIx
  let W : (V.cut f).Component := ⟨P, hP⟩
  refine ⟨W.variety, Finset.mem_image.mpr ⟨W, Finset.mem_univ _, rfl⟩, ?_⟩
  intro g hg
  exact (hPx hg) x rfl
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackB.Compactification
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open LinearMap (BilinForm)
def segreVector {n m : ℕ} (x : Point n) (y : Point m) : Point (n * m) :=
  fun k => x (finProdFinEquiv.symm k).1 * y (finProdFinEquiv.symm k).2
theorem segreVector_ne_zero {n m : ℕ} (x : Point n) (y : Point m)
    (hx : x ≠ 0) (hy : y ≠ 0) : segreVector x y ≠ 0 := by
  intro hzero
  have hx' : ∃ i, x i ≠ 0 := by
    by_contra h
    push_neg at h
    apply hx
    funext i
    exact h i
  have hy' : ∃ j, y j ≠ 0 := by
    by_contra h
    push_neg at h
    apply hy
    funext j
    exact h j
  obtain ⟨i, hi⟩ := hx'
  obtain ⟨j, hj⟩ := hy'
  have hcoord := congrFun hzero (finProdFinEquiv (i, j))
  have hmul : x i * y j = 0 := by
    simpa [segreVector] using hcoord
  rcases mul_eq_zero.mp hmul with hi0 | hj0
  · exact hi hi0
  · exact hj hj0
def segrePoint {n m : ℕ} (p : ProjectivePoint n) (q : ProjectivePoint m) :
    ProjectivePoint (n * m) :=
  Projectivization.mk ℂ (segreVector p.rep q.rep)
    (segreVector_ne_zero _ _ p.rep_nonzero q.rep_nonzero)
def pairClosure {n m : ℕ} (T : Set (ProjectivePoint n × ProjectivePoint m)) :
    ProjectiveVariety (n * m) :=
  ProjectiveVariety.closure {w | ∃ p q, (p, q) ∈ T ∧ segrePoint p q = w}
def closedPairs {n m : ℕ} (T : Set (ProjectivePoint n × ProjectivePoint m)) :
    Set (ProjectivePoint n × ProjectivePoint m) :=
  {w | segrePoint w.1 w.2 ∈ pairClosure T}
def resolutionPairs (e : ℕ) : Set (ProjectivePoint e × ProjectivePoint (e + e)) :=
  {w | ∃ t : ℂ, firstPoint w.2.rep = t • w.1.rep ∧
    covectorOfPoint (secondPoint w.2.rep) w.1.rep = 0}
def liftedParameterPairs {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) :
    Set (ProjectivePoint e × ProjectivePoint (e + e)) :=
  {w | ∃ z v, joinPoints z v ∈ rulingPoints Γ H ∧ ∃ hv : v ≠ 0,
    w.1 = Projectivization.mk ℂ v hv ∧ w.2 = graphParameter C z v hv}
def liftedParameterBase {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) :=
  closedPairs (liftedParameterPairs C Γ H)
def incidenceCondition {e : ℕ} (C : SkewCoordinates e)
    (d : ProjectivePoint e) (p : ProjectivePoint (e + e))
    (x : ProjectivePoint (skewDim e + 1)) : Prop :=
  ∃ t : ℂ, firstPoint p.rep = t • d.rep ∧
    covectorOfPoint (secondPoint p.rep) d.rep = 0 ∧
    (x.rep 0, C.decode (Fin.tail x.rep)) ∈
      incidenceFiber d.rep t (covectorOfPoint (secondPoint p.rep))
def incidenceTriples {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) :
    Set ((ProjectivePoint e × ProjectivePoint (e + e)) × ProjectivePoint (skewDim e + 1)) :=
  {w | w.1 ∈ liftedParameterBase C Γ H ∧ incidenceCondition C w.1.1 w.1.2 w.2}
def tripleClosure {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o)) :
    ProjectiveVariety ((n * m) * o) :=
  ProjectiveVariety.closure {w | ∃ p q x, ((p, q), x) ∈ T ∧
    segrePoint (segrePoint p q) x = w}
def compactIncidence {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) :=
  tripleClosure (incidenceTriples C Γ H)
def incidencePointImage {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) :
    Set (ProjectivePoint (skewDim e + 1)) :=
  {x | ∃ d p, segrePoint (segrePoint d p) x ∈ compactIncidence C Γ H}
theorem parameterResolution_open (e : ℕ) (p : ProjectivePoint (e + e))
    (hp : p ∈ affineParameters e) :
    ∃! d : ProjectivePoint e, (d, p) ∈ resolutionPairs e := by
  change parameterValue p.rep = 0 ∧ firstPoint p.rep ≠ 0 at hp
  rcases hp with ⟨hpquad, hv⟩
  let v : Point e := firstPoint p.rep
  let y : Module.Dual ℂ (Point e) := covectorOfPoint (secondPoint p.rep)
  have hquad : y v = 0 := by simpa [y, v, parameterValue] using hpquad
  let d : ProjectivePoint e := Projectivization.mk ℂ v hv
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  let b : ℂ := (a⁻¹ : ℂˣ)
  have hba : b * (a : ℂ) = 1 := by simp [b]
  have hfirst : v = b • d.rep := by
    calc
      v = (1 : ℂ) • v := by simp
      _ = (b * (a : ℂ)) • v := by rw [hba]
      _ = b • ((a : ℂ) • v) := by rw [mul_smul]
      _ = b • d.rep := congrArg (fun x => b • x) ha
  have hy : y d.rep = 0 := by
    rw [← ha]
    simp [y, hquad]
  have hd : (d, p) ∈ resolutionPairs e := by
    change ∃ t, v = t • d.rep ∧ y d.rep = 0
    exact ⟨b, hfirst, hy⟩
  refine ⟨d, hd, ?_⟩
  intro d' hd'
  change ∃ t, v = t • d'.rep ∧ y d'.rep = 0 at hd'
  obtain ⟨c, hc, _⟩ := hd'
  have hcne : c ≠ 0 := by
    intro hczero
    apply hv
    calc
      v = c • d'.rep := hc
      _ = 0 := by simp [hczero]
  have hrel : c • d'.rep = b • d.rep := hc.symm.trans hfirst
  have hrep : d'.rep = (c⁻¹ * b) • d.rep := by
    calc
      d'.rep = (1 : ℂ) • d'.rep := by simp
      _ = (c⁻¹ * c) • d'.rep := by simp [hcne]
      _ = c⁻¹ • (c • d'.rep) := by rw [mul_smul]
      _ = c⁻¹ • (b • d.rep) := by rw [hrel]
      _ = (c⁻¹ * b) • d.rep := by rw [mul_smul]
  have hproj : Projectivization.mk ℂ d'.rep d'.rep_nonzero =
      Projectivization.mk ℂ d.rep d.rep_nonzero := by
    apply (Projectivization.mk_eq_mk_iff' ℂ d'.rep d.rep
      d'.rep_nonzero d.rep_nonzero).2
    exact ⟨c⁻¹ * b, hrep.symm⟩
  calc
    d' = Projectivization.mk ℂ d'.rep d'.rep_nonzero :=
      (Projectivization.mk_rep d').symm
    _ = Projectivization.mk ℂ d.rep d.rep_nonzero := hproj
    _ = d := Projectivization.mk_rep d
private def affineLinearPolynomial {n : ℕ} (ℓ : Point n →ₗ[ℂ] ℂ) : Poly n :=
  Finset.univ.sum fun i : Fin n => MvPolynomial.C (ℓ (Pi.single i 1)) * MvPolynomial.X i
private theorem affineLinearPolynomial_aeval {n : ℕ} (ℓ : Point n →ₗ[ℂ] ℂ)
    (z : Point n) :
    MvPolynomial.aeval z (affineLinearPolynomial ℓ) = ℓ z := by
  have hz : z = Finset.univ.sum (fun i : Fin n => z i • Pi.single i 1) := by
    ext i
    simp [Pi.single_apply]
  calc
    MvPolynomial.aeval z (affineLinearPolynomial ℓ) =
        Finset.univ.sum (fun i : Fin n => ℓ (Pi.single i 1) * z i) := by
      simp [affineLinearPolynomial]
    _ = ℓ z := by
      rw [hz, map_sum]
      simp [LinearMap.map_smul, smul_eq_mul, mul_comm, Pi.single_apply]
private theorem aeval_affineCurve {n : ℕ} (f : Poly n) (x y : Point n) (t : ℂ) :
    Polynomial.eval t
        (MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) f) =
      MvPolynomial.aeval (fun i => x i + t * y i) f := by
  change (Polynomial.evalRingHom t)
      (MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) f) = _
  rw [MvPolynomial.map_aeval]
  have hcoeff : (Polynomial.evalRingHom t).comp
      (algebraMap ℂ (Polynomial ℂ)) = RingHom.id ℂ := by
    ext c
    simp
  have hvars :
      (fun i : Fin n => (Polynomial.evalRingHom t)
        (Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i))) =
      (fun i => x i + t * y i) := by
    funext i
    simp
    ring
  rw [hcoeff, hvars]
  change MvPolynomial.eval₂ (RingHom.id ℂ) (fun i => x i + t * y i) f = _
  rw [MvPolynomial.eval₂_id]
  rfl
theorem evaluationFlat_projectiveClosure {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (hp : p ∈ affineParameters e) :
    (ProjectiveVariety.closure (affineEmbedding '' evaluationFlat C p)).points =
      {x : ProjectivePoint (skewDim e + 1) |
        (C.decode (Fin.tail x.rep)).val (firstPoint p.rep) =
          x.rep 0 • covectorOfPoint (secondPoint p.rep)} := by
  classical
  change parameterValue p.rep = 0 ∧ firstPoint p.rep ≠ 0 at hp
  let v : Point e := firstPoint p.rep
  let y : Module.Dual ℂ (Point e) := covectorOfPoint (secondPoint p.rep)
  have hv : v ≠ 0 := by simpa [v] using hp.2
  have hy : y v = 0 := by simpa [v, y, parameterValue] using hp.1
  let E : Point (skewDim e) →ₗ[ℂ] Module.Dual ℂ (Point e) :=
    (alternatingEvaluation v).comp C.decode.toLinearMap
  obtain ⟨D, hD, hDv⟩ := alternating_evaluation_surjective v hv y hy
  let z₀ : Point (skewDim e) := C.decode.symm ⟨D, hD⟩
  let a : Point (skewDim e + 1) := Fin.cons (1 : ℂ) z₀
  have hz₀ : E z₀ = y := by
    change alternatingEvaluation v (C.decode (C.decode.symm ⟨D, hD⟩)) = y
    rw [LinearEquiv.apply_symm_apply]
    exact hDv
  let tailMap : Point (skewDim e + 1) →ₗ[ℂ] Point (skewDim e) :=
    { toFun := Fin.tail
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply Set.ext
  intro x
  constructor
  · intro hx
    have hxzero : x.rep ∈ MvPolynomial.zeroLocus ℂ
        (ProjectiveVariety.vanishingIdeal
          (affineEmbedding '' evaluationFlat C p)) := by
      exact hx x.rep x.rep_nonzero (Projectivization.mk_rep x)
    have heq : E (Fin.tail x.rep) = x.rep 0 • y := by
      apply LinearMap.ext
      intro w
      let evalAtW : Module.Dual ℂ (Point e) →ₗ[ℂ] ℂ :=
        { toFun := fun f => f w
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      let ℓ : Point (skewDim e + 1) →ₗ[ℂ] ℂ :=
        (evalAtW.comp E).comp tailMap - (y w) • LinearMap.proj 0
      have hℓ (u : Point (skewDim e + 1)) :
          ℓ u = ((C.decode (Fin.tail u)).val v) w - u 0 * y w := by
        simp [ℓ, evalAtW, E, tailMap, alternatingEvaluation,
          LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul]
        linear_combination
      have hlinear : affineLinearPolynomial ℓ ∈
          MvPolynomial.vanishingIdeal ℂ
            (ProjectiveVariety.nonzeroRepresentatives
              (affineEmbedding '' evaluationFlat C p)) := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro q hq
        rcases hq with ⟨hqne, hqmem⟩
        change ∃ z ∈ evaluationFlat C p,
          affineEmbedding z = Projectivization.mk ℂ q hqne at hqmem
        rcases hqmem with ⟨z, hz, hqproj⟩
        let zvec : Point (skewDim e + 1) := Fin.cons (1 : ℂ) z
        have hzrep : zvec ≠ 0 := by
          intro h
          have h0 := congrFun h 0
          simpa [zvec] using h0
        have hscale : ∃ c : ℂ, c • zvec = q := by
          apply (Projectivization.mk_eq_mk_iff' ℂ q zvec hqne hzrep).mp
          simpa [affineEmbedding, zvec] using hqproj.symm
        obtain ⟨c, hc⟩ := hscale
        have hℓz : ℓ zvec = 0 := by
          rw [hℓ]
          have hEval : E z = y := hz
          have hw := congrArg (fun f : Module.Dual ℂ (Point e) => f w) hEval
          change (C.decode z).val v w = y w at hw
          have htail : Fin.tail zvec = z := by simp [zvec]
          rw [htail, hw]
          simp [zvec]
        rw [affineLinearPolynomial_aeval, ← hc, map_smul, hℓz]
        simp
      have heval := hxzero (affineLinearPolynomial ℓ) hlinear
      have hℓx : ℓ x.rep = 0 := by
        simpa [affineLinearPolynomial_aeval] using heval
      have hscalar := sub_eq_zero.mp (by simpa [hℓ] using hℓx)
      simpa [E, alternatingEvaluation, LinearMap.smul_apply, smul_eq_mul] using hscalar
    simpa [E, alternatingEvaluation] using heq
  · intro hx
    have heq : E (Fin.tail x.rep) = x.rep 0 • y := by
      simpa [E, alternatingEvaluation] using hx
    change ∀ (u : Point (skewDim e + 1)) (hu : u ≠ 0),
      Projectivization.mk ℂ u hu = x →
        u ∈ MvPolynomial.zeroLocus ℂ
          (ProjectiveVariety.vanishingIdeal
            (affineEmbedding '' evaluationFlat C p))
    intro u hu huproj
    obtain ⟨c, hc⟩ :=
      (Projectivization.mk_eq_mk_iff' ℂ u x.rep hu x.rep_nonzero).mp
        (huproj.trans (Projectivization.mk_rep x).symm)
    have hueq : E (Fin.tail u) = u 0 • y := by
      apply LinearMap.ext
      intro w
      have hcoord : u 0 = c * x.rep 0 := by
        calc
          u 0 = (c • x.rep) 0 := by rw [← hc]
          _ = c * x.rep 0 := by simp [Pi.smul_apply, smul_eq_mul]
      have htail : Fin.tail u = c • Fin.tail x.rep := by
        change tailMap u = c • tailMap x.rep
        rw [← hc, map_smul]
      rw [htail, map_smul, heq, hcoord]
      simp [smul_smul]
    change ∀ f, f ∈ MvPolynomial.vanishingIdeal ℂ
        (ProjectiveVariety.nonzeroRepresentatives
          (affineEmbedding '' evaluationFlat C p)) → MvPolynomial.aeval u f = 0
    intro f hf
    have hf' : f ∈ MvPolynomial.vanishingIdeal ℂ
        (ProjectiveVariety.nonzeroRepresentatives
          (affineEmbedding '' evaluationFlat C p)) := hf
    let P : Polynomial ℂ :=
      MvPolynomial.aeval
        (fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (a i)) f
    have hpoint (t : ℂ) :
        (fun i : Fin (skewDim e + 1) => u i + t * a i) = u + t • a := by
      funext i
      simp [Pi.smul_apply, smul_eq_mul]
    have hP_eval (t : ℂ) :
        P.eval t = MvPolynomial.aeval (u + t • a) f := by
      calc
        P.eval t = MvPolynomial.aeval (fun i => u i + t * a i) f := by
          simpa [P] using (aeval_affineCurve f u a t)
        _ = MvPolynomial.aeval (u + t • a) f := by rw [hpoint]
    have hroots : Set.Infinite {t : ℂ | P.IsRoot t} := by
      have hgood : {t : ℂ | u 0 + t ≠ 0}.Infinite := by
        apply Set.infinite_of_finite_compl
        have hcompl : {t : ℂ | u 0 + t = 0} = {-(u 0)} := by
          ext t
          simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor
          · intro ht
            linear_combination ht
          · intro ht
            subst t
            simp
        simpa [Set.compl_def, hcompl] using
          (Set.finite_singleton (-(u 0)))
      refine hgood.mono ?_
      intro t ht
      change P.eval t = 0
      let d : ℂ := u 0 + t
      let zt : Point (skewDim e) := d⁻¹ • (Fin.tail u + t • z₀)
      have hd : d ≠ 0 := by simpa [d] using ht
      have hzt : zt ∈ evaluationFlat C p := by
        change E zt = y
        dsimp [zt]
        rw [map_smul, map_add, map_smul, hueq, hz₀, ← add_smul, ← mul_smul]
        simp [d, inv_mul_cancel₀ hd]
      let q : Point (skewDim e + 1) := u + t • a
      let azt : Point (skewDim e + 1) := Fin.cons (1 : ℂ) zt
      have hq : q = d • azt := by
        ext i
        cases i using Fin.cases with
        | zero => simp [q, d, a, azt, Fin.cons_zero]
        | succ i =>
            simp only [q, Pi.add_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul,
              azt, a, zt, Fin.tail]
            field_simp [hd] <;> ring
      have hqne : q ≠ 0 := by
        intro hq0
        have h0 := congrFun hq0 0
        apply hd
        simpa [q, d, a, Fin.cons_zero] using h0
      have hqproj : Projectivization.mk ℂ q hqne = affineEmbedding zt := by
        apply (Projectivization.mk_eq_mk_iff' ℂ q azt hqne (by
          intro hz
          have h0 := congrFun hz 0
          simpa [azt] using h0)).2
        exact ⟨d, hq.symm⟩
      have hqmem : q ∈ ProjectiveVariety.nonzeroRepresentatives
          (affineEmbedding '' evaluationFlat C p) := by
        refine ⟨hqne, ?_⟩
        change Projectivization.mk ℂ q hqne ∈ affineEmbedding '' evaluationFlat C p
        exact ⟨zt, hzt, hqproj.symm⟩
      have hvanish := (MvPolynomial.mem_vanishingIdeal_iff.mp hf') q hqmem
      rw [hP_eval]
      simpa [q] using hvanish
    have hPzero := Polynomial.eq_zero_of_infinite_isRoot P hroots
    have hEval0 : MvPolynomial.aeval u f = P.eval 0 := by
      rw [hP_eval]
      simp
    rw [hEval0, hPzero]
    simp
private theorem pointOfCovector_covectorOfPoint {e : ℕ} (v : Point e) :
    pointOfCovector (covectorOfPoint v) = v := by
  ext i
  simp [pointOfCovector, covectorOfPoint, Pi.single_apply]
private theorem covectorOfPoint_pointOfCovector {e : ℕ}
    (f : Module.Dual ℂ (Point e)) :
    covectorOfPoint (pointOfCovector f) = f := by
  apply LinearMap.ext
  intro v
  have hv : v = ∑ i : Fin e, v i • Pi.single i 1 := by
    ext i
    simp [Pi.single_apply]
  rw [hv]
  simp [covectorOfPoint, pointOfCovector, Pi.single_apply]
theorem full_point_fiber {e : ℕ} (C : SkewCoordinates e) (z : Point (skewDim e)) :
    {p | ∃ d : ProjectivePoint e, incidenceCondition C d p (affineEmbedding z)} =
      {p | ∃ v : Point e, ∃ hv : v ≠ 0, p = graphParameter C z v hv} := by
  let x := affineEmbedding z
  let Z := (C.decode z).val
  have hcons : (Fin.cons 1 z : Point (skewDim e + 1)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simpa using h0
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
    (Fin.cons 1 z : Point (skewDim e + 1)) hcons
  have hxrep : (u : ℂ) • Fin.cons 1 z = x.rep := by
    rw [← Units.smul_def]
    simpa [x, affineEmbedding] using hu
  let q : ℂ := u
  have hq : q ≠ 0 := u.ne_zero
  have hx0 : x.rep 0 = q := by
    rw [← hxrep]
    simp [q]
  have hxtail : Fin.tail x.rep = q • z := by
    rw [← hxrep]
    ext i
    change (q • Fin.cons 1 z) (Fin.succ i) = q * z i
    simp [Pi.smul_apply, smul_eq_mul]
  have hdecode : (C.decode (Fin.tail x.rep)).val = q • Z := by
    rw [hxtail]
    simp [Z]
  ext p
  constructor
  · rintro ⟨d, hinc⟩
    rcases hinc with ⟨t, hfirst, hy0, hfiber⟩
    let y := covectorOfPoint (secondPoint p.rep)
    change homogeneousEvaluation d.rep (x.rep 0, C.decode (Fin.tail x.rep)) ∈
      Submodule.span ℂ {(t, y)} at hfiber
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hfiber
    have hc1 : c * t = q := by
      have h := congrArg Prod.fst hc
      change c * t = x.rep 0 at h
      exact h.trans hx0
    have hc2 : c • y = (C.decode (Fin.tail x.rep)).val d.rep := by
      have h := congrArg Prod.snd hc
      simpa [homogeneousEvaluation, alternatingEvaluation, y] using h
    have hcne : c ≠ 0 := by
      intro hczero
      apply hq
      calc
        q = c * t := hc1.symm
        _ = 0 := by simp [hczero]
    have htne : t ≠ 0 := by
      intro htzero
      apply hq
      calc
        q = c * t := hc1.symm
        _ = 0 := by simp [htzero]
    have hD : (C.decode (Fin.tail x.rep)).val d.rep = q • Z d.rep := by
      rw [hdecode]
      simp [LinearMap.smul_apply]
    have hcancel : c • y = c • (t • Z d.rep) := by
      calc
        c • y = q • Z d.rep := hc2.trans hD
        _ = (c * t) • Z d.rep := by rw [hc1]
        _ = c • (t • Z d.rep) := by rw [mul_smul]
    have hy : y = t • Z d.rep := by
      have h := congrArg (fun f : Module.Dual ℂ (Point e) => c⁻¹ • f) hcancel
      simpa [smul_smul, hcne] using h
    have hsecond : secondPoint p.rep = t • pointOfCovector (Z d.rep) := by
      calc
        secondPoint p.rep = pointOfCovector y :=
          (pointOfCovector_covectorOfPoint (secondPoint p.rep)).symm
        _ = pointOfCovector (t • Z d.rep) := congrArg pointOfCovector hy
        _ = t • pointOfCovector (Z d.rep) := by
          ext i
          simp [pointOfCovector]
    have hrep : p.rep = t • graphVector C z d.rep := by
      ext i
      cases i using Fin.addCases with
      | left i =>
          simp only [graphVector, joinPoints, Fin.addCases_left, Pi.smul_apply]
          simpa [firstPoint] using congrFun hfirst i
      | right i =>
          simp only [graphVector, joinPoints, Fin.addCases_right, Pi.smul_apply]
          simpa [secondPoint] using congrFun hsecond i
    have hprojective : Projectivization.mk ℂ p.rep p.rep_nonzero =
        Projectivization.mk ℂ (graphVector C z d.rep)
          (graphVector_ne_zero C z d.rep d.rep_nonzero) := by
      apply (Projectivization.mk_eq_mk_iff' ℂ p.rep (graphVector C z d.rep)
        p.rep_nonzero (graphVector_ne_zero C z d.rep d.rep_nonzero)).2
      exact ⟨t, hrep.symm⟩
    refine ⟨d.rep, d.rep_nonzero, ?_⟩
    calc
      p = Projectivization.mk ℂ p.rep p.rep_nonzero :=
        (Projectivization.mk_rep p).symm
      _ = graphParameter C z d.rep d.rep_nonzero := by
        simpa [graphParameter] using hprojective
  · rintro ⟨v, hv, rfl⟩
    let d : ProjectivePoint e := Projectivization.mk ℂ v hv
    let W := graphVector C z v
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
    obtain ⟨b, hb₀⟩ :=
      Projectivization.exists_smul_eq_mk_rep ℂ W (graphVector_ne_zero C z v hv)
    have hb : (b : ℂ) • W = (graphParameter C z v hv).rep := by
      rw [← Units.smul_def]
      simpa [graphParameter, W] using hb₀
    let aC : ℂ := a
    let bC : ℂ := b
    let t : ℂ := bC * aC⁻¹
    let c : ℂ := q * aC * bC⁻¹
    have hfirstV : firstPoint (graphParameter C z v hv).rep = bC • v := by
      rw [← hb]
      ext i
      simp [W, graphVector, firstPoint, joinPoints, Fin.addCases_left, bC]
    have hfirst : firstPoint (graphParameter C z v hv).rep = t • d.rep := by
      have had : d.rep = aC • v := by
        simpa [d, aC, Units.smul_def] using ha.symm
      calc
        firstPoint (graphParameter C z v hv).rep = bC • v := hfirstV
        _ = t • (aC • v) := by
          dsimp [t, aC, bC]
          simp [smul_smul, mul_assoc, a.ne_zero]
        _ = t • d.rep := by rw [← had]
    have hsecondV : secondPoint (graphParameter C z v hv).rep =
        bC • pointOfCovector (Z v) := by
      rw [← hb]
      ext i
      simp only [secondPoint, Pi.smul_apply, W, graphVector, joinPoints,
        Fin.addCases_right, bC, Z]
    have hyfun : covectorOfPoint
        (secondPoint (graphParameter C z v hv).rep) = bC • Z v := by
      rw [hsecondV]
      calc
        covectorOfPoint (bC • pointOfCovector (Z v)) =
            bC • covectorOfPoint (pointOfCovector (Z v)) := by
          apply LinearMap.ext
          intro w
          simp [covectorOfPoint, pointOfCovector, LinearMap.smul_apply,
            smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
        _ = bC • Z v := by rw [covectorOfPoint_pointOfCovector]
    have halt : Z v v = 0 := (C.decode z).property v
    have hy0 : covectorOfPoint
        (secondPoint (graphParameter C z v hv).rep) d.rep = 0 := by
      have had : d.rep = aC • v := by
        simpa [d, aC, Units.smul_def] using ha.symm
      rw [hyfun, had]
      simp [LinearMap.smul_apply, LinearMap.map_smul, halt, mul_assoc]
    have hct : c * t = q := by
      dsimp [c, t, aC, bC]
      field_simp [a.ne_zero, b.ne_zero]
    have hD : (C.decode (Fin.tail x.rep)).val d.rep = c •
        covectorOfPoint (secondPoint (graphParameter C z v hv).rep) := by
      have had : d.rep = aC • v := by
        simpa [d, aC, Units.smul_def] using ha.symm
      rw [hdecode, had, hyfun]
      simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_smul]
      congr 1
      dsimp [c, aC, bC]
      field_simp [b.ne_zero]
    have hpair : homogeneousEvaluation d.rep (x.rep 0, C.decode (Fin.tail x.rep)) =
        c • (t, covectorOfPoint (secondPoint (graphParameter C z v hv).rep)) := by
      apply Prod.ext
      · change x.rep 0 = c • t
        rw [hx0]
        exact hct.symm
      · change alternatingEvaluation d.rep (C.decode (Fin.tail x.rep)) = _
        simpa [alternatingEvaluation] using hD
    refine ⟨d, ?_⟩
    change ∃ s, firstPoint (graphParameter C z v hv).rep = s • d.rep ∧
      covectorOfPoint (secondPoint (graphParameter C z v hv).rep) d.rep = 0 ∧
      (x.rep 0, C.decode (Fin.tail x.rep)) ∈
        incidenceFiber d.rep s (covectorOfPoint (secondPoint (graphParameter C z v hv).rep))
    refine ⟨t, hfirst, hy0, ?_⟩
    change homogeneousEvaluation d.rep (x.rep 0, C.decode (Fin.tail x.rep)) ∈
      Submodule.span ℂ {(t, covectorOfPoint (secondPoint (graphParameter C z v hv).rep))}
    rw [hpair]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.MBHilbAux
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
section RankIdentity
def sectionKernel {σ : Type*} [Fintype σ] (I : Ideal (MvPolynomial σ ℂ))
    (S : Set (σ →₀ ℕ)) : Submodule ℂ ↥(MvPolynomial.restrictSupport ℂ S) :=
  LinearMap.ker ((Ideal.Quotient.mkₐ ℂ I).toLinearMap.domRestrict
    (MvPolynomial.restrictSupport ℂ S))
theorem moduleFinite_restrictSupport {σ : Type*} [Fintype σ]
    (S : Set (σ →₀ ℕ)) [Finite ↥S] :
    Module.Finite ℂ (MvPolynomial.restrictSupport ℂ S) :=
  Module.Finite.of_basis (MvPolynomial.basisRestrictSupport ℂ S)
theorem section_finrank_eq {σ : Type*} [Fintype σ] (I : Ideal (MvPolynomial σ ℂ))
    (S : Set (σ →₀ ℕ)) [Finite ↥S] :
    Module.finrank ℂ ((MvPolynomial.restrictSupport ℂ S).map
        (Ideal.Quotient.mkₐ ℂ I).toLinearMap) +
      Module.finrank ℂ (sectionKernel I S) =
      Module.finrank ℂ (MvPolynomial.restrictSupport ℂ S) := by
  haveI := moduleFinite_restrictSupport S
  have h := LinearMap.finrank_range_add_finrank_ker
    ((Ideal.Quotient.mkₐ ℂ I).toLinearMap.domRestrict
      (MvPolynomial.restrictSupport ℂ S))
  rw [LinearMap.range_domRestrict] at h
  exact h
end RankIdentity
section ExponentsFinite
theorem finite_pairExponents {n m s t : ℕ} :
    Finite ↥{d : Fin (n + m) →₀ ℕ |
      (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
      (∑ i : Fin m, d (Fin.natAdd n i)) = t} := by
  classical
  let S : Set (Fin (n + m) →₀ ℕ) :=
    {d | (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
      (∑ i : Fin m, d (Fin.natAdd n i)) = t}
  let F : Finset (Fin (n + m) → ℕ) :=
    Fintype.piFinset fun _ => Finset.range (s + t + 1)
  show Finite ↥S
  have hmem : ∀ d : ↥S, Finsupp.equivFunOnFinite (d : Fin (n + m) →₀ ℕ) ∈ ↑F := by
    intro d
    simp only [F, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have hle : (d : Fin (n + m) →₀ ℕ) i ≤ s + t := by
      calc (d : Fin (n + m) →₀ ℕ) i
          ≤ ∑ j : Fin (n + m), (d : Fin (n + m) →₀ ℕ) j :=
            Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = s + t := by rw [Fin.sum_univ_add, d.2.1, d.2.2]
    have heq : Finsupp.equivFunOnFinite (d : Fin (n + m) →₀ ℕ) i =
        (d : Fin (n + m) →₀ ℕ) i := rfl
    omega
  apply Finite.of_injective (f := fun d : ↥S => (⟨Finsupp.equivFunOnFinite
    (d : Fin (n + m) →₀ ℕ), hmem d⟩ : ↥(↑F : Set _)))
  intro a b hab
  apply Subtype.ext
  exact Finsupp.equivFunOnFinite.injective (Subtype.mk.inj hab)
theorem finite_tripleExponents {n m o s t u : ℕ} :
    Finite ↥{d : Fin (n + m + o) →₀ ℕ |
      (∑ i : Fin n, d (Fin.castAdd o (Fin.castAdd m i))) = s ∧
      (∑ i : Fin m, d (Fin.castAdd o (Fin.natAdd n i))) = t ∧
      (∑ i : Fin o, d (Fin.natAdd (n + m) i)) = u} := by
  classical
  let S : Set (Fin (n + m + o) →₀ ℕ) :=
    {d | (∑ i : Fin n, d (Fin.castAdd o (Fin.castAdd m i))) = s ∧
      (∑ i : Fin m, d (Fin.castAdd o (Fin.natAdd n i))) = t ∧
      (∑ i : Fin o, d (Fin.natAdd (n + m) i)) = u}
  let F : Finset (Fin (n + m + o) → ℕ) :=
    Fintype.piFinset fun _ => Finset.range (s + t + u + 1)
  show Finite ↥S
  have hmem : ∀ d : ↥S, Finsupp.equivFunOnFinite (d : Fin (n + m + o) →₀ ℕ) ∈ ↑F := by
    intro d
    simp only [F, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have hle : (d : Fin (n + m + o) →₀ ℕ) i ≤ s + t + u := by
      calc (d : Fin (n + m + o) →₀ ℕ) i
          ≤ ∑ j : Fin (n + m + o), (d : Fin (n + m + o) →₀ ℕ) j :=
            Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = s + t + u := by
            rw [Fin.sum_univ_add, Fin.sum_univ_add, d.2.1, d.2.2.1, d.2.2.2]
    have heq : Finsupp.equivFunOnFinite (d : Fin (n + m + o) →₀ ℕ) i =
        (d : Fin (n + m + o) →₀ ℕ) i := rfl
    omega
  apply Finite.of_injective (f := fun d : ↥S => (⟨Finsupp.equivFunOnFinite
    (d : Fin (n + m + o) →₀ ℕ), hmem d⟩ : ↥(↑F : Set _)))
  intro a b hab
  apply Subtype.ext
  exact Finsupp.equivFunOnFinite.injective (Subtype.mk.inj hab)
end ExponentsFinite
section AmbientCounts
local instance ddLocal841x92z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
def pairExponentEquiv (n m s t : ℕ) :
    {d : Fin (n + m) →₀ ℕ |
      (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
      (∑ i : Fin m, d (Fin.natAdd n i)) = t} ≃
    {d : Fin n →₀ ℕ | d.degree = s} × {d : Fin m →₀ ℕ | d.degree = t} where
  toFun d :=
    (⟨Finsupp.equivFunOnFinite.symm (fun i => d.1 (Fin.castAdd m i)), by
        simpa [Finsupp.degree_eq_sum] using d.2.1⟩,
     ⟨Finsupp.equivFunOnFinite.symm (fun i => d.1 (Fin.natAdd n i)), by
        simpa [Finsupp.degree_eq_sum] using d.2.2⟩)
  invFun d := ⟨Finsupp.equivFunOnFinite.symm (Fin.addCases d.1.1 d.2.1), by
    constructor
    · simpa [Finsupp.degree_eq_sum] using d.1.2
    · simpa [Finsupp.degree_eq_sum] using d.2.2⟩
  left_inv d := by
    apply Subtype.ext
    ext i
    cases i using Fin.addCases <;> simp
  right_inv d := by
    apply Prod.ext <;> apply Subtype.ext <;> ext i <;> simp
theorem ambientPairCount (n m s t : ℕ) :
    Module.finrank ℂ (MvPolynomial.restrictSupport ℂ
      {d : Fin (n + m) →₀ ℕ |
        (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
        (∑ i : Fin m, d (Fin.natAdd n i)) = t}) =
      n.multichoose s * m.multichoose t := by
  rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℂ _),
    Nat.card_congr (pairExponentEquiv n m s t), Nat.card_prod,
    OAI.PiExponentJets.W64.card_exponents_degree,
    OAI.PiExponentJets.W64.card_exponents_degree]
  simp
theorem ambientBlockPolynomial (n : ℕ) :
    ∃ P : Polynomial ℚ, ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
      P.eval (s : ℚ) = (n.multichoose s : ℚ) := by
  obtain ⟨P, N, hP⟩ := OAI.PiExponentJets.W64.exists_homogeneous_hilbert_polynomial
    (Fin n) (⊥ : Ideal (Poly n))
    (Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule (Fin n) ℂ))
  refine ⟨P, N + 1, ?_⟩
  intro s hs
  simpa only [OAI.PiExponentJets.W64.quotientSection_bot_finrank_multichoose,
    Fintype.card_fin] using (hP s (by omega)).symm
def tripleExponentEquiv (n m o s t u : ℕ) :
    {d : Fin (n + m + o) →₀ ℕ |
      (∑ i : Fin n, d (Fin.castAdd o (Fin.castAdd m i))) = s ∧
      (∑ i : Fin m, d (Fin.castAdd o (Fin.natAdd n i))) = t ∧
      (∑ i : Fin o, d (Fin.natAdd (n + m) i)) = u} ≃
    ({d : Fin n →₀ ℕ | d.degree = s} × {d : Fin m →₀ ℕ | d.degree = t}) ×
      {d : Fin o →₀ ℕ | d.degree = u} where
  toFun d :=
    ((⟨Finsupp.equivFunOnFinite.symm
         (fun i => d.1 (Fin.castAdd o (Fin.castAdd m i))), by
          simpa [Finsupp.degree_eq_sum] using d.2.1⟩,
      ⟨Finsupp.equivFunOnFinite.symm
         (fun i => d.1 (Fin.castAdd o (Fin.natAdd n i))), by
          simpa [Finsupp.degree_eq_sum] using d.2.2.1⟩),
     ⟨Finsupp.equivFunOnFinite.symm (fun i => d.1 (Fin.natAdd (n + m) i)), by
        simpa [Finsupp.degree_eq_sum] using d.2.2.2⟩)
  invFun d := ⟨Finsupp.equivFunOnFinite.symm
    (Fin.addCases (Fin.addCases d.1.1.1 d.1.2.1) d.2.1), by
      refine ⟨?_, ?_, ?_⟩
      · simpa [Finsupp.degree_eq_sum] using d.1.1.2
      · simpa [Finsupp.degree_eq_sum] using d.1.2.2
      · simpa [Finsupp.degree_eq_sum] using d.2.2⟩
  left_inv d := by
    apply Subtype.ext
    ext i
    cases i using Fin.addCases with
    | left i => cases i using Fin.addCases <;> simp
    | right i => simp
  right_inv d := by
    apply Prod.ext
    · apply Prod.ext <;> apply Subtype.ext <;> ext i <;> simp
    · apply Subtype.ext
      ext i
      simp
theorem ambientTripleCount (n m o s t u : ℕ) :
    Module.finrank ℂ (MvPolynomial.restrictSupport ℂ
      {d : Fin (n + m + o) →₀ ℕ |
        (∑ i : Fin n, d (Fin.castAdd o (Fin.castAdd m i))) = s ∧
        (∑ i : Fin m, d (Fin.castAdd o (Fin.natAdd n i))) = t ∧
        (∑ i : Fin o, d (Fin.natAdd (n + m) i)) = u}) =
      n.multichoose s * m.multichoose t * o.multichoose u := by
  rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℂ _),
    Nat.card_congr (tripleExponentEquiv n m o s t u), Nat.card_prod, Nat.card_prod,
    OAI.PiExponentJets.W64.card_exponents_degree,
    OAI.PiExponentJets.W64.card_exponents_degree,
    OAI.PiExponentJets.W64.card_exponents_degree]
  simp
end AmbientCounts
namespace HilbertMulti
local instance ddLocal841x219z0 (R : Type*) {M : Type*} [CommSemiring R] {σ : Type*} (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {K σ M : Type*} [Field K] [AddCommMonoid M] [IsCancelAdd M]
  [DecidableEq M] (w : σ → M)
local instance gradeRightCancel : AddRightCancelMonoid M :=
  { (inferInstance : AddMonoid M) with add_right_cancel := fun _ _ _ h => add_right_cancel h }
def sectionSpace (I : Ideal (MvPolynomial σ K)) (d : M) :
    Submodule K (MvPolynomial σ K ⧸ I) :=
  (MvPolynomial.weightedHomogeneousSubmodule K w d).map
    (Ideal.Quotient.mkₐ K I).toLinearMap
instance sectionFinite (I : Ideal (MvPolynomial σ K)) (d : M)
    [Module.Finite K (MvPolynomial.weightedHomogeneousSubmodule K w d)] :
    Module.Finite K (sectionSpace w I d) := by
  unfold sectionSpace
  infer_instance
theorem homogeneous_mem_decomposition (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K w))
    {d n : M} (f p : MvPolynomial σ K)
    (hf : f.IsWeightedHomogeneous w d) (hp : p.IsWeightedHomogeneous w (n + d))
    (hmem : p ∈ Ideal.span {f} ⊔ I) :
    ∃ a : MvPolynomial σ K, a.IsWeightedHomogeneous w n ∧ p - a * f ∈ I := by
  obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hmem
  let an := DirectSum.decompose (MvPolynomial.weightedHomogeneousSubmodule K w) a n
  refine ⟨an.1, an.2, ?_⟩
  have hproj := congrArg
    (GradedRing.proj (MvPolynomial.weightedHomogeneousSubmodule K w) (n + d)) hab
  rw [map_add, GradedRing.proj_apply, GradedRing.proj_apply,
    GradedRing.proj_apply,
    DirectSum.coe_decompose_mul_add_of_right_mem
      (MvPolynomial.weightedHomogeneousSubmodule K w) hf,
    DirectSum.decompose_of_mem_same (MvPolynomial.weightedHomogeneousSubmodule K w) hp]
      at hproj
  have hb' := (Ideal.IsHomogeneous.mem_iff
    (MvPolynomial.weightedHomogeneousSubmodule K w) hI).mp hb (n + d)
  have heq : p - an.1 * f =
      (DirectSum.decompose (MvPolynomial.weightedHomogeneousSubmodule K w) b (n + d) :
        MvPolynomial σ K) := by
    apply sub_eq_iff_eq_add.mpr
    simpa only [an, add_comm] using hproj.symm
  rw [heq]
  exact hb'
theorem homogeneous_colon (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K w))
    {d : M} {f : MvPolynomial σ K} (hf : f.IsWeightedHomogeneous w d) :
    (I.colon {f}).IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K w) := by
  intro n a ha
  apply Submodule.mem_colon_singleton.mpr
  have haf : a * f ∈ I := by
    simpa only [smul_eq_mul] using Submodule.mem_colon_singleton.mp ha
  have h := hI (n + d) haf
  rw [DirectSum.coe_decompose_mul_add_of_right_mem
    (MvPolynomial.weightedHomogeneousSubmodule K w) hf] at h
  exact h
def sectionFactor (I J : Ideal (MvPolynomial σ K)) (hIJ : I ≤ J) (d : M) :
    sectionSpace w I d →ₗ[K] sectionSpace w J d where
  toFun x := ⟨Ideal.Quotient.factorₐ K hIJ x.1, by
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.2
    change Ideal.Quotient.mk I p = x.1 at hpx
    apply Submodule.mem_map.mpr
    refine ⟨p, hp, ?_⟩
    exact congrArg (Ideal.Quotient.factorₐ K hIJ) hpx⟩
  map_add' x y := by apply Subtype.ext; exact map_add _ _ _
  map_smul' c x := by apply Subtype.ext; exact map_smul _ _ _
theorem sectionFactor_surjective (I J : Ideal (MvPolynomial σ K))
    (hIJ : I ≤ J) (d : M) : Function.Surjective (sectionFactor w I J hIJ d) := by
  intro y
  obtain ⟨p, hp, hpy⟩ := Submodule.mem_map.mp y.2
  refine ⟨⟨Ideal.Quotient.mk I p, Submodule.mem_map.mpr ⟨p, hp, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  exact hpy
def sectionMultiply (I : Ideal (MvPolynomial σ K)) {d : M}
    (f : MvPolynomial σ K) (hf : f.IsWeightedHomogeneous w d) (n : M) :
    sectionSpace w I n →ₗ[K] sectionSpace w I (n + d) where
  toFun x := ⟨x.1 * Ideal.Quotient.mk I f, by
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.2
    change Ideal.Quotient.mk I p = x.1 at hpx
    apply Submodule.mem_map.mpr
    refine ⟨p * f, hp.mul hf, ?_⟩
    change Ideal.Quotient.mk I (p * f) = _
    rw [map_mul, hpx]⟩
  map_add' x y := by apply Subtype.ext; exact add_mul _ _ _
  map_smul' c x := by apply Subtype.ext; exact smul_mul_assoc _ _ _
theorem sectionFactor_ker_eq (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K w))
    {d : M} (f : MvPolynomial σ K) (hf : f.IsWeightedHomogeneous w d) (n : M) :
    LinearMap.ker (sectionFactor w I (Ideal.span {f} ⊔ I) le_sup_right (n + d)) =
      LinearMap.range (sectionMultiply w I f hf n) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.2
    change Ideal.Quotient.mk I p = x.1 at hpx
    have hz : Ideal.Quotient.mk (Ideal.span {f} ⊔ I) p = 0 := by
      have hxv := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      change (Ideal.Quotient.factorₐ K le_sup_right) x.1 = 0 at hxv
      change (Ideal.Quotient.factorₐ K le_sup_right) (Ideal.Quotient.mk I p) = 0
      rw [hpx]
      exact hxv
    obtain ⟨a, ha, hpa⟩ := homogeneous_mem_decomposition w I hI f p hf hp
      (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    apply LinearMap.mem_range.mpr
    refine ⟨⟨Ideal.Quotient.mk I a, Submodule.mem_map.mpr ⟨a, ha, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change Ideal.Quotient.mk I a * Ideal.Quotient.mk I f = x.1
    rw [← map_mul]
    have he : Ideal.Quotient.mk I (p - a * f) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hpa
    rw [map_sub, sub_eq_zero] at he
    exact he.symm.trans hpx
  · intro hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change (Ideal.Quotient.factorₐ K le_sup_right)
      (y.1 * Ideal.Quotient.mk I f) = 0
    rw [map_mul]
    change (Ideal.Quotient.factorₐ K le_sup_right) y.1 *
      Ideal.Quotient.mk (Ideal.span {f} ⊔ I) f = 0
    have hf0 : Ideal.Quotient.mk (Ideal.span {f} ⊔ I) f = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hinc : Ideal.span {f} ≤ Ideal.span {f} ⊔ I := le_sup_left
      exact hinc (Ideal.subset_span (Set.mem_singleton f))
    rw [hf0, mul_zero]
theorem sectionFactor_colon_ker (I : Ideal (MvPolynomial σ K))
    {d : M} (f : MvPolynomial σ K) (hf : f.IsWeightedHomogeneous w d) (n : M) :
    LinearMap.ker (sectionFactor w I (I.colon {f})
      (OAI.PiExponentJets.W64.ideal_le_colon_singleton I f) n) =
      LinearMap.ker (sectionMultiply w I f hf n) := by
  ext x
  obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.2
  change Ideal.Quotient.mk I p = x.1 at hpx
  simp only [LinearMap.mem_ker, Subtype.ext_iff]
  change (Ideal.Quotient.factorₐ K
    (OAI.PiExponentJets.W64.ideal_le_colon_singleton I f)) x.1 = 0 ↔
      x.1 * Ideal.Quotient.mk I f = 0
  rw [← hpx]
  change Ideal.Quotient.mk (I.colon {f}) p = 0 ↔
    Ideal.Quotient.mk I (p * f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
    Submodule.mem_colon_singleton, smul_eq_mul]
theorem colon_rank_step (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K w))
    {d : M} (f : MvPolynomial σ K) (hf : f.IsWeightedHomogeneous w d) (n : M)
    [Module.Finite K (MvPolynomial.weightedHomogeneousSubmodule K w n)]
    [Module.Finite K (MvPolynomial.weightedHomogeneousSubmodule K w (n + d))] :
    Module.finrank K (sectionSpace w (Ideal.span {f} ⊔ I) (n + d)) +
      Module.finrank K (sectionSpace w (I.colon {f}) n) =
      Module.finrank K (sectionSpace w I (n + d)) := by
  let φ := sectionFactor w I (I.colon {f})
    (OAI.PiExponentJets.W64.ideal_le_colon_singleton I f) n
  have hc := (LinearMap.ker φ).finrank_quotient_add_finrank
  let ec := φ.quotKerEquivOfSurjective (sectionFactor_surjective w I (I.colon {f}) _ n)
  rw [ec.finrank_eq, sectionFactor_colon_ker w I f hf n] at hc
  have hm := (sectionMultiply w I f hf n).finrank_range_add_finrank_ker
  have he := (LinearMap.range (sectionMultiply w I f hf n)).finrank_quotient_add_finrank
  rw [← sectionFactor_ker_eq w I hI f hf n] at he
  let e := (sectionFactor w I (Ideal.span {f} ⊔ I) le_sup_right (n + d)).quotKerEquivOfSurjective
    (sectionFactor_surjective w I (Ideal.span {f} ⊔ I) le_sup_right (n + d))
  rw [e.finrank_eq, sectionFactor_ker_eq w I hI f hf n] at he
  omega
theorem aeval_weighted {τ : Type*} (wt : τ → M) (g : σ → MvPolynomial τ K)
    (hg : ∀ i, (g i).IsWeightedHomogeneous wt (w i))
    {d : M} {p : MvPolynomial σ K} (hp : p.IsWeightedHomogeneous w d) :
    (MvPolynomial.aeval g p).IsWeightedHomogeneous wt d := by
  classical
  refine MvPolynomial.IsWeightedHomogeneous.induction_on
    (motive := fun p _ => (MvPolynomial.aeval g p).IsWeightedHomogeneous wt d)
    ?_ ?_ ?_ hp
  · simpa only [map_zero] using MvPolynomial.isWeightedHomogeneous_zero K wt d
  · intro p q hp hq ihp ihq
    simpa only [map_add] using ihp.add ihq
  · intro a r ha
    rw [MvPolynomial.aeval_monomial]
    have hs : (∑ i ∈ a.support, a i • w i) = d := by
      simpa only [Finsupp.weight_apply, Finsupp.sum] using ha
    have hprod := MvPolynomial.IsWeightedHomogeneous.prod a.support
      (fun i => (g i) ^ a i) (fun i => a i • w i) (fun i _ => (hg i).pow (a i))
    have h := (MvPolynomial.isWeightedHomogeneous_C wt r).mul hprod
    simpa only [Finsupp.prod, MvPolynomial.algebraMap_eq, zero_add, hs] using h
section Coordinates
variable {τ : Type*} (wo : Option τ → M)
theorem coordinateEval_weighted {p : MvPolynomial (Option τ) K} {d : M}
    (hp : p.IsWeightedHomogeneous wo d) :
    (OAI.PiExponentSiegel.W08.coordinateEval p).IsWeightedHomogeneous
      (fun i => wo (some i)) d := by
  apply aeval_weighted wo (fun i => wo (some i))
    (fun o => Option.elim o 0 MvPolynomial.X) ?_ hp
  intro o
  cases o with
  | none => exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  | some i => exact MvPolynomial.isWeightedHomogeneous_X _ _ _
theorem coordinateInclude_weighted {p : MvPolynomial τ K} {d : M}
    (hp : p.IsWeightedHomogeneous (fun i => wo (some i)) d) :
    (OAI.PiExponentSiegel.W08.coordinateInclude p).IsWeightedHomogeneous wo d := by
  change (MvPolynomial.rename Option.some p).IsWeightedHomogeneous wo d
  rw [MvPolynomial.rename_eq_aeval]
  exact aeval_weighted (fun i => wo (some i)) wo (MvPolynomial.X ∘ Option.some)
    (fun _ => MvPolynomial.isWeightedHomogeneous_X _ _ _) hp
theorem coordinateQuotient_section_map (J : Ideal (MvPolynomial (Option τ) K))
    (hX : MvPolynomial.X none ∈ J) (d : M) :
    (sectionSpace wo J d).map
      (OAI.PiExponentSiegel.W08.coordinateQuotientEquiv J hX).toLinearEquiv.toLinearMap =
      sectionSpace (fun i => wo (some i))
        (OAI.PiExponentSiegel.W08.coordinateImageIdeal J) d := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hy
    exact Submodule.mem_map.mpr
      ⟨OAI.PiExponentSiegel.W08.coordinateEval p, coordinateEval_weighted wo hp, rfl⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
    apply Submodule.mem_map.mpr
    refine ⟨Ideal.Quotient.mk J (OAI.PiExponentSiegel.W08.coordinateInclude p), ?_, ?_⟩
    · exact Submodule.mem_map.mpr
        ⟨_, coordinateInclude_weighted wo hp, rfl⟩
    · change Ideal.Quotient.mk _ (OAI.PiExponentSiegel.W08.coordinateEval
        (OAI.PiExponentSiegel.W08.coordinateInclude p)) = _
      rw [OAI.PiExponentSiegel.W08.coordinateEval_include]
      rfl
theorem coordinateQuotient_section_finrank (J : Ideal (MvPolynomial (Option τ) K))
    (hX : MvPolynomial.X none ∈ J) (d : M) :
    Module.finrank K (sectionSpace wo J d) =
      Module.finrank K (sectionSpace (fun i => wo (some i))
        (OAI.PiExponentSiegel.W08.coordinateImageIdeal J) d) := by
  exact ((OAI.PiExponentSiegel.W08.coordinateQuotientEquiv J hX).toLinearEquiv.ofSubmodules
    _ _ (coordinateQuotient_section_map wo J hX d)).finrank_eq
theorem coordinateImageIdeal_weighted (J : Ideal (MvPolynomial (Option τ) K))
    (hJ : J.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K wo)) :
    (OAI.PiExponentSiegel.W08.coordinateImageIdeal J).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule K (fun i => wo (some i))) := by
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists
    (MvPolynomial.weightedHomogeneousSubmodule K wo) J).mp hJ
  rw [OAI.PiExponentSiegel.W08.coordinateImageIdeal, hS, Ideal.map_span]
  apply Ideal.homogeneous_span
  rintro q ⟨p, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := z.property
  exact ⟨d, coordinateEval_weighted wo hd⟩
end Coordinates
section Renaming
variable {τ : Type*} (e : σ ≃ τ)
theorem rename_weighted {p : MvPolynomial σ K} {d : M}
    (hp : p.IsWeightedHomogeneous w d) :
    (MvPolynomial.rename e p).IsWeightedHomogeneous (fun i => w (e.symm i)) d := by
  rw [MvPolynomial.rename_eq_aeval]
  apply aeval_weighted w (fun i => w (e.symm i)) (MvPolynomial.X ∘ e) ?_ hp
  intro i
  simpa using MvPolynomial.isWeightedHomogeneous_X K (fun i => w (e.symm i)) (e i)
theorem renameQuotient_section_map (J : Ideal (MvPolynomial σ K)) (d : M) :
    (sectionSpace w J d).map
      (OAI.PiExponentSiegel.W08.renameQuotientEquiv e J).toLinearEquiv.toLinearMap =
      sectionSpace (fun i => w (e.symm i)) (J.map (MvPolynomial.rename e).toRingHom) d := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hy
    exact Submodule.mem_map.mpr ⟨MvPolynomial.rename e p, rename_weighted w e hp, rfl⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
    apply Submodule.mem_map.mpr
    refine ⟨Ideal.Quotient.mk J (MvPolynomial.rename e.symm p), ?_, ?_⟩
    · apply Submodule.mem_map.mpr
      refine ⟨_, ?_, rfl⟩
      simpa using rename_weighted (fun i => w (e.symm i)) e.symm hp
    · change Ideal.Quotient.mk _ (MvPolynomial.rename e (MvPolynomial.rename e.symm p)) = _
      exact congrArg (Ideal.Quotient.mk _)
        ((MvPolynomial.renameEquiv K e).apply_symm_apply p)
theorem renameQuotient_section_finrank (J : Ideal (MvPolynomial σ K)) (d : M) :
    Module.finrank K (sectionSpace w J d) =
      Module.finrank K (sectionSpace (fun i => w (e.symm i))
        (J.map (MvPolynomial.rename e).toRingHom) d) := by
  exact ((OAI.PiExponentSiegel.W08.renameQuotientEquiv e J).toLinearEquiv.ofSubmodules
    _ _ (renameQuotient_section_map w e J d)).finrank_eq
theorem renameImageIdeal_weighted (J : Ideal (MvPolynomial σ K))
    (hJ : J.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K w)) :
    (J.map (MvPolynomial.rename e).toRingHom).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule K (fun i => w (e.symm i))) := by
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists
    (MvPolynomial.weightedHomogeneousSubmodule K w) J).mp hJ
  rw [hS, Ideal.map_span]
  apply Ideal.homogeneous_span
  rintro q ⟨p, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := z.property
  exact ⟨d, rename_weighted w e hd⟩
end Renaming
section BlockWeights
variable {κ : Type*} [DecidableEq κ]
def blockWeight (b : σ → κ) (i : σ) : κ →₀ ℕ := Finsupp.single (b i) 1
theorem weight_blockWeight (b : σ → κ) (d : σ →₀ ℕ) :
    Finsupp.weight (blockWeight b) d = d.mapDomain b := by
  classical
  rw [Finsupp.weight_apply, Finsupp.mapDomain]
  apply Finsupp.sum_congr
  intro i hi
  simp [blockWeight, Finsupp.smul_single]
theorem blockPiece_eq (b : σ → κ) (d : κ →₀ ℕ) :
    MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b) d =
      MvPolynomial.restrictSupport K {a : σ →₀ ℕ | a.mapDomain b = d} := by
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  simp_rw [weight_blockWeight]
  rfl
instance blockPieceFinite [Finite σ] (b : σ → κ) (d : κ →₀ ℕ) :
    Module.Finite K (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b) d) := by
  classical
  rw [blockPiece_eq]
  have hs : {a : σ →₀ ℕ | a.mapDomain b = d}.Finite :=
    (Finsupp.finite_of_degree_eq d.degree).subset (by
      intro a ha
      change a.degree = d.degree
      rw [← Finsupp.degree_mapDomain b a, ha])
  letI := hs.fintype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport K _)
def torusPolynomial (b : σ → κ) (v : σ → K) (f : MvPolynomial σ K) :
    MvPolynomial κ K :=
  ∑ a ∈ f.support, MvPolynomial.monomial (a.mapDomain b)
    (MvPolynomial.aeval v (MvPolynomial.monomial a (f.coeff a)))
theorem torusPolynomial_coeff (b : σ → κ) (v : σ → K) (f : MvPolynomial σ K)
    (d : κ →₀ ℕ) :
    (torusPolynomial b v f).coeff d =
      MvPolynomial.aeval v (MvPolynomial.weightedHomogeneousComponent (blockWeight b) d f) := by
  classical
  simp only [torusPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    MvPolynomial.weightedHomogeneousComponent_apply, map_sum, weight_blockWeight,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  split_ifs <;> simp_all
theorem torusPolynomial_eval (b : σ → κ) (v : σ → K) (f : MvPolynomial σ K)
    (c : κ → K) :
    MvPolynomial.eval c (torusPolynomial b v f) =
      MvPolynomial.aeval (fun i => c (b i) * v i) f := by
  classical
  conv_rhs => rw [f.as_sum]
  simp only [torusPolynomial, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [MvPolynomial.eval_monomial, MvPolynomial.aeval_monomial,
    MvPolynomial.aeval_monomial,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_pow, Finsupp.prod_mul]
  ring
theorem vanishingIdeal_blockHomogeneous [Infinite K] (b : σ → κ) (T : Set (σ → K))
    (hT : ∀ v ∈ T, ∀ c : κ → K, (∀ j, c j ≠ 0) →
      (fun i => c (b i) * v i) ∈ T) :
    (MvPolynomial.vanishingIdeal K T).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b)) := by
  classical
  intro d f hf
  change (DirectSum.decompose
    (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b)) f d :
      MvPolynomial σ K) ∈ MvPolynomial.vanishingIdeal K T
  change ((MvPolynomial.weightedDecomposition K (blockWeight b)).decompose' f d :
    MvPolynomial σ K) ∈ MvPolynomial.vanishingIdeal K T
  rw [MvPolynomial.weightedDecomposition.decompose'_apply]
  apply MvPolynomial.mem_vanishingIdeal_iff.mpr
  intro v hv
  have hp : torusPolynomial b v f = 0 := by
    apply MvPolynomial.funext_set (fun _ : κ => ({0} : Set K)ᶜ)
      (fun _ => (Set.finite_singleton (0 : K)).infinite_compl)
    intro c hc
    rw [map_zero, torusPolynomial_eval]
    apply (MvPolynomial.mem_vanishingIdeal_iff.mp hf)
    exact hT v hv c (fun j => by simpa using hc j (Set.mem_univ j))
  rw [← torusPolynomial_coeff b v f d, hp]
  simp
theorem mem_step_of_not_le (b : σ → κ) (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b)))
    {d n : κ →₀ ℕ} (f p : MvPolynomial σ K)
    (hf : f.IsWeightedHomogeneous (blockWeight b) d)
    (hp : p.IsWeightedHomogeneous (blockWeight b) n) (hnd : ¬d ≤ n)
    (hmem : p ∈ Ideal.span {f} ⊔ I) : p ∈ I := by
  obtain ⟨a, z, hz, haz⟩ := Ideal.mem_span_singleton_sup.mp hmem
  have hproj := congrArg
    (GradedRing.proj (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b)) n) haz
  rw [map_add, GradedRing.proj_apply, GradedRing.proj_apply, GradedRing.proj_apply,
    DirectSum.coe_decompose_mul_of_right_mem_of_not_le
      (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b)) hf hnd,
    zero_add, DirectSum.decompose_of_mem_same
      (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b)) hp] at hproj
  rw [← hproj]
  exact hI n hz
theorem section_rank_step_of_not_le [Finite σ] (b : σ → κ)
    (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b)))
    {d n : κ →₀ ℕ} (f : MvPolynomial σ K)
    (hf : f.IsWeightedHomogeneous (blockWeight b) d) (hnd : ¬d ≤ n) :
    Module.finrank K (sectionSpace (blockWeight b) (Ideal.span {f} ⊔ I) n) =
      Module.finrank K (sectionSpace (blockWeight b) I n) := by
  let φ := sectionFactor (blockWeight b) I (Ideal.span {f} ⊔ I) le_sup_right n
  have hinj : Function.Injective φ := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.2
    change Ideal.Quotient.mk I p = x.1 at hpx
    have hz : Ideal.Quotient.mk (Ideal.span {f} ⊔ I) p = 0 := by
      have hxv := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      change (Ideal.Quotient.factorₐ K le_sup_right) x.1 = 0 at hxv
      change (Ideal.Quotient.factorₐ K le_sup_right) (Ideal.Quotient.mk I p) = 0
      rw [hpx]
      exact hxv
    have hpI := mem_step_of_not_le b I hI f p hf
      (show p.IsWeightedHomogeneous (blockWeight b) n from hp) hnd
      (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    apply Subtype.ext
    change x.1 = 0
    rw [← hpx]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpI
  exact (LinearEquiv.ofBijective φ
    ⟨hinj, sectionFactor_surjective (blockWeight b) I _ le_sup_right n⟩).finrank_eq.symm
def series (b : σ → κ) (I : Ideal (MvPolynomial σ K)) : MvPowerSeries κ ℤ :=
  fun d => (Module.finrank K (sectionSpace (blockWeight b) I d) : ℤ)
@[simp] theorem series_coeff (b : σ → κ) (I : Ideal (MvPolynomial σ K)) (d : κ →₀ ℕ) :
    MvPowerSeries.coeff d (series b I) =
      (Module.finrank K (sectionSpace (blockWeight b) I d) : ℤ) := rfl
theorem series_colon_step [Finite σ] (b : σ → κ) (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b)))
    (i : σ) :
    series b I = series b (Ideal.span {MvPolynomial.X i} ⊔ I) +
      MvPowerSeries.X (b i) * series b (I.colon {MvPolynomial.X i}) := by
  classical
  ext d
  rw [map_add, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  simp only [series_coeff, one_mul]
  by_cases hd : Finsupp.single (b i) 1 ≤ d
  · rw [ite_eq_left hd]
    have h := colon_rank_step (blockWeight b) I hI (MvPolynomial.X i)
      (MvPolynomial.isWeightedHomogeneous_X K (blockWeight b) i)
      (d - Finsupp.single (b i) 1)
    have hdadd : d - Finsupp.single (b i) 1 + blockWeight b i = d := by
      exact tsub_add_cancel_of_le hd
    have h' :
        Module.finrank K (sectionSpace (blockWeight b) (Ideal.span {MvPolynomial.X i} ⊔ I) d) +
          Module.finrank K (sectionSpace (blockWeight b) (I.colon {MvPolynomial.X i})
            (d - Finsupp.single (b i) 1)) =
        Module.finrank K (sectionSpace (blockWeight b) I d) := by
      exact Eq.mp (congrArg (fun q : κ →₀ ℕ =>
        Module.finrank K (sectionSpace (blockWeight b) (Ideal.span {MvPolynomial.X i} ⊔ I) q) +
          Module.finrank K (sectionSpace (blockWeight b) (I.colon {MvPolynomial.X i})
            (d - Finsupp.single (b i) 1)) =
        Module.finrank K (sectionSpace (blockWeight b) I q)) hdadd) h
    exact_mod_cast h'.symm
  · rw [ite_eq_right hd, add_zero]
    exact_mod_cast (section_rank_step_of_not_le b I hI (MvPolynomial.X i)
      (MvPolynomial.isWeightedHomogeneous_X K (blockWeight b) i) hd).symm
theorem iteratedColon_weighted (b : σ → κ) (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b)))
    (i : σ) (m : ℕ) :
    (OAI.PiExponentJets.W64.iteratedColon I (MvPolynomial.X i) m).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b)) := by
  induction m with
  | zero => exact hI
  | succ m ih =>
    exact homogeneous_colon (blockWeight b) _ ih
      (MvPolynomial.isWeightedHomogeneous_X K (blockWeight b) i)
theorem series_telescope [Finite σ] (b : σ → κ) (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b)))
    (i : σ) (m : ℕ) :
    series b I =
      (∑ j ∈ Finset.range m, MvPowerSeries.X (b i) ^ j *
        series b (Ideal.span {MvPolynomial.X i} ⊔
          OAI.PiExponentJets.W64.iteratedColon I (MvPolynomial.X i) j)) +
      MvPowerSeries.X (b i) ^ m *
        series b (OAI.PiExponentJets.W64.iteratedColon I (MvPolynomial.X i) m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs := series_colon_step b (OAI.PiExponentJets.W64.iteratedColon I (MvPolynomial.X i) m)
      (iteratedColon_weighted b I hI i m) i
    simp only [← OAI.PiExponentJets.W64.iteratedColon_succ] at hs
    rw [ih, hs, Finset.sum_range_succ, pow_succ]
    ring
theorem series_stabilized [Finite σ] (b : σ → κ) (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b)))
    (i : σ) (m : ℕ)
    (hstable : OAI.PiExponentJets.W64.iteratedColon I (MvPolynomial.X i) (m + 1) =
      OAI.PiExponentJets.W64.iteratedColon I (MvPolynomial.X i) m) :
    (1 - MvPowerSeries.X (b i)) * series b I =
      (∑ j ∈ Finset.range m, MvPowerSeries.X (b i) ^ j *
        ((1 - MvPowerSeries.X (b i)) *
          series b (Ideal.span {MvPolynomial.X i} ⊔
            OAI.PiExponentJets.W64.iteratedColon I (MvPolynomial.X i) j))) +
      MvPowerSeries.X (b i) ^ m *
        series b (Ideal.span {MvPolynomial.X i} ⊔
          OAI.PiExponentJets.W64.iteratedColon I (MvPolynomial.X i) m) := by
  have hs := series_colon_step b (OAI.PiExponentJets.W64.iteratedColon I (MvPolynomial.X i) m)
    (iteratedColon_weighted b I hI i m) i
  change _ = _ + MvPowerSeries.X (b i) *
    series b (OAI.PiExponentJets.W64.iteratedColon I (MvPolynomial.X i) (m + 1)) at hs
  rw [hstable] at hs
  have he : (1 - MvPowerSeries.X (b i)) *
      series b (OAI.PiExponentJets.W64.iteratedColon I (MvPolynomial.X i) m) =
      series b (Ideal.span {MvPolynomial.X i} ⊔
        OAI.PiExponentJets.W64.iteratedColon I (MvPolynomial.X i) m) := by
    linear_combination hs
  rw [series_telescope b I hI i m, mul_add, Finset.mul_sum]
  simp_rw [← mul_assoc,
    mul_comm ((1 : MvPowerSeries κ ℤ) - MvPowerSeries.X (b i)) (MvPowerSeries.X (b i) ^ _),
    mul_assoc]
  rw [he]
def denominator [Fintype σ] (b : σ → κ) : MvPolynomial κ ℤ :=
  ∏ i : σ, (1 - MvPolynomial.X (b i))
theorem series_rename {τ : Type*} (e : σ ≃ τ) (b : σ → κ)
    (I : Ideal (MvPolynomial σ K)) :
    series b I = series (b ∘ e.symm) (I.map (MvPolynomial.rename e).toRingHom) := by
  ext d
  simp only [series_coeff]
  exact congrArg (fun n : ℕ => (n : ℤ))
    (renameQuotient_section_finrank (blockWeight b) e I d)
theorem series_coordinate {τ : Type*} (b : Option τ → κ)
    (I : Ideal (MvPolynomial (Option τ) K)) (hX : MvPolynomial.X none ∈ I) :
    series b I = series (b ∘ Option.some)
      (OAI.PiExponentSiegel.W08.coordinateImageIdeal I) := by
  ext d
  simp only [series_coeff]
  exact congrArg (fun n : ℕ => (n : ℤ))
    (coordinateQuotient_section_finrank (blockWeight b) I hX d)
theorem blockPiece_no_variables [IsEmpty σ] (b : σ → κ) (d : κ →₀ ℕ) (hd : d ≠ 0) :
    MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b) d = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro p hp
  change p = 0
  apply MvPolynomial.IsWeightedHomogeneous.eq_zero_of_no_monomials hp
  intro a
  rw [weight_blockWeight]
  have ha : a = 0 := Subsingleton.elim _ _
  simpa [ha] using hd.symm
theorem series_no_variables [IsEmpty σ] (b : σ → κ) (I : Ideal (MvPolynomial σ K)) :
    series b I = MvPowerSeries.C
      (Module.finrank K (sectionSpace (blockWeight b) I 0) : ℤ) := by
  classical
  ext d
  by_cases hd : d = 0
  · subst d
    simp
  · rw [series_coeff, MvPowerSeries.coeff_C, ite_eq_right hd]
    have hz : sectionSpace (blockWeight b) I d = ⊥ := by
      rw [sectionSpace, blockPiece_no_variables b d hd, Submodule.map_bot]
    rw [hz]
    simp
theorem exists_numerator (σ : Type*) [Fintype σ] (b : σ → κ)
    (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b))) :
    ∃ P : MvPolynomial κ ℤ,
      (denominator b : MvPowerSeries κ ℤ) * series b I = P := by
  classical
  refine Fintype.induction_empty_option
    (P := fun τ _ => ∀ (b : τ → κ) (J : Ideal (MvPolynomial τ K)),
      J.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b)) →
      ∃ P : MvPolynomial κ ℤ,
        (denominator b : MvPowerSeries κ ℤ) * series b J = P)
    ?_ ?_ ?_ σ b I hI
  · intro α β _ e ih b J hJ
    letI : Fintype α := Fintype.ofEquiv β e.symm
    obtain ⟨P, hP⟩ := ih (b ∘ e) (J.map (MvPolynomial.rename e.symm).toRingHom)
      (renameImageIdeal_weighted (blockWeight b) e.symm J hJ)
    refine ⟨P, ?_⟩
    rw [series_rename e.symm b J]
    have hD : denominator (b ∘ e) = denominator b := by
      exact e.prod_comp (fun j => (1 - MvPolynomial.X (b j) : MvPolynomial κ ℤ))
    rw [hD] at hP
    exact hP
  · intro b J hJ
    refine ⟨MvPolynomial.C (Module.finrank K (sectionSpace (blockWeight b) J 0) : ℤ), ?_⟩
    simp only [denominator, Fintype.prod_empty, MvPolynomial.coe_one, one_mul,
      series_no_variables, MvPolynomial.coe_C]
  · intro α _ ih b J hJ
    let f : MvPolynomial (Option α) K := MvPolynomial.X none
    obtain ⟨m, hm⟩ := OAI.PiExponentJets.W06.exists_colon_pow_stable J f
    have hstable : OAI.PiExponentJets.W64.iteratedColon J f (m + 1) =
        OAI.PiExponentJets.W64.iteratedColon J f m := by
      simpa only [OAI.PiExponentJets.W64.iteratedColon_eq_colon_power] using hm
    let Jlower : ℕ → Ideal (MvPolynomial (Option α) K) :=
      fun j => Ideal.span {f} ⊔ OAI.PiExponentJets.W64.iteratedColon J f j
    have hlower : ∀ j, (Jlower j).IsHomogeneous
        (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b)) := by
      intro j
      apply Ideal.IsHomogeneous.sup
      · apply Ideal.homogeneous_span
        intro g hg
        obtain rfl := Set.mem_singleton_iff.mp hg
        exact ⟨blockWeight b none, MvPolynomial.isWeightedHomogeneous_X _ _ _⟩
      · exact iteratedColon_weighted b J hJ none j
    have hX : ∀ j, MvPolynomial.X none ∈ Jlower j := by
      intro j
      have hinc : Ideal.span {f} ≤ Jlower j := le_sup_left
      exact hinc (Ideal.subset_span (Set.mem_singleton f))
    choose P hP using fun j => ih (b ∘ Option.some)
      (OAI.PiExponentSiegel.W08.coordinateImageIdeal (Jlower j))
      (coordinateImageIdeal_weighted (blockWeight b) (Jlower j) (hlower j))
    have hseries : ∀ j,
        (denominator (b ∘ Option.some) : MvPowerSeries κ ℤ) * series b (Jlower j) = P j := by
      intro j
      rw [series_coordinate b (Jlower j) (hX j)]
      exact hP j
    let A : MvPolynomial κ ℤ := 1 - MvPolynomial.X (b none)
    let Pout : MvPolynomial κ ℤ :=
      (∑ j ∈ Finset.range m, MvPolynomial.X (b none) ^ j * (A * P j)) +
        MvPolynomial.X (b none) ^ m * P m
    refine ⟨Pout, ?_⟩
    have hD : denominator b = A * denominator (b ∘ Option.some) := by
      simp [denominator, Fintype.prod_option, A]
    rw [hD, MvPolynomial.coe_mul]
    have hs := series_stabilized b J hJ none m hstable
    have hA : (A : MvPowerSeries κ ℤ) = 1 - MvPowerSeries.X (b none) := by
      change MvPolynomial.coeToMvPowerSeries.ringHom
        ((1 : MvPolynomial κ ℤ) - MvPolynomial.X (b none)) = _
      rw [map_sub, map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_X]
    rw [← hA] at hs
    change (A : MvPowerSeries κ ℤ) * series b J =
      (∑ j ∈ Finset.range m, MvPowerSeries.X (b none) ^ j *
        ((A : MvPowerSeries κ ℤ) * series b (Jlower j))) +
      MvPowerSeries.X (b none) ^ m * series b (Jlower m) at hs
    rw [mul_comm (A : MvPowerSeries κ ℤ)
      (denominator (b ∘ Option.some) : MvPowerSeries κ ℤ), mul_assoc,
      hs, mul_add, Finset.mul_sum]
    have hrearr (j : ℕ) :
        (denominator (b ∘ Option.some) : MvPowerSeries κ ℤ) *
          (MvPowerSeries.X (b none) ^ j * ((A : MvPowerSeries κ ℤ) * series b (Jlower j))) =
        MvPowerSeries.X (b none) ^ j * ((A : MvPowerSeries κ ℤ) * (P j : MvPowerSeries κ ℤ)) := by
      rw [← hseries j]
      ring
    simp_rw [hrearr]
    rw [mul_left_comm, hseries m]
    change _ = MvPolynomial.coeToMvPowerSeries.ringHom Pout
    simp only [Pout, map_add, map_sum, map_mul, map_pow,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
end BlockWeights
section RectangularSeries
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
def rectSeries (A : κ → PowerSeries ℤ) : MvPowerSeries κ ℤ :=
  fun d => ∏ j : κ, PowerSeries.coeff (d j) (A j)
@[simp] theorem rectSeries_coeff (A : κ → PowerSeries ℤ) (d : κ →₀ ℕ) :
    MvPowerSeries.coeff d (rectSeries A) = ∏ j : κ, PowerSeries.coeff (d j) (A j) := rfl
theorem rectSeries_one : rectSeries (fun _ : κ => (1 : PowerSeries ℤ)) = 1 := by
  ext d
  by_cases hd : d = 0
  · subst d
    simp
  · obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
      by_contra h
      apply hd
      ext j
      simpa using not_exists.mp h j
    rw [rectSeries_coeff, MvPowerSeries.coeff_one, ite_eq_right hd]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [PowerSeries.coeff_one, hj])
theorem rectSeries_factor (A : κ → PowerSeries ℤ) (i : κ) :
    (1 - MvPowerSeries.X i) * rectSeries A =
      rectSeries (Function.update A i ((1 - PowerSeries.X) * A i)) := by
  classical
  ext d
  let rest : ℤ := ∏ j ∈ Finset.univ.erase i, PowerSeries.coeff (d j) (A j)
  have hfull : (∏ j : κ, PowerSeries.coeff (d j) (A j)) =
      PowerSeries.coeff (d i) (A i) * rest :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hright :
      (∏ j : κ, PowerSeries.coeff (d j)
        (Function.update A i ((1 - PowerSeries.X) * A i) j)) =
      PowerSeries.coeff (d i) ((1 - PowerSeries.X) * A i) * rest := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hminus : (∏ j : κ, PowerSeries.coeff ((d - Finsupp.single i 1 : κ →₀ ℕ) j) (A j)) =
      PowerSeries.coeff (d i - 1) (A i) * rest := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), Nat.sub_zero]
  have hc : PowerSeries.coeff (d i) ((1 - PowerSeries.X) * A i) =
      PowerSeries.coeff (d i) (A i) -
        if 1 ≤ d i then PowerSeries.coeff (d i - 1) (A i) else 0 := by
    rw [sub_mul, one_mul, map_sub, ← pow_one (PowerSeries.X : PowerSeries ℤ),
      PowerSeries.coeff_X_pow_mul']
  rw [sub_mul, one_mul, map_sub, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  simp only [rectSeries_coeff, one_mul, Finsupp.single_le_iff]
  rw [hfull, hright, hc]
  by_cases hd : 1 ≤ d i
  · rw [ite_eq_left hd, ite_eq_left hd, hminus]
    ring
  · rw [ite_eq_right hd, ite_eq_right hd]
    ring
theorem rectSeries_factor_pow (A : κ → PowerSeries ℤ) (i : κ) (n : ℕ) :
    (1 - MvPowerSeries.X i) ^ n * rectSeries A =
      rectSeries (Function.update A i ((1 - PowerSeries.X) ^ n * A i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, rectSeries_factor]
    congr 1
    ext j
    by_cases hj : j = i
    · subst j
      simp [pow_succ', mul_assoc]
    · simp [Function.update_of_ne hj]
theorem rectSeries_denominator (n : κ → ℕ) (A : κ → PowerSeries ℤ)
    (hA : ∀ j, (1 - PowerSeries.X) ^ n j * A j = 1) :
    (∏ j : κ, (1 - MvPowerSeries.X j) ^ n j) * rectSeries A = 1 := by
  have h (S : Finset κ) :
      (∏ j ∈ S, (1 - MvPowerSeries.X j) ^ n j) * rectSeries A =
        rectSeries (fun j => if j ∈ S then 1 else A j) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, mul_assoc, ih, rectSeries_factor_pow]
      congr 1
      ext j
      by_cases hj : j = i
      · subst j
        simp [hi, hA]
      · simp [hj]
  simpa only [Finset.mem_univ, ite_eq_left, rectSeries_one] using h Finset.univ
def inverseDenominator (n : κ → ℕ) : MvPowerSeries κ ℤ :=
  rectSeries (fun j => (PowerSeries.invOneSubPow ℤ (n j)).val)
theorem invOneSubPow_coeff_multichoose (n d : ℕ) :
    PowerSeries.coeff d (PowerSeries.invOneSubPow ℤ n).val = (n.multichoose d : ℤ) := by
  cases n with
  | zero =>
    cases d <;> simp [PowerSeries.invOneSubPow_zero]
  | succ n =>
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      Nat.multichoose_eq]
    congr 1
    have h : n + 1 + d - 1 = n + d := by omega
    rw [h, Nat.choose_symm_add]
@[simp] theorem inverseDenominator_coeff (n : κ → ℕ) (d : κ →₀ ℕ) :
    MvPowerSeries.coeff d (inverseDenominator n) =
      ∏ j : κ, ((n j).multichoose (d j) : ℤ) := by
  simp [inverseDenominator, invOneSubPow_coeff_multichoose]
def blockCount {σ : Type*} [Fintype σ] (b : σ → κ) (j : κ) : ℕ :=
  (Finset.univ.filter (fun i => b i = j)).card
theorem denominator_blocks {σ : Type*} [Fintype σ] (b : σ → κ) :
    denominator b = ∏ j : κ, (1 - MvPolynomial.X j) ^ blockCount b j := by
  classical
  simpa only [denominator, blockCount, Finset.prod_const] using
    (Finset.prod_fiberwise' Finset.univ b
      (fun j => (1 - MvPolynomial.X j : MvPolynomial κ ℤ))).symm
theorem denominator_inverse {σ : Type*} [Fintype σ] (b : σ → κ) :
    (denominator b : MvPowerSeries κ ℤ) * inverseDenominator (blockCount b) = 1 := by
  rw [denominator_blocks]
  change MvPolynomial.coeToMvPowerSeries.ringHom
    (∏ j : κ, (1 - MvPolynomial.X j) ^ blockCount b j) * inverseDenominator _ = _
  simp only [map_prod, map_pow, map_sub, map_one,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  apply rectSeries_denominator
  intro j
  have h := PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val
    ℤ 0 (blockCount b j)
  simpa [PowerSeries.invOneSubPow_zero] using h
theorem coefficients_eventually_polynomial (n : κ → ℕ) (P : MvPolynomial κ ℤ) :
    ∃ Q : MvPolynomial κ ℚ, ∃ N : ℕ, ∀ d : κ →₀ ℕ,
      (∀ j, N ≤ d j) →
      MvPolynomial.eval (fun j => (d j : ℚ)) Q =
        ((MvPowerSeries.coeff d ((P : MvPowerSeries κ ℤ) * inverseDenominator n) : ℤ) : ℚ) := by
  classical
  choose U NU hU using fun j : κ => ambientBlockPolynomial (n j)
  let N : ℕ := P.totalDegree + (∑ j : κ, NU j) + 1
  let Q : MvPolynomial κ ℚ :=
    ∑ a ∈ P.support, MvPolynomial.C (P.coeff a : ℚ) *
      ∏ j : κ, ((U j).comp (Polynomial.X - Polynomial.C (a j : ℚ))).toMvPolynomial j
  refine ⟨Q, N, ?_⟩
  intro d hd
  have hbounds (a : κ →₀ ℕ) (ha : a ∈ P.support) (j : κ) :
      a j ≤ d j ∧ NU j ≤ d j - a j := by
    have ha' : a j ≤ P.totalDegree := by
      calc a j ≤ ∑ j : κ, a j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        _ = a.degree := (Finsupp.degree_eq_sum a).symm
        _ ≤ P.totalDegree := MvPolynomial.le_totalDegree ha
    have hNU : NU j ≤ ∑ j : κ, NU j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hdj := hd j
    dsimp [N] at hdj
    omega
  have hcoef :
      MvPowerSeries.coeff d ((P : MvPowerSeries κ ℤ) * inverseDenominator n) =
        ∑ a ∈ P.support, P.coeff a *
          ∏ j : κ, ((n j).multichoose (d j - a j) : ℤ) := by
    change MvPowerSeries.coeff d
      (MvPolynomial.coeToMvPowerSeries.ringHom P * inverseDenominator n) = _
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have had : a ≤ d := fun j => (hbounds a ha j).1
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial,
      MvPowerSeries.coeff_monomial_mul, ite_eq_left had, inverseDenominator_coeff]
    simp only [Finsupp.tsub_apply]
  rw [hcoef]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
  change MvPolynomial.eval (fun j => (d j : ℚ))
    (∑ a ∈ P.support, MvPolynomial.C (P.coeff a : ℚ) *
      ∏ j : κ, ((U j).comp (Polynomial.X - Polynomial.C (a j : ℚ))).toMvPolynomial j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [MvPolynomial.eval_toMvPolynomial, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, ← Nat.cast_sub (hbounds a ha j).1,
    hU j (d j - a j) (hbounds a ha j).2]
theorem exists_polynomial {σ : Type*} [Fintype σ] (b : σ → κ)
    (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K (blockWeight b))) :
    ∃ Q : MvPolynomial κ ℚ, ∃ N : ℕ, ∀ d : κ →₀ ℕ,
      (∀ j, N ≤ d j) →
      MvPolynomial.eval (fun j => (d j : ℚ)) Q =
        (Module.finrank K (sectionSpace (blockWeight b) I d) : ℚ) := by
  obtain ⟨P, hP⟩ := exists_numerator σ b I hI
  obtain ⟨Q, N, hQ⟩ := coefficients_eventually_polynomial (blockCount b) P
  refine ⟨Q, N, ?_⟩
  have hs : series b I = (P : MvPowerSeries κ ℤ) * inverseDenominator (blockCount b) := by
    calc
      series b I = ((denominator b : MvPowerSeries κ ℤ) *
          inverseDenominator (blockCount b)) * series b I := by
        rw [denominator_inverse, one_mul]
      _ = ((denominator b : MvPowerSeries κ ℤ) * series b I) *
          inverseDenominator (blockCount b) := by ring
      _ = _ := by rw [hP]
  intro d hd
  have h := hQ d hd
  rw [← hs, series_coeff, Int.cast_natCast] at h
  exact h
end RectangularSeries
end HilbertMulti
namespace HilbertMulti
def pairBlocks (n m : ℕ) : Fin (n + m) → Fin 2 :=
  Fin.addCases (fun _ => 0) (fun _ => 1)
def tripleBlocks (n m o : ℕ) : Fin (n + m + o) → Fin 3 :=
  Fin.addCases (Fin.addCases (fun _ => 0) (fun _ => 1)) (fun _ => 2)
def pairDegree (s t : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => if j = 0 then s else t)
def tripleDegree (s t u : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => if j = 0 then s else if j = 1 then t else u)
theorem mapDomain_fin_apply {n : ℕ} {κ : Type*} [DecidableEq κ] (b : Fin n → κ)
    (a : Fin n →₀ ℕ) (j : κ) :
    (a.mapDomain b) j = ∑ i : Fin n, if b i = j then a i else 0 := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finsupp.single_apply, eq_comm]
theorem pairBlockPiece (n m s t : ℕ) :
    MvPolynomial.weightedHomogeneousSubmodule ℂ (blockWeight (pairBlocks n m))
      (pairDegree s t) =
    MvPolynomial.restrictSupport ℂ {a : Fin (n + m) →₀ ℕ |
      (∑ i : Fin n, a (Fin.castAdd m i)) = s ∧
      (∑ i : Fin m, a (Fin.natAdd n i)) = t} := by
  rw [blockPiece_eq]
  congr 1
  ext a
  constructor
  · intro h
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp [mapDomain_fin_apply, Fin.sum_univ_add, pairBlocks, pairDegree] at h0 h1
    exact ⟨h0, h1⟩
  · intro h
    ext j
    fin_cases j <;>
      simp [mapDomain_fin_apply, Fin.sum_univ_add, pairBlocks, pairDegree, h.1, h.2]
theorem tripleBlockPiece (n m o s t u : ℕ) :
    MvPolynomial.weightedHomogeneousSubmodule ℂ (blockWeight (tripleBlocks n m o))
      (tripleDegree s t u) =
    MvPolynomial.restrictSupport ℂ {a : Fin (n + m + o) →₀ ℕ |
      (∑ i : Fin n, a (Fin.castAdd o (Fin.castAdd m i))) = s ∧
      (∑ i : Fin m, a (Fin.castAdd o (Fin.natAdd n i))) = t ∧
      (∑ i : Fin o, a (Fin.natAdd (n + m) i)) = u} := by
  rw [blockPiece_eq]
  congr 1
  ext a
  constructor
  · intro h
    have h0 := congrArg (fun d : Fin 3 →₀ ℕ => d 0) h
    have h1 := congrArg (fun d : Fin 3 →₀ ℕ => d 1) h
    have h2 := congrArg (fun d : Fin 3 →₀ ℕ => d 2) h
    simp [mapDomain_fin_apply, Fin.sum_univ_add, tripleBlocks, tripleDegree] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · intro h
    ext j
    fin_cases j <;>
      simp [mapDomain_fin_apply, Fin.sum_univ_add, tripleBlocks, tripleDegree,
        h.1, h.2.1, h.2.2]
end HilbertMulti
namespace IncidenceLocal
open LinearMap (BilinForm)
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
def alternatingSubmodule : Submodule A (BilinForm A M) :=
  { add_mem' := fun hD hE => hD.add hE
    carrier := {D | D.IsAlt}
    zero_mem' := LinearMap.BilinForm.isAlt_zero
    smul_mem' := fun c _ hD => hD.smul c }
def directionAnnihilator (v : M) : Submodule A (Module.Dual A M) :=
  { add_mem' := by
      intro y z hy hz
      change (y + z) v = 0
      change y v = 0 at hy
      change z v = 0 at hz
      simp only [LinearMap.add_apply, hy, hz, add_zero]
    carrier := {y | y v = 0}
    zero_mem' := rfl
    smul_mem' := by
      intro c y hy
      change (c • y) v = 0
      change y v = 0 at hy
      simp only [LinearMap.smul_apply, hy, smul_zero] }
def anchoredForm (l y : Module.Dual A M) : BilinForm A M :=
  LinearMap.BilinForm.linMulLin l y - LinearMap.BilinForm.linMulLin y l
theorem anchoredForm_isAlt (l y : Module.Dual A M) : (anchoredForm l y).IsAlt := by
  intro x
  simp only [anchoredForm, LinearMap.sub_apply, LinearMap.BilinForm.linMulLin_apply]
  ring
theorem anchoredForm_evaluate (v : M) (l : Module.Dual A M) (hl : l v = 1)
    (y : Module.Dual A M) (hy : y v = 0) : anchoredForm l y v = y := by
  ext x
  simp only [anchoredForm, LinearMap.sub_apply, LinearMap.BilinForm.linMulLin_apply,
    hl, hy, one_mul, zero_mul, sub_zero]
def directionSection (v : M) (l : Module.Dual A M) :
    directionAnnihilator (A := A) v →ₗ[A] alternatingSubmodule (A := A) (M := M) where
  toFun y := ⟨anchoredForm l y.1, anchoredForm_isAlt l y.1⟩
  map_add' y z := by
    apply Subtype.ext
    change anchoredForm l (y.1 + z.1) = anchoredForm l y.1 + anchoredForm l z.1
    ext x w
    simp only [anchoredForm, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.BilinForm.linMulLin_apply]
    ring
  map_smul' c y := by
    apply Subtype.ext
    change anchoredForm l (c • y.1) = c • anchoredForm l y.1
    ext x w
    simp only [anchoredForm, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.BilinForm.linMulLin_apply, smul_eq_mul]
    ring
def homogeneousSection (v : M) (l : Module.Dual A M) :
    (A × directionAnnihilator (A := A) v) →ₗ[A] (A × alternatingSubmodule (A := A) (M := M)) :=
  (LinearMap.id : A →ₗ[A] A).prodMap (directionSection v l)
section Line
variable {E : Type*} [AddCommGroup E] [Module A E]
end Line
def quotientSection (v : M) (l : Module.Dual A M)
    (r : Module.Dual A (A × directionAnnihilator (A := A) v)) :
    LinearMap.ker r →ₗ[A] (A × alternatingSubmodule (A := A) (M := M)) :=
  (homogeneousSection v l).comp (LinearMap.ker r).subtype
section Pivot
variable {ι : Type*}
section FreeQuotient
variable {E : Type*} [AddCommGroup E] [Module A E]
end FreeQuotient
section AnnihilatorCoordinates
variable [Fintype ι] [DecidableEq ι]
end AnnihilatorCoordinates
end Pivot
section ChartTorsion
variable {n m : ℕ} {D : Type*} [AddCommGroup D]
  [Module (MvPolynomial (Fin (n + m)) A) D]
end ChartTorsion
section ComplexFiber
variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
end ComplexFiber
section ScalarRatio
variable {n : ℕ}
end ScalarRatio
section RegularVariables
variable {σ : Type*}
end RegularVariables
end IncidenceLocal
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.MixedHilbert
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
def pairRepresentatives {n m : ℕ} (T : Set (ProjectivePoint n × ProjectivePoint m)) :
    Set (Point (n + m)) :=
  {w | ∃ x : Point n, ∃ y : Point m, ∃ hx : x ≠ 0, ∃ hy : y ≠ 0,
    (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy) ∈ T ∧ w = joinPoints x y}
def pairSection {n m : ℕ} (T : Set (ProjectivePoint n × ProjectivePoint m)) (s t : ℕ) :
    Submodule ℂ (Poly (n + m) ⧸ MvPolynomial.vanishingIdeal ℂ (pairRepresentatives T)) :=
  (MvPolynomial.restrictSupport ℂ {d : Fin (n + m) →₀ ℕ |
    (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
      (∑ i : Fin m, d (Fin.natAdd n i)) = t}).map
    (Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ (pairRepresentatives T))).toLinearMap
theorem pairSection_finite {n m : ℕ}
    (T : Set (ProjectivePoint n × ProjectivePoint m)) (s t : ℕ) :
    Module.Finite ℂ (pairSection T s t) := by
  classical
  let S := {d : Fin (n + m) →₀ ℕ |
    (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
      (∑ i : Fin m, d (Fin.natAdd n i)) = t}
  have hS : MvPolynomial.restrictSupport ℂ S ≤
      MvPolynomial.restrictDegree (Fin (n + m)) ℂ (s + t) := by
    apply MvPolynomial.restrictSupport_mono
    intro d hd i
    have htotal : (∑ j : Fin (n + m), d j) = s + t := by
      rw [Fin.sum_univ_add, hd.1, hd.2]
    calc
      d i ≤ ∑ j : Fin (n + m), d j :=
        Finset.single_le_sum (fun j hj => Nat.zero_le _) (Finset.mem_univ i)
      _ = s + t := htotal
  haveI : Module.Finite ℂ (MvPolynomial.restrictSupport ℂ S) :=
    Module.Finite.of_injective (Submodule.inclusion hS) (by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : MvPolynomial.restrictDegree (Fin (n + m)) ℂ (s + t) =>
        (z : MvPolynomial (Fin (n + m)) ℂ) ) hxy)
  change Module.Finite ℂ ((MvPolynomial.restrictSupport ℂ S).map
    (Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ (pairRepresentatives T))).toLinearMap)
  infer_instance
noncomputable instance pairSectionFinite {n m : ℕ}
    (T : Set (ProjectivePoint n × ProjectivePoint m)) (s t : ℕ) :
    Module.Finite ℂ (pairSection T s t) := pairSection_finite T s t
def pairHilbert {n m : ℕ} (T : Set (ProjectivePoint n × ProjectivePoint m)) (s t : ℕ) : ℕ :=
  Module.finrank ℂ (pairSection T s t)
theorem pairRepresentatives_left_smul {n m : ℕ}
    (T : Set (ProjectivePoint n × ProjectivePoint m))
    {w : Point (n + m)} (hw : w ∈ pairRepresentatives T)
    {c : ℂ} (hc : c ≠ 0) :
    joinPoints (c • (firstPoint w)) (secondPoint w) ∈ pairRepresentatives T := by
  obtain ⟨x, y, hx, hy, hmem, rfl⟩ := hw
  show joinPoints (c • firstPoint (joinPoints x y)) (secondPoint (joinPoints x y)) ∈ _
  have hfirst : firstPoint (joinPoints x y : Point (n + m)) = x := by
    ext i
    simp [firstPoint, joinPoints]
  have hsecond : secondPoint (joinPoints x y : Point (n + m)) = y := by
    ext i
    simp [secondPoint, joinPoints]
  rw [hfirst, hsecond]
  refine ⟨c • x, y, smul_ne_zero hc hx, hy, ?_, rfl⟩
  have hxproj : Projectivization.mk ℂ (c • x) (smul_ne_zero hc hx) =
      Projectivization.mk ℂ x hx :=
    (Projectivization.mk_eq_mk_iff' ℂ (c • x) x _ _).2 ⟨c, rfl⟩
  rw [hxproj]
  exact hmem
theorem pairRepresentatives_right_smul {n m : ℕ}
    (T : Set (ProjectivePoint n × ProjectivePoint m))
    {w : Point (n + m)} (hw : w ∈ pairRepresentatives T)
    {c : ℂ} (hc : c ≠ 0) :
    joinPoints (firstPoint w) (c • (secondPoint w)) ∈ pairRepresentatives T := by
  obtain ⟨x, y, hx, hy, hmem, rfl⟩ := hw
  show joinPoints (firstPoint (joinPoints x y)) (c • secondPoint (joinPoints x y)) ∈ _
  have hfirst : firstPoint (joinPoints x y : Point (n + m)) = x := by
    ext i
    simp [firstPoint, joinPoints]
  have hsecond : secondPoint (joinPoints x y : Point (n + m)) = y := by
    ext i
    simp [secondPoint, joinPoints]
  rw [hfirst, hsecond]
  refine ⟨x, c • y, hx, smul_ne_zero hc hy, ?_, rfl⟩
  have hyproj : Projectivization.mk ℂ (c • y) (smul_ne_zero hc hy) =
      Projectivization.mk ℂ y hy :=
    (Projectivization.mk_eq_mk_iff' ℂ (c • y) y _ _).2 ⟨c, rfl⟩
  rw [hyproj]
  exact hmem
theorem pairSection_finrank_eq {n m : ℕ}
    (T : Set (ProjectivePoint n × ProjectivePoint m)) (s t : ℕ) :
    pairHilbert T s t +
      Module.finrank ℂ (sectionKernel
        (MvPolynomial.vanishingIdeal ℂ (pairRepresentatives T))
        {d : Fin (n + m) →₀ ℕ |
          (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
          (∑ i : Fin m, d (Fin.natAdd n i)) = t}) =
      Module.finrank ℂ (MvPolynomial.restrictSupport ℂ
        {d : Fin (n + m) →₀ ℕ |
          (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
          (∑ i : Fin m, d (Fin.natAdd n i)) = t}) := by
  haveI := finite_pairExponents (n := n) (m := m) (s := s) (t := t)
  exact section_finrank_eq _ _
local instance ddLocal842x121z0 (R : Type*) {M : Type*} [CommSemiring R] {σ : Type*} (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
theorem pairRepresentatives_blockHomogeneous {n m : ℕ}
    (T : Set (ProjectivePoint n × ProjectivePoint m)) :
    (MvPolynomial.vanishingIdeal ℂ (pairRepresentatives T)).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule ℂ
        (HilbertMulti.blockWeight (HilbertMulti.pairBlocks n m))) := by
  classical
  apply HilbertMulti.vanishingIdeal_blockHomogeneous
  intro w hw c hc
  obtain ⟨x, y, hx, hy, hmem, rfl⟩ := hw
  refine ⟨c 0 • x, c 1 • y, smul_ne_zero (hc 0) hx, smul_ne_zero (hc 1) hy, ?_, ?_⟩
  · have hxp : Projectivization.mk ℂ (c 0 • x) (smul_ne_zero (hc 0) hx) =
        Projectivization.mk ℂ x hx :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c 0, rfl⟩
    have hyp : Projectivization.mk ℂ (c 1 • y) (smul_ne_zero (hc 1) hy) =
        Projectivization.mk ℂ y hy :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c 1, rfl⟩
    rw [hxp, hyp]
    exact hmem
  · ext i
    cases i using Fin.addCases <;> simp [HilbertMulti.pairBlocks, joinPoints, smul_eq_mul]
theorem parameterBaseHilbert_eventually_polynomial {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) :
    ∃ P : BaseHilbertPolynomial, ∃ N : ℕ, ∀ s t : ℕ, N ≤ s → N ≤ t →
      MvPolynomial.eval (Fin.cons (s : ℚ) (fun _ : Fin 1 => (t : ℚ))) P =
        (pairHilbert (liftedParameterBase C Γ H) s t : ℚ) := by
  classical
  let T := liftedParameterBase C Γ H
  let I := MvPolynomial.vanishingIdeal ℂ (pairRepresentatives T)
  obtain ⟨P, N, hP⟩ := HilbertMulti.exists_polynomial (HilbertMulti.pairBlocks e (e + e)) I
    (pairRepresentatives_blockHomogeneous T)
  refine ⟨P, N, ?_⟩
  intro s t hs ht
  let d := HilbertMulti.pairDegree s t
  have hd : ∀ j : Fin 2, N ≤ d j := by
    intro j
    fin_cases j
    · simpa [d, HilbertMulti.pairDegree] using hs
    · simpa [d, HilbertMulti.pairDegree] using ht
  have h := hP d hd
  have hspace : HilbertMulti.sectionSpace
      (HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e))) I d =
      pairSection T s t := by
    rw [HilbertMulti.sectionSpace, HilbertMulti.pairBlockPiece]
    rfl
  have hev : (fun j : Fin 2 => (d j : ℚ)) =
      Fin.cons (s : ℚ) (fun _ : Fin 1 => (t : ℚ)) := by
    ext j
    fin_cases j <;> rfl
  rw [hev, hspace] at h
  exact h
def tripleRepresentatives {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o)) :
    Set (Point (n + m + o)) :=
  {w | ∃ x : Point n, ∃ y : Point m, ∃ z : Point o,
    ∃ hx : x ≠ 0, ∃ hy : y ≠ 0, ∃ hz : z ≠ 0,
      ((Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy),
        Projectivization.mk ℂ z hz) ∈ T ∧ w = joinPoints (joinPoints x y) z}
def tripleSection {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o)) (s t u : ℕ) :
    Submodule ℂ (Poly (n + m + o) ⧸ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T)) :=
  (MvPolynomial.restrictSupport ℂ {d : Fin (n + m + o) →₀ ℕ |
    (∑ i : Fin n, d (Fin.castAdd o (Fin.castAdd m i))) = s ∧
    (∑ i : Fin m, d (Fin.castAdd o (Fin.natAdd n i))) = t ∧
    (∑ i : Fin o, d (Fin.natAdd (n + m) i)) = u}).map
    (Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))).toLinearMap
theorem tripleSection_finite {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o)) (s t u : ℕ) :
    Module.Finite ℂ (tripleSection T s t u) := by
  classical
  let S := {d : Fin (n + m + o) →₀ ℕ |
    (∑ i : Fin n, d (Fin.castAdd o (Fin.castAdd m i))) = s ∧
    (∑ i : Fin m, d (Fin.castAdd o (Fin.natAdd n i))) = t ∧
    (∑ i : Fin o, d (Fin.natAdd (n + m) i)) = u}
  have hS : MvPolynomial.restrictSupport ℂ S ≤
      MvPolynomial.restrictDegree (Fin (n + m + o)) ℂ (s + t + u) := by
    apply MvPolynomial.restrictSupport_mono
    intro d hd i
    have htotal : (∑ j : Fin (n + m + o), d j) = s + t + u := by
      rw [Fin.sum_univ_add, Fin.sum_univ_add, hd.1, hd.2.1, hd.2.2]
    calc
      d i ≤ ∑ j : Fin (n + m + o), d j :=
        Finset.single_le_sum (fun j hj => Nat.zero_le _) (Finset.mem_univ i)
      _ = s + t + u := htotal
  haveI : Module.Finite ℂ (MvPolynomial.restrictSupport ℂ S) :=
    Module.Finite.of_injective (Submodule.inclusion hS) (by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : MvPolynomial.restrictDegree (Fin (n + m + o)) ℂ (s + t + u) =>
        (z : MvPolynomial (Fin (n + m + o)) ℂ)) hxy)
  change Module.Finite ℂ ((MvPolynomial.restrictSupport ℂ S).map
    (Ideal.Quotient.mkₐ ℂ
      (MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))).toLinearMap)
  infer_instance
noncomputable instance tripleSectionFinite {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o)) (s t u : ℕ) :
    Module.Finite ℂ (tripleSection T s t u) := tripleSection_finite T s t u
def tripleHilbert {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o)) (s t u : ℕ) : ℕ :=
  Module.finrank ℂ (tripleSection T s t u)
theorem tripleRepresentatives_blockHomogeneous {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o)) :
    (MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T)).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule ℂ
        (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks n m o))) := by
  classical
  apply HilbertMulti.vanishingIdeal_blockHomogeneous
  intro w hw c hc
  obtain ⟨x, y, z, hx, hy, hz, hmem, rfl⟩ := hw
  refine ⟨c 0 • x, c 1 • y, c 2 • z,
    smul_ne_zero (hc 0) hx, smul_ne_zero (hc 1) hy, smul_ne_zero (hc 2) hz, ?_, ?_⟩
  · have hxp : Projectivization.mk ℂ (c 0 • x) (smul_ne_zero (hc 0) hx) =
        Projectivization.mk ℂ x hx :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c 0, rfl⟩
    have hyp : Projectivization.mk ℂ (c 1 • y) (smul_ne_zero (hc 1) hy) =
        Projectivization.mk ℂ y hy :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c 1, rfl⟩
    have hzp : Projectivization.mk ℂ (c 2 • z) (smul_ne_zero (hc 2) hz) =
        Projectivization.mk ℂ z hz :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c 2, rfl⟩
    rw [hxp, hyp, hzp]
    exact hmem
  · ext i
    cases i using Fin.addCases with
    | left i => cases i using Fin.addCases <;>
        simp [HilbertMulti.tripleBlocks, joinPoints, smul_eq_mul]
    | right i => simp [HilbertMulti.tripleBlocks, joinPoints, smul_eq_mul]
theorem compactIncidenceHilbert_eventually_polynomial {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) :
    ∃ P : IncidenceHilbertPolynomial, ∃ N : ℕ, ∀ s t u : ℕ, N ≤ s → N ≤ t → N ≤ u →
      MvPolynomial.eval (Fin.cons (s : ℚ) (Fin.cons (t : ℚ) (fun _ : Fin 1 => (u : ℚ)))) P =
        (tripleHilbert (incidenceTriples C Γ H) s t u : ℚ) := by
  classical
  let T := incidenceTriples C Γ H
  let I := MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T)
  obtain ⟨P, N, hP⟩ := HilbertMulti.exists_polynomial
    (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)) I
    (tripleRepresentatives_blockHomogeneous T)
  refine ⟨P, N, ?_⟩
  intro s t u hs ht hu
  let d := HilbertMulti.tripleDegree s t u
  have hd : ∀ j : Fin 3, N ≤ d j := by
    intro j
    fin_cases j
    · simpa [d, HilbertMulti.tripleDegree] using hs
    · simpa [d, HilbertMulti.tripleDegree] using ht
    · simpa [d, HilbertMulti.tripleDegree] using hu
  have h := hP d hd
  have hspace : HilbertMulti.sectionSpace
      (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1))) I d =
      tripleSection T s t u := by
    rw [HilbertMulti.sectionSpace, HilbertMulti.tripleBlockPiece]
    rfl
  have hev : (fun j : Fin 3 => (d j : ℚ)) =
      Fin.cons (s : ℚ) (Fin.cons (t : ℚ) (fun _ : Fin 1 => (u : ℚ))) := by
    ext j
    fin_cases j <;> rfl
  rw [hev, hspace] at h
  exact h
def parameterBaseHilbert {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) : BaseHilbertPolynomial :=
  (parameterBaseHilbert_eventually_polynomial C Γ H).choose
def compactIncidenceHilbert {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) : IncidenceHilbertPolynomial :=
  (compactIncidenceHilbert_eventually_polynomial C Γ H).choose
def mixedBaseDegree {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) (h j i : ℕ) : ℚ :=
  if i ≤ h then mixedHilbertCoefficient (parameterBaseHilbert C Γ H) (h - i) (i + j) else 0
def pointIncidenceIntegral {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) (h j : ℕ) : ℚ :=
  pointParameterCoefficient (compactIncidenceHilbert C Γ H) (flatDim e + h) j
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.SegreClosureSupport
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
def segreRow {n m : ℕ} (i : Fin n) : Point (n * m) →ₗ[ℂ] Point m :=
  LinearMap.pi (fun j => LinearMap.proj (finProdFinEquiv (i, j)))
def segreColumn {n m : ℕ} (j : Fin m) : Point (n * m) →ₗ[ℂ] Point n :=
  LinearMap.pi (fun i => LinearMap.proj (finProdFinEquiv (i, j)))
def fixedSegreLinear {n m o : ℕ} (p : ProjectivePoint n) (q : ProjectivePoint m) :
    Point o →ₗ[ℂ] Point ((n * m) * o) where
  toFun x := segreVector (segreVector p.rep q.rep) x
  map_add' x y := by
    funext k
    simp [segreVector, Pi.add_apply, mul_add]
  map_smul' c x := by
    funext k
    simp [segreVector, Pi.smul_apply, smul_eq_mul, mul_left_comm]
def threeLinearSegrePullback {b n m o : ℕ}
    (A : Point b →ₗ[ℂ] Point n) (B : Point b →ₗ[ℂ] Point m)
    (C : Point b →ₗ[ℂ] Point o) : Poly ((n * m) * o) →ₐ[ℂ] Poly b :=
  MvPolynomial.aeval (fun k =>
    let ij := finProdFinEquiv.symm (finProdFinEquiv.symm k).1
    linearCoordinate A ij.1 * linearCoordinate B ij.2 *
      linearCoordinate C (finProdFinEquiv.symm k).2)
theorem segrePoint_mk {n m : ℕ} (v : Point n) (w : Point m)
    (hv : v ≠ 0) (hw : w ≠ 0) :
    segrePoint (Projectivization.mk ℂ v hv) (Projectivization.mk ℂ w hw) =
      Projectivization.mk ℂ (segreVector v w) (segreVector_ne_zero v w hv hw) := by
  unfold segrePoint
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
  have hrepA : ∀ i, (Projectivization.mk ℂ v hv).rep i = (a : ℂ) * v i := by
    intro i
    have hi := congrFun ha i
    change (a : ℂ) * v i = _ at hi
    exact hi.symm
  have hrepB : ∀ i, (Projectivization.mk ℂ w hw).rep i = (b : ℂ) * w i := by
    intro i
    have hi := congrFun hb i
    change (b : ℂ) * w i = _ at hi
    exact hi.symm
  have htensor :
      segreVector (Projectivization.mk ℂ v hv).rep (Projectivization.mk ℂ w hw).rep =
        ((a : ℂ) * (b : ℂ)) • segreVector v w := by
    funext k
    simp only [segreVector, Pi.smul_apply, smul_eq_mul]
    rw [hrepA, hrepB]
    ring
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  exact ⟨(a : ℂ) * (b : ℂ), htensor.symm⟩
theorem segrePoint_injective {n m : ℕ} :
    Function.Injective (fun pq : ProjectivePoint n × ProjectivePoint m =>
      segrePoint pq.1 pq.2) := by
  intro pq pq' h
  obtain ⟨p, q⟩ := pq
  obtain ⟨p', q'⟩ := pq'
  change segrePoint p q = segrePoint p' q' at h
  change Projectivization.mk ℂ (segreVector p.rep q.rep) _ = _ at h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ
    (segreVector p.rep q.rep) (segreVector p'.rep q'.rep)
    (segreVector_ne_zero _ _ p.rep_nonzero q.rep_nonzero)
    (segreVector_ne_zero _ _ p'.rep_nonzero q'.rep_nonzero)).mp h
  have hp : ∃ i, p.rep i ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply p.rep_nonzero
    funext i
    exact hn i
  have hq : ∃ j, q.rep j ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply q.rep_nonzero
    funext j
    exact hn j
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  have hcoord (k : Fin n) (l : Fin m) :
      a * (p'.rep k * q'.rep l) = p.rep k * q.rep l := by
    have h := congrFun ha (finProdFinEquiv (k, l))
    simpa [Pi.smul_apply, smul_eq_mul, segreVector] using h
  have hnonzero : a * (p'.rep i * q'.rep j) ≠ 0 := by
    rw [hcoord i j]
    exact mul_ne_zero hi hj
  have ha0 : a ≠ 0 := by
    intro hz
    apply hnonzero
    simp [hz]
  have hpi' : p'.rep i ≠ 0 := by
    intro hz
    apply hnonzero
    simp [hz]
  have hqj' : q'.rep j ≠ 0 := by
    intro hz
    apply hnonzero
    simp [hz]
  have hden : a * q'.rep j ≠ 0 := mul_ne_zero ha0 hqj'
  let c : ℂ := q.rep j / (a * q'.rep j)
  have hc : ∀ k, p'.rep k = c * p.rep k := by
    intro k
    dsimp [c]
    field_simp [hden]
    linear_combination hcoord k j
  have hcne : c ≠ 0 := by
    dsimp [c]
    exact div_ne_zero hj hden
  have hden' : a * p'.rep i ≠ 0 := mul_ne_zero ha0 hpi'
  let d : ℂ := p.rep i / (a * p'.rep i)
  have hd : ∀ l, q'.rep l = d * q.rep l := by
    intro l
    dsimp [d]
    field_simp [hden']
    linear_combination hcoord i l
  have hdne : d ≠ 0 := by
    dsimp [d]
    exact div_ne_zero hi hden'
  have hpEq : p = p' := by
    have hscalar : (c⁻¹ : ℂ) • p'.rep = p.rep := by
      funext k
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hc k]
      simp [smul_eq_mul, mul_assoc, hcne]
    have hmk : Projectivization.mk ℂ p.rep p.rep_nonzero =
        Projectivization.mk ℂ p'.rep p'.rep_nonzero :=
      (Projectivization.mk_eq_mk_iff' ℂ p.rep p'.rep
        p.rep_nonzero p'.rep_nonzero).2 ⟨c⁻¹, hscalar⟩
    calc
      p = Projectivization.mk ℂ p.rep p.rep_nonzero := p.mk_rep.symm
      _ = Projectivization.mk ℂ p'.rep p'.rep_nonzero := hmk
      _ = p' := p'.mk_rep
  have hqEq : q = q' := by
    have hscalar : (d⁻¹ : ℂ) • q'.rep = q.rep := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hd l]
      simp [smul_eq_mul, mul_assoc, hdne]
    have hmk : Projectivization.mk ℂ q.rep q.rep_nonzero =
        Projectivization.mk ℂ q'.rep q'.rep_nonzero :=
      (Projectivization.mk_eq_mk_iff' ℂ q.rep q'.rep
        q.rep_nonzero q'.rep_nonzero).2 ⟨d⁻¹, hscalar⟩
    calc
      q = Projectivization.mk ℂ q.rep q.rep_nonzero := q.mk_rep.symm
      _ = Projectivization.mk ℂ q'.rep q'.rep_nonzero := hmk
      _ = q' := q'.mk_rep
  exact Prod.ext hpEq hqEq
theorem fixedSegreLinear_injective {n m o : ℕ}
    (p : ProjectivePoint n) (q : ProjectivePoint m) :
    Function.Injective (fixedSegreLinear (o := o) p q) := by
  have hp : ∃ i, p.rep i ≠ 0 := by
    by_contra h
    push_neg at h
    apply p.rep_nonzero
    funext i
    exact h i
  have hq : ∃ j, q.rep j ≠ 0 := by
    by_contra h
    push_neg at h
    apply q.rep_nonzero
    funext j
    exact h j
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  intro x y hxy
  funext k
  have hcoord := congrFun hxy (finProdFinEquiv (finProdFinEquiv (i, j), k))
  apply mul_left_cancel₀ (mul_ne_zero hi hj)
  simpa [fixedSegreLinear, segreVector] using hcoord
theorem fixedSegreLinear_projective {n m o : ℕ}
    (p : ProjectivePoint n) (q : ProjectivePoint m) (x : ProjectivePoint o)
    (hx : fixedSegreLinear p q x.rep ≠ 0) :
    TrackA.projectiveMap (fixedSegreLinear p q) x hx = segrePoint (segrePoint p q) x := by
  have hinner : segrePoint p q =
      Projectivization.mk ℂ (segreVector p.rep q.rep)
        (segreVector_ne_zero p.rep q.rep p.rep_nonzero q.rep_nonzero) := by
    calc
      segrePoint p q = segrePoint (Projectivization.mk ℂ p.rep p.rep_nonzero)
          (Projectivization.mk ℂ q.rep q.rep_nonzero) := by
            calc
              segrePoint p q =
                  segrePoint (Projectivization.mk ℂ p.rep p.rep_nonzero) q :=
                    congrArg (fun r => segrePoint r q) p.mk_rep.symm
              _ = _ := congrArg
                (fun r => segrePoint (Projectivization.mk ℂ p.rep p.rep_nonzero) r)
                q.mk_rep.symm
      _ = _ := segrePoint_mk p.rep q.rep p.rep_nonzero q.rep_nonzero
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
    (segreVector p.rep q.rep) (segreVector_ne_zero p.rep q.rep p.rep_nonzero q.rep_nonzero)
  have hrep : (segrePoint p q).rep = (a : ℂ) • segreVector p.rep q.rep := by
    have h := congrArg Projectivization.rep hinner
    calc
      (segrePoint p q).rep =
          (Projectivization.mk ℂ (segreVector p.rep q.rep)
            (segreVector_ne_zero p.rep q.rep p.rep_nonzero q.rep_nonzero)).rep := h
      _ = (a : ℂ) • segreVector p.rep q.rep := ha.symm
  have hvec : segreVector (segrePoint p q).rep x.rep =
      (a : ℂ) • fixedSegreLinear p q x.rep := by
    funext k
    simp [segreVector, fixedSegreLinear, hrep, smul_eq_mul, mul_assoc]
  change Projectivization.mk ℂ (fixedSegreLinear p q x.rep) hx =
    Projectivization.mk ℂ (segreVector (segrePoint p q).rep x.rep)
      (segreVector_ne_zero _ _ (segrePoint p q).rep_nonzero x.rep_nonzero)
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ hx _).2
  refine ⟨a⁻¹, ?_⟩
  rw [hvec]
  simp [smul_smul]
theorem fixedSegreLinear_mk_mem {n m o : ℕ} (p : ProjectivePoint n) (q : ProjectivePoint m)
    (x : Point o) (hx : x ≠ 0) (W : ProjectiveVariety ((n * m) * o)) :
    segrePoint (segrePoint p q) (Projectivization.mk ℂ x hx) ∈ W.points ↔
      fixedSegreLinear p q x ∈ W.affineCone.points := by
  have hLx : fixedSegreLinear p q x ≠ 0 := by
    intro hzero
    apply hx
    exact (fixedSegreLinear_injective p q) (by simpa using hzero)
  have hLrep : fixedSegreLinear p q (Projectivization.mk ℂ x hx).rep ≠ 0 := by
    intro hzero
    exact (Projectivization.mk ℂ x hx).rep_nonzero
      ((fixedSegreLinear_injective p q) (by simpa using hzero))
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  have hlin : fixedSegreLinear p q ((Projectivization.mk ℂ x hx).rep) =
      (a : ℂ) • fixedSegreLinear p q x := by
    rw [← ha]
    exact (fixedSegreLinear p q).map_smul a x
  have hmap : TrackA.projectiveMap (fixedSegreLinear p q)
      (Projectivization.mk ℂ x hx) hLrep =
      Projectivization.mk ℂ (fixedSegreLinear p q x) hLx := by
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ hLrep hLx).2
    exact ⟨a, hlin.symm⟩
  rw [← fixedSegreLinear_projective p q (Projectivization.mk ℂ x hx) hLrep]
  rw [hmap]
  exact ProjectiveVariety.mem_points_mk_iff W (fixedSegreLinear p q x) hLx
private theorem pairClosure_minor {n m : ℕ}
    (T : Set (ProjectivePoint n × ProjectivePoint m)) (v : Point (n * m))
    (hv : v ≠ 0) (hb : Projectivization.mk ℂ v hv ∈ pairClosure T)
    (i k : Fin n) (j l : Fin m) :
    v (finProdFinEquiv (i, j)) * v (finProdFinEquiv (k, l)) =
      v (finProdFinEquiv (i, l)) * v (finProdFinEquiv (k, j)) := by
  let S : Set (ProjectivePoint (n * m)) :=
    {w | ∃ p q, (p, q) ∈ T ∧ segrePoint p q = w}
  let f : Poly (n * m) :=
    MvPolynomial.X (finProdFinEquiv (i, j)) * MvPolynomial.X (finProdFinEquiv (k, l)) -
      MvPolynomial.X (finProdFinEquiv (i, l)) * MvPolynomial.X (finProdFinEquiv (k, j))
  have hf : f ∈ (pairClosure T).ideal := by
    change f ∈ ProjectiveVariety.vanishingIdeal S
    rw [ProjectiveVariety.vanishingIdeal]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro z hz
    obtain ⟨hz0, hzS⟩ := hz
    change ∃ p q, (p, q) ∈ T ∧ segrePoint p q = Projectivization.mk ℂ z hz0 at hzS
    obtain ⟨p, q, hT, hseg⟩ := hzS
    have hsp : segrePoint p q =
        Projectivization.mk ℂ (segreVector p.rep q.rep)
          (segreVector_ne_zero p.rep q.rep p.rep_nonzero q.rep_nonzero) := by
      calc
        segrePoint p q = segrePoint (Projectivization.mk ℂ p.rep p.rep_nonzero)
            (Projectivization.mk ℂ q.rep q.rep_nonzero) := by
              calc
                segrePoint p q =
                    segrePoint (Projectivization.mk ℂ p.rep p.rep_nonzero) q :=
                      congrArg (fun r => segrePoint r q) p.mk_rep.symm
                _ = _ := congrArg
                  (fun r => segrePoint (Projectivization.mk ℂ p.rep p.rep_nonzero) r)
                  q.mk_rep.symm
        _ = _ := segrePoint_mk p.rep q.rep p.rep_nonzero q.rep_nonzero
    have hproj : Projectivization.mk ℂ z hz0 =
        Projectivization.mk ℂ (segreVector p.rep q.rep)
          (segreVector_ne_zero p.rep q.rep p.rep_nonzero q.rep_nonzero) :=
      hseg.symm.trans hsp
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ z (segreVector p.rep q.rep)
      hz0 (segreVector_ne_zero p.rep q.rep p.rep_nonzero q.rep_nonzero)).mp hproj
    have hEval : MvPolynomial.aeval z f = 0 := by
      rw [MvPolynomial.aeval_eq_eval, ← ha]
      simp [f, Pi.smul_apply, smul_eq_mul, segreVector]
      ring
    simpa [f, MvPolynomial.aeval_eq_eval] using hEval
  have hval := hb v hv rfl f hf
  have hsub : v (finProdFinEquiv (i, j)) * v (finProdFinEquiv (k, l)) -
      v (finProdFinEquiv (i, l)) * v (finProdFinEquiv (k, j)) = 0 := by
    simpa [f, MvPolynomial.aeval_eq_eval] using hval
  exact sub_eq_zero.mp hsub
theorem pairClosure_pivot_reconstruction {n m : ℕ}
    (T : Set (ProjectivePoint n × ProjectivePoint m)) (v : Point (n * m))
    (hv : v ≠ 0) (hb : Projectivization.mk ℂ v hv ∈ pairClosure T) (i : Fin n) (j : Fin m)
    (hij : v (finProdFinEquiv (i, j)) ≠ 0) :
    ∃ (hd : segreColumn j v ≠ 0) (hp : segreRow i v ≠ 0),
      segrePoint (Projectivization.mk ℂ (segreColumn j v) hd)
        (Projectivization.mk ℂ (segreRow i v) hp) = Projectivization.mk ℂ v hv := by
  have hd : segreColumn j v ≠ 0 := by
    intro hzero
    apply hij
    have h := congrFun hzero i
    simpa [segreColumn] using h
  have hp : segreRow i v ≠ 0 := by
    intro hzero
    apply hij
    have h := congrFun hzero j
    simpa [segreRow] using h
  have hvec : segreVector (segreColumn j v) (segreRow i v) =
      v (finProdFinEquiv (i, j)) • v := by
    funext r
    let kl := finProdFinEquiv.symm r
    have hidx : finProdFinEquiv (kl.1, kl.2) = r := by
      simpa [kl] using finProdFinEquiv.apply_symm_apply r
    have h := pairClosure_minor T v hv hb i kl.1 j kl.2
    rw [← hidx]
    simpa [segreVector, segreColumn, segreRow, kl, Pi.smul_apply,
      smul_eq_mul, mul_comm] using h.symm
  have hmk : Projectivization.mk ℂ (segreVector (segreColumn j v) (segreRow i v))
      (segreVector_ne_zero _ _ hd hp) = Projectivization.mk ℂ v hv := by
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    exact ⟨v (finProdFinEquiv (i, j)), hvec.symm⟩
  refine ⟨hd, hp, ?_⟩
  exact (segrePoint_mk _ _ hd hp).trans hmk
theorem pairClosure_zero_pivot {n m : ℕ}
    (T : Set (ProjectivePoint n × ProjectivePoint m)) (v : Point (n * m))
    (hv : v ≠ 0) (hb : Projectivization.mk ℂ v hv ∈ pairClosure T)
    (i : Fin n) (j : Fin m) (hij : v (finProdFinEquiv (i, j)) = 0) :
    segreColumn j v = 0 ∨ segreRow i v = 0 := by
  by_cases hcol : segreColumn j v = 0
  · exact Or.inl hcol
  · right
    have hk : ∃ k, segreColumn j v k ≠ 0 := by
      by_contra h
      push_neg at h
      apply hcol
      funext k
      exact h k
    obtain ⟨k, hk⟩ := hk
    have hk' : v (finProdFinEquiv (k, j)) ≠ 0 := by
      simpa [segreColumn] using hk
    funext l
    have hminor := pairClosure_minor T v hv hb i k j l
    have hzero : v (finProdFinEquiv (i, l)) * v (finProdFinEquiv (k, j)) = 0 := by
      rw [← hminor, hij]
      simp
    exact (mul_eq_zero.mp hzero).resolve_right hk'
theorem closedPairs_resolution {e : ℕ}
    (T : Set (ProjectivePoint e × ProjectivePoint (e + e)))
    (hT : T ⊆ resolutionPairs e) : closedPairs T ⊆ resolutionPairs e := by
  intro w hw
  rcases w with ⟨d, q⟩
  change segrePoint d q ∈ pairClosure T at hw
  let v := segreVector d.rep q.rep
  have hv : v ≠ 0 := segreVector_ne_zero _ _ d.rep_nonzero q.rep_nonzero
  have hmk : segrePoint d q = Projectivization.mk ℂ v hv := by
    calc
      segrePoint d q = segrePoint (Projectivization.mk ℂ d.rep d.rep_nonzero) q :=
        congrArg (fun x => segrePoint x q) d.mk_rep.symm
      _ = segrePoint (Projectivization.mk ℂ d.rep d.rep_nonzero)
          (Projectivization.mk ℂ q.rep q.rep_nonzero) :=
        congrArg (fun x => segrePoint (Projectivization.mk ℂ d.rep d.rep_nonzero) x)
          q.mk_rep.symm
      _ = Projectivization.mk ℂ v hv := segrePoint_mk d.rep q.rep d.rep_nonzero q.rep_nonzero
  have hvpoint : Projectivization.mk ℂ v hv ∈ pairClosure T := by
    rw [← hmk]
    exact hw
  have hcone : v ∈ (pairClosure T).affineCone.points :=
    (ProjectiveVariety.mem_points_mk_iff (pairClosure T) v hv).mp hvpoint
  have hminor (i k : Fin e) :
      d.rep i * firstPoint q.rep k = d.rep k * firstPoint q.rep i := by
    let f : Poly (e * (e + e)) :=
      MvPolynomial.X (finProdFinEquiv (i, Fin.castAdd e k)) -
        MvPolynomial.X (finProdFinEquiv (k, Fin.castAdd e i))
    have hf : f ∈ (pairClosure T).ideal := by
      let S : Set (ProjectivePoint (e * (e + e))) :=
        {z | ∃ p r, (p, r) ∈ T ∧ segrePoint p r = z}
      change f ∈ ProjectiveVariety.vanishingIdeal S
      rw [ProjectiveVariety.vanishingIdeal]
      apply MvPolynomial.mem_vanishingIdeal_iff.mpr
      rintro z ⟨hz0, hzS⟩
      obtain ⟨p, r, hpr, hseg⟩ := hzS
      obtain ⟨t, hfirst, _⟩ := hT hpr
      have hfirst_coord (j : Fin e) :
          r.rep (Fin.castAdd e j) = t * p.rep j := by
        have h := congrFun hfirst j
        simpa [firstPoint, Pi.smul_apply, smul_eq_mul] using h
      have hsp : segrePoint p r =
          Projectivization.mk ℂ (segreVector p.rep r.rep)
            (segreVector_ne_zero _ _ p.rep_nonzero r.rep_nonzero) :=
        by
          calc
            segrePoint p r = segrePoint (Projectivization.mk ℂ p.rep p.rep_nonzero) r :=
              congrArg (fun x => segrePoint x r) p.mk_rep.symm
            _ = segrePoint (Projectivization.mk ℂ p.rep p.rep_nonzero)
                (Projectivization.mk ℂ r.rep r.rep_nonzero) :=
              congrArg (fun x => segrePoint (Projectivization.mk ℂ p.rep p.rep_nonzero) x)
                r.mk_rep.symm
            _ = _ := segrePoint_mk p.rep r.rep p.rep_nonzero r.rep_nonzero
      have hproj : Projectivization.mk ℂ z hz0 =
          Projectivization.mk ℂ (segreVector p.rep r.rep)
            (segreVector_ne_zero _ _ p.rep_nonzero r.rep_nonzero) :=
        hseg.symm.trans hsp
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ z
        (segreVector p.rep r.rep) hz0
        (segreVector_ne_zero _ _ p.rep_nonzero r.rep_nonzero)).mp hproj
      have hEval : MvPolynomial.aeval z f = 0 := by
        rw [MvPolynomial.aeval_eq_eval, ← ha]
        simp [f, segreVector, hfirst_coord, Pi.smul_apply, smul_eq_mul]
        ring
      simpa [MvPolynomial.aeval_eq_eval] using hEval
    have hzero := (MvPolynomial.mem_zeroLocus_iff.mp hcone) f hf
    have hsub : d.rep i * firstPoint q.rep k - d.rep k * firstPoint q.rep i = 0 := by
      simpa [f, MvPolynomial.aeval_eq_eval, v, segreVector, firstPoint] using hzero
    exact sub_eq_zero.mp hsub
  have hcontract : covectorOfPoint (secondPoint q.rep) d.rep = 0 := by
    let f : Poly (e * (e + e)) :=
      Finset.univ.sum fun i : Fin e =>
        MvPolynomial.X (finProdFinEquiv (i, Fin.natAdd e i))
    have hf : f ∈ (pairClosure T).ideal := by
      let S : Set (ProjectivePoint (e * (e + e))) :=
        {z | ∃ p r, (p, r) ∈ T ∧ segrePoint p r = z}
      change f ∈ ProjectiveVariety.vanishingIdeal S
      rw [ProjectiveVariety.vanishingIdeal]
      apply MvPolynomial.mem_vanishingIdeal_iff.mpr
      rintro z ⟨hz0, hzS⟩
      obtain ⟨p, r, hpr, hseg⟩ := hzS
      obtain ⟨_, _, hcov⟩ := hT hpr
      have hcov_eval : covectorOfPoint (secondPoint r.rep) p.rep =
          Finset.univ.sum fun i : Fin e => secondPoint r.rep i * p.rep i := by
        simp only [covectorOfPoint, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
      have hsp : segrePoint p r =
          Projectivization.mk ℂ (segreVector p.rep r.rep)
            (segreVector_ne_zero _ _ p.rep_nonzero r.rep_nonzero) :=
        by
          calc
            segrePoint p r = segrePoint (Projectivization.mk ℂ p.rep p.rep_nonzero) r :=
              congrArg (fun x => segrePoint x r) p.mk_rep.symm
            _ = segrePoint (Projectivization.mk ℂ p.rep p.rep_nonzero)
                (Projectivization.mk ℂ r.rep r.rep_nonzero) :=
              congrArg (fun x => segrePoint (Projectivization.mk ℂ p.rep p.rep_nonzero) x)
                r.mk_rep.symm
            _ = _ := segrePoint_mk p.rep r.rep p.rep_nonzero r.rep_nonzero
      have hproj : Projectivization.mk ℂ z hz0 =
          Projectivization.mk ℂ (segreVector p.rep r.rep)
            (segreVector_ne_zero _ _ p.rep_nonzero r.rep_nonzero) :=
        hseg.symm.trans hsp
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ z
        (segreVector p.rep r.rep) hz0
        (segreVector_ne_zero _ _ p.rep_nonzero r.rep_nonzero)).mp hproj
      have hEval : MvPolynomial.aeval z f = 0 := by
        rw [MvPolynomial.aeval_eq_eval, ← ha]
        calc
          MvPolynomial.eval ((a : ℂ) • segreVector p.rep r.rep) f =
              (a : ℂ) * covectorOfPoint (secondPoint r.rep) p.rep := by
            rw [hcov_eval]
            simp [f, segreVector, secondPoint, Pi.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = 0 := by rw [hcov]; simp
      simpa [MvPolynomial.aeval_eq_eval] using hEval
    have hzero := (MvPolynomial.mem_zeroLocus_iff.mp hcone) f hf
    have hsum :
        (Finset.univ.sum fun i : Fin e =>
          d.rep i * secondPoint q.rep i) = 0 := by
      simpa [f, MvPolynomial.aeval_eq_eval, v, segreVector, secondPoint] using hzero
    have heval : covectorOfPoint (secondPoint q.rep) d.rep =
        Finset.univ.sum fun i : Fin e => secondPoint q.rep i * d.rep i := by
      simp only [covectorOfPoint, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
    rw [heval]
    calc
      (Finset.univ.sum fun i : Fin e => secondPoint q.rep i * d.rep i) =
          Finset.univ.sum fun i : Fin e => d.rep i * secondPoint q.rep i := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 0 := hsum
  have hdi : ∃ i : Fin e, d.rep i ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply d.rep_nonzero
    funext i
    exact hn i
  obtain ⟨i, hi⟩ := hdi
  let t : ℂ := firstPoint q.rep i / d.rep i
  have hfirst : firstPoint q.rep = t • d.rep := by
    funext k
    have hcoord := hminor i k
    dsimp [t]
    change firstPoint q.rep k =
      (firstPoint q.rep i / d.rep i) * d.rep k
    field_simp [hi]
    linear_combination hcoord
  exact ⟨t, hfirst, hcontract⟩
theorem projective_linear_closure {n m : ℕ} (φ : Point n →ₗ[ℂ] Point m)
    (hφ : Function.Injective φ) (T : Set (ProjectivePoint n)) (W : ProjectiveVariety m)
    (hT : ∀ p ∈ T, ∀ hp : φ p.rep ≠ 0, TrackA.projectiveMap φ p hp ∈ W.points) :
    ∀ p ∈ (ProjectiveVariety.closure T).points, ∀ hp : φ p.rep ≠ 0,
      TrackA.projectiveMap φ p hp ∈ W.points := by
  intro p hp hpφ
  apply (ProjectiveVariety.mem_points_mk_iff W (φ p.rep) hpφ).2
  intro f hf
  have hpull : linearPullback φ f ∈ (ProjectiveVariety.closure T).ideal := by
    change linearPullback φ f ∈ ProjectiveVariety.vanishingIdeal T
    rw [ProjectiveVariety.vanishingIdeal]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    rintro z ⟨hz0, hzT⟩
    have hφz : φ z ≠ 0 := by
      intro hzero
      apply hz0
      exact hφ (by simpa using hzero)
    let q : ProjectivePoint n := Projectivization.mk ℂ z hz0
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz0
    have hφq : φ q.rep ≠ 0 := by
      intro hzero
      apply q.rep_nonzero
      exact hφ (by simpa using hzero)
    have hWq : TrackA.projectiveMap φ q hφq ∈ W.points := hT q hzT hφq
    have hrep : q.rep = (a : ℂ) • z := by
      simpa only [Units.smul_def] using ha.symm
    have hφrep : φ q.rep = (a : ℂ) • φ z := by
      calc
        φ q.rep = φ ((a : ℂ) • z) := by rw [hrep]
        _ = (a : ℂ) • φ z := φ.map_smul (a : ℂ) z
    have hmap : TrackA.projectiveMap φ q hφq =
        Projectivization.mk ℂ (φ z) hφz := by
      change Projectivization.mk ℂ (φ q.rep) hφq = _
      apply (Projectivization.mk_eq_mk_iff' ℂ (φ q.rep) (φ z) hφq hφz).2
      exact ⟨a, hφrep.symm⟩
    have hWz : Projectivization.mk ℂ (φ z) hφz ∈ W.points := by
      rw [← hmap]
      exact hWq
    have hcone : φ z ∈ W.affineCone.points :=
      (ProjectiveVariety.mem_points_mk_iff W (φ z) hφz).mp hWz
    have hevalPullback : MvPolynomial.aeval z (linearPullback φ f) =
        MvPolynomial.aeval (φ z) f := by
      have hcoord (j : Fin m) :
          MvPolynomial.aeval z (linearCoordinate φ j) = φ z j := by
        have h := AffineProjection.eval_pullback
          (⟨φ, (0 : Point m)⟩ : AffineProjection n m) z (MvPolynomial.X j)
        simpa [AffineProjection.pullback, AffineProjection.apply,
          MvPolynomial.aeval_eq_eval] using h
      change MvPolynomial.aeval z (MvPolynomial.aeval (linearCoordinate φ) f) = _
      rw [MvPolynomial.comp_aeval_apply]
      apply congrArg (fun u : Point m => MvPolynomial.aeval u f)
      funext j
      exact hcoord j
    rw [hevalPullback]
    exact (MvPolynomial.mem_zeroLocus_iff.mp hcone) f hf
  have hvanish := MvPolynomial.mem_zeroLocus_iff.mp
    (hp p.rep p.rep_nonzero p.mk_rep) (linearPullback φ f) hpull
  have heval : MvPolynomial.aeval p.rep (linearPullback φ f) =
      MvPolynomial.aeval (φ p.rep) f := by
    have hcoord (j : Fin m) :
        MvPolynomial.aeval p.rep (linearCoordinate φ j) = φ p.rep j := by
      have h := AffineProjection.eval_pullback
        (⟨φ, (0 : Point m)⟩ : AffineProjection n m) p.rep (MvPolynomial.X j)
      simpa [AffineProjection.pullback, AffineProjection.apply,
        MvPolynomial.aeval_eq_eval] using h
    change MvPolynomial.aeval p.rep (MvPolynomial.aeval (linearCoordinate φ) f) = _
    rw [MvPolynomial.comp_aeval_apply]
    apply congrArg (fun u : Point m => MvPolynomial.aeval u f)
    funext j
    exact hcoord j
  rw [← heval]
  exact hvanish
theorem eval_threeLinearSegrePullback {b n m o : ℕ}
    (A : Point b →ₗ[ℂ] Point n) (B : Point b →ₗ[ℂ] Point m)
    (C : Point b →ₗ[ℂ] Point o) (v : Point b) (f : Poly ((n * m) * o)) :
    MvPolynomial.aeval v (threeLinearSegrePullback A B C f) =
      MvPolynomial.aeval (segreVector (segreVector (A v) (B v)) (C v)) f := by
  have hA (j : Fin n) : MvPolynomial.eval v (linearCoordinate A j) = A v j := by
    have h := AffineProjection.eval_pullback
      (⟨A, 0⟩ : AffineProjection b n) v (MvPolynomial.X j)
    simpa [AffineProjection.pullback, AffineProjection.apply,
      MvPolynomial.aeval_eq_eval] using h
  have hB (j : Fin m) : MvPolynomial.eval v (linearCoordinate B j) = B v j := by
    have h := AffineProjection.eval_pullback
      (⟨B, 0⟩ : AffineProjection b m) v (MvPolynomial.X j)
    simpa [AffineProjection.pullback, AffineProjection.apply,
      MvPolynomial.aeval_eq_eval] using h
  have hC (j : Fin o) : MvPolynomial.eval v (linearCoordinate C j) = C v j := by
    have h := AffineProjection.eval_pullback
      (⟨C, 0⟩ : AffineProjection b o) v (MvPolynomial.X j)
    simpa [AffineProjection.pullback, AffineProjection.apply,
      MvPolynomial.aeval_eq_eval] using h
  change MvPolynomial.aeval v (MvPolynomial.aeval (fun k =>
    let ij := finProdFinEquiv.symm (finProdFinEquiv.symm k).1
    linearCoordinate A ij.1 * linearCoordinate B ij.2 *
      linearCoordinate C (finProdFinEquiv.symm k).2) f) = _
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun u : Point ((n * m) * o) => MvPolynomial.aeval u f)
  funext k
  simp [segreVector, hA, hB, hC]
end
end DistinctDistances.TrackB
end
