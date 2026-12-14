import Mathlib
import Conjectures.Erdos.P1083.Part028
import Conjectures.Erdos.P1083.Part033
import Conjectures.Erdos.P1083.Part034

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackA.RegularityAlgebraSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem bounded_equation_list {n : ℕ} (F : AffineFamily.Family n) (D : ℕ) :
    ∃ E : List (Poly n),
      (∀ f ∈ E, f ∈ (AffineFamily.locus F).ideal ∧ f.totalDegree ≤ D) ∧
      ∀ f : Poly n, f ∈ (AffineFamily.locus F).ideal → f.totalDegree ≤ D →
        f ∈ Submodule.span ℂ {f | f ∈ E} := by
  let U := OAI.QuarticPowerFree.totalSpace (σ := Fin n) (K := ℂ) D ⊓
    (AffineFamily.locus F).ideal.restrictScalars ℂ
  letI := OAI.QuarticPowerFree.totalSpace_finite (n := n) (K := ℂ) D
  letI : FiniteDimensional ℂ U := FiniteDimensional.of_injective
    (Submodule.inclusion (show U ≤ OAI.QuarticPowerFree.totalSpace D from inf_le_left))
    (Submodule.inclusion_injective _)
  have hspan : Submodule.span ℂ (U : Set (Poly n)) = U := Submodule.span_eq U
  letI : FiniteDimensional ℂ (Submodule.span ℂ (U : Set (Poly n))) := hspan.symm ▸
    (inferInstance : FiniteDimensional ℂ U)
  obtain ⟨s, hs, _, hsp, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ
    (U : Set (Poly n))
  refine ⟨s.toList, ?_, ?_⟩
  · intro f hf
    have hU := hs (by simpa using hf)
    exact ⟨hU.2, OAI.QuarticPowerFree.mem_totalSpace.mp hU.1⟩
  · intro f hf hd
    have hU : f ∈ U := ⟨OAI.QuarticPowerFree.mem_totalSpace.mpr hd, hf⟩
    have he : {f : Poly n | f ∈ s.toList} = (s : Set (Poly n)) := by ext; simp
    rw [he, hsp, hspan]
    exact hU
def derivativeEvaluation {n : ℕ} (x v : Point n) : Poly n →ₗ[ℂ] ℂ :=
  ∑ i : Fin n, v i • ((MvPolynomial.aeval x).toLinearMap.comp
    (MvPolynomial.pderiv i).toLinearMap)
theorem derivativeEvaluation_apply {n : ℕ} (x v : Point n) (f : Poly n) :
    derivativeEvaluation x v f = differential f x v := by
  simp [derivativeEvaluation, differential, mul_comm]
def evaluatedJacobian {n : ℕ} (E : List (Poly n)) (x : Point n) :
    Matrix (Fin E.length) (Fin n) ℂ :=
  fun i j => MvPolynomial.eval x (jacobian E i j)
theorem evaluatedJacobian_kernel {n : ℕ} (F : AffineFamily.Family n)
    (D : ℕ) (E : List (Poly n))
    (hE : ∀ f ∈ E, f ∈ (AffineFamily.locus F).ideal ∧ f.totalDegree ≤ D)
    (hspan : ∀ f : Poly n, f ∈ (AffineFamily.locus F).ideal → f.totalDegree ≤ D →
      f ∈ Submodule.span ℂ {f | f ∈ E}) (x : Point n) :
    LinearMap.ker (evaluatedJacobian E x).mulVecLin = boundedJacobianKernel F D x := by
  ext v
  have hmatrix : v ∈ LinearMap.ker (evaluatedJacobian E x).mulVecLin ↔
      ∀ f ∈ E, differential f x v = 0 := by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
    have hget : (∀ i : Fin E.length, differential (E.get i) x v = 0) ↔
        ∀ f ∈ E, differential f x v = 0 := by
      constructor
      · intro h f hf
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
        exact h i
      · intro h i
        exact h _ (List.get_mem _ _)
    rw [← hget]
    simp [evaluatedJacobian, jacobian, Matrix.mulVec, dotProduct, differential,
      MvPolynomial.aeval_eq_eval]
  rw [hmatrix]
  change (∀ f ∈ E, differential f x v = 0) ↔
    v ∈ ⨅ f : {f : Poly n // f ∈ (AffineFamily.locus F).ideal ∧ f.totalDegree ≤ D},
      LinearMap.ker (differential f.val x)
  rw [Submodule.mem_iInf]
  constructor
  · intro hv f
    rw [LinearMap.mem_ker, ← derivativeEvaluation_apply]
    have hle : Submodule.span ℂ {f : Poly n | f ∈ E} ≤
        LinearMap.ker (derivativeEvaluation x v) := by
      apply Submodule.span_le.mpr
      intro f hf
      change derivativeEvaluation x v f = 0
      rw [derivativeEvaluation_apply]
      exact hv f hf
    exact hle (hspan f.val f.property.1 f.property.2)
  · intro hv f hf
    exact hv ⟨f, hE f hf⟩
theorem matrix_rank_minor {a n q : ℕ} (A : Matrix (Fin a) (Fin n) ℂ)
    (hrank : A.rank = q) :
    ∃ (rows : Fin q ↪ Fin a) (cols : Fin q ↪ Fin n),
      Matrix.det (A.submatrix rows cols) ≠ 0 := by
  obtain ⟨κ, r, hr, hspan, hli⟩ := exists_linearIndependent' ℂ A.row
  letI := Fintype.ofInjective r hr
  have hcard : Fintype.card κ = q := by
    rw [← hrank, Matrix.rank_eq_finrank_span_row, ← hspan,
      finrank_span_eq_card hli]
  let e : Fin q ≃ κ := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let rows : Fin q ↪ Fin a := ⟨r ∘ e, hr.comp e.injective⟩
  let B : Matrix (Fin q) (Fin n) ℂ := A.submatrix rows id
  have hBli : LinearIndependent ℂ B.row := hli.comp e e.injective
  have hB : B.rank = q := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hBli]
    simp
  have htop : Submodule.span ℂ (Set.range B.transpose.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_transpose, hB]
    simp
  obtain ⟨c, hc, hdet⟩ := OAI.QuarticPowerFree.exists_nonsingular_rows_of_span_eq_top
    B.transpose htop
  refine ⟨rows, ⟨c, hc⟩, ?_⟩
  have heq : (fun i j => B.transpose (c i) j) = (A.submatrix rows c).transpose := rfl
  rw [heq, Matrix.det_transpose] at hdet
  exact hdet
theorem generic_rank_detected_by_minor {n : ℕ} (F : AffineFamily.Family n)
    (V : AffineVariety n) (k D : ℕ) (hk : k ≤ n)
    (E : List (Poly n))
    (hE : ∀ f ∈ E, f ∈ (AffineFamily.locus F).ideal ∧ f.totalDegree ≤ D)
    (hspan : ∀ f : Poly n, f ∈ (AffineFamily.locus F).ideal → f.totalDegree ≤ D →
      f ∈ Submodule.span ℂ {f | f ∈ E}) (hrank : GenericJacobianRank F V D k) :
    ∃ m ∈ jacobianMinors E (n-k), m ∉ V.ideal := by
  obtain ⟨g, hg, hgeneric⟩ := hrank
  have hex : ∃ x ∈ V.points, MvPolynomial.eval x g ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hg
    rw [← V.vanishingIdeal_points]
    intro x hx
    simpa [MvPolynomial.aeval_eq_eval] using hn x hx
  obtain ⟨x, hx, hxg⟩ := hex
  have hdim := hgeneric x hx hxg
  let A := evaluatedJacobian E x
  have hA : A.rank = n-k := by
    have he := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
      Module.finrank ℂ (Point n) at he
    rw [evaluatedJacobian_kernel F D E hE hspan x, hdim] at he
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at he
    omega
  obtain ⟨rows, cols, hdet⟩ := matrix_rank_minor A hA
  let m := Matrix.det ((jacobian E).submatrix rows cols)
  have hmeval : MvPolynomial.eval x m ≠ 0 := by
    have he : (MvPolynomial.eval x).mapMatrix ((jacobian E).submatrix rows cols) =
        A.submatrix rows cols := by ext i j; rfl
    change MvPolynomial.eval x ((jacobian E).submatrix rows cols).det ≠ 0
    rw [(MvPolynomial.eval x).map_det, he]
    exact hdet
  refine ⟨m, ⟨rows, cols, rfl⟩, ?_⟩
  intro hm
  apply hmeval
  have hz := (MvPolynomial.mem_zeroLocus_iff.mp hx) m hm
  simpa [MvPolynomial.aeval_eq_eval] using hz
theorem jacobian_minor_totalDegree {n : ℕ} (E : List (Poly n)) (D q : ℕ)
    (hE : ∀ f ∈ E, f.totalDegree ≤ D) (m : Poly n) (hm : m ∈ jacobianMinors E q) :
    m.totalDegree ≤ q*(D-1) := by
  obtain ⟨rows, cols, rfl⟩ := hm
  have h := OAI.QuarticPowerFree.jacobian_minor_degree
    (fun i : Fin q => E.get (rows i)) cols D
    (fun i => hE _ (List.get_mem _ _))
  have he : (jacobian E).submatrix rows cols =
      (fun i j => MvPolynomial.pderiv (cols j) (E.get (rows i)) :
        Matrix (Fin q) (Fin q) (Poly n)) := by ext i j; rfl
  rw [he]
  simpa only [Fintype.card_fin] using h
theorem choose_jacobian_certificate {n : ℕ} (good : AffineFamily.Family n)
    (E : List (Poly n)) (k D : ℕ) (hk : k ≤ n)
    (hE : ∀ f ∈ E, f.totalDegree ≤ D)
    (hwitness : ∀ V ∈ good, ∃ m ∈ jacobianMinors E (n-k), m ∉ V.ideal) :
    ∃ g : Poly n, g.totalDegree ≤ n*D ∧
      g ∈ Submodule.span ℂ (jacobianMinors E (n-k)) ∧ ∀ V ∈ good, g ∉ V.ideal := by
  let U := Submodule.span ℂ (jacobianMinors E (n-k))
  let bad (V : good) : Submodule ℂ U := (V.val.ideal.restrictScalars ℂ).comap U.subtype
  have hbad (V : good) : bad V ≠ ⊤ := by
    obtain ⟨m, hm, hnot⟩ := hwitness V.val V.property
    let mU : U := ⟨m, Submodule.subset_span hm⟩
    intro he
    have hmem : mU ∈ bad V := he.symm ▸ Submodule.mem_top
    exact hnot hmem
  obtain ⟨g, hg⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  have hle : U ≤ OAI.QuarticPowerFree.totalSpace (n*D) := by
    apply Submodule.span_le.mpr
    intro m hm
    apply OAI.QuarticPowerFree.mem_totalSpace.mpr
    exact (jacobian_minor_totalDegree E D (n-k) hE m hm).trans
      (Nat.mul_le_mul (Nat.sub_le n k) (Nat.sub_le D 1))
  exact ⟨g.val, OAI.QuarticPowerFree.mem_totalSpace.mp (hle g.property),
    g.property, fun V hV => hg ⟨V, hV⟩⟩
theorem nonzero_certificate_detects_minor {n : ℕ} (E : List (Poly n)) (q : ℕ)
    (g : Poly n) (hg : g ∈ Submodule.span ℂ (jacobianMinors E q))
    (x : Point n) (hxg : MvPolynomial.eval x g ≠ 0) :
    ∃ m ∈ jacobianMinors E q, MvPolynomial.eval x m ≠ 0 := by
  by_contra hn
  push Not at hn
  have hle : Submodule.span ℂ (jacobianMinors E q) ≤
      LinearMap.ker (MvPolynomial.aeval x).toLinearMap := by
    apply Submodule.span_le.mpr
    intro m hm
    change MvPolynomial.aeval x m = 0
    simpa [MvPolynomial.aeval_eq_eval] using hn m hm
  apply hxg
  simpa [LinearMap.mem_ker, MvPolynomial.aeval_eq_eval] using hle hg
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.CompressionDescent
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical Pointwise
theorem compression_span_range_pow {R ι : Type*} [CommSemiring R]
    (f : ι → R) (r : ℕ) :
    (Ideal.span (Set.range f))^r =
      Ideal.span (Set.range (fun a : Fin r → ι => ∏ i, f (a i))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, Ideal.span_mul_span]
    congr 1
    ext x
    constructor
    · rintro ⟨u, ⟨a, rfl⟩, v, ⟨b, rfl⟩, rfl⟩
      refine ⟨Fin.cons b a, ?_⟩
      simp [Fin.prod_univ_succ, mul_comm]
    · rintro ⟨a, rfl⟩
      refine ⟨∏ i : Fin r, f (a i.succ), ⟨fun i => a i.succ, rfl⟩,
        f (a 0), ⟨a 0, rfl⟩, ?_⟩
      simp [Fin.prod_univ_succ, mul_comm]
theorem compression_pointIdeal_eq {n : ℕ} {F : Type*} [Field F] (z : FieldPoint n F) :
    pointIdealOver z = OAI.PiExponent.WeightedBezout.pointIdeal z := by
  ext f
  rw [pointIdealOver, MvPolynomial.mem_vanishingIdeal_singleton_iff]
  rfl
theorem compression_order_witness {n : ℕ} {F : Type*} [Field F]
    (f : FieldPoly n F) (z : FieldPoint n F) (r : ℕ) (horder : OrderAtLeast f z r) :
    ∃ a : (Fin r → Fin n) → FieldPoly n F,
      f = ∑ e, a e * ∏ i, (MvPolynomial.X (e i) - MvPolynomial.C (z (e i))) := by
  have h : f ∈ Ideal.span (Set.range
      (fun e : Fin r → Fin n => ∏ i, (MvPolynomial.X (e i) - MvPolynomial.C (z (e i))))) := by
    simpa only [OrderAtLeast, compression_pointIdeal_eq,
      OAI.PiExponent.WeightedBezout.pointIdeal_eq_span, compression_span_range_pow] using horder
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  exact ⟨a, ha.symm⟩
theorem compression_lift_polynomial {n : ℕ} (R : Subalgebra ℤ ℂ) (f : Poly n)
    (hf : ∀ c ∈ f.coeffs, c ∈ R) :
    ∃ fR : MvPolynomial (Fin n) R, MvPolynomial.map R.val.toRingHom fR = f := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  exact ⟨⟨c, hf c hc⟩, rfl⟩
theorem compression_eval_lift {n : ℕ} (R : Subalgebra ℤ ℂ)
    (fR : MvPolynomial (Fin n) R) (f : Poly n)
    (hf : MvPolynomial.map R.val.toRingHom fR = f)
    (zR : Fin n → R) (z : Point n) (hz : ∀ j, (zR j : ℂ) = z j) :
    (MvPolynomial.eval zR fR : ℂ) = MvPolynomial.eval z f := by
  change R.val.toRingHom (MvPolynomial.eval zR fR) = _
  rw [MvPolynomial.map_eval, hf]
  have he : R.val.toRingHom ∘ zR = z := funext hz
  rw [he]
theorem compression_finite_data {n : ℕ} (S : Finset (Point n)) (x : Point n)
    (f : Poly n) (r q : ℕ) (weights : S → ℂ)
    (horder : ∀ z ∈ S, OrderAtLeast f z r) (hx : MvPolynomial.eval x f ≠ 0)
    (hmoments : ∀ a : Fin n →₀ ℕ, a.degree ≤ q →
      MvPolynomial.eval x (MvPolynomial.monomial a 1) =
        ∑ z : S, weights z * MvPolynomial.eval z.val (MvPolynomial.monomial a 1)) :
    ∃ R : Subalgebra ℤ ℂ, R.FG ∧
      ∃ (fR : MvPolynomial (Fin n) R) (xR : Fin n → R)
        (zR : S → Fin n → R) (weightsR : S → R) (inv : R),
        MvPolynomial.map R.val.toRingHom fR = f ∧
        (∀ j, (xR j : ℂ) = x j) ∧ (∀ z j, (zR z j : ℂ) = z.val j) ∧
        (MvPolynomial.eval xR fR) * inv = 1 ∧
        (∀ z, fR ∈ (Ideal.span (Set.range (fun j =>
          MvPolynomial.X j - MvPolynomial.C (zR z j))))^r) ∧
        (∀ a : Fin n →₀ ℕ, a.degree ≤ q →
          MvPolynomial.eval xR (MvPolynomial.monomial a 1) =
            ∑ z : S, weightsR z * MvPolynomial.eval (zR z) (MvPolynomial.monomial a 1)) := by
  choose w hw using (fun z : S => compression_order_witness f z.val r (horder z.val z.property))
  let coords : Finset ℂ := (Finset.univ : Finset (Fin n)).image x
  let points : Finset ℂ := (Finset.univ : Finset S).biUnion
    (fun z => (Finset.univ : Finset (Fin n)).image z.val)
  let moments : Finset ℂ := (Finset.univ : Finset S).image weights
  let witnesses : Finset ℂ := (Finset.univ : Finset S).biUnion
    (fun z => (Finset.univ : Finset (Fin r → Fin n)).biUnion (fun e => (w z e).coeffs))
  let T : Finset ℂ := f.coeffs ∪ coords ∪ points ∪ moments ∪ witnesses ∪
    {(MvPolynomial.eval x f)⁻¹}
  let R : Subalgebra ℤ ℂ := Algebra.adjoin ℤ (T : Set ℂ)
  have hmem {c : ℂ} (hc : c ∈ T) : c ∈ R := Algebra.subset_adjoin hc
  have hfc : ∀ c ∈ f.coeffs, c ∈ R := by
    intro c hc
    apply hmem
    simp only [T, Finset.mem_union]
    tauto
  have hxc : ∀ j, x j ∈ R := by
    intro j
    have hj : x j ∈ coords := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    apply hmem
    simp only [T, Finset.mem_union]
    tauto
  have hzc : ∀ (z : S) j, z.val j ∈ R := by
    intro z j
    have hj : z.val j ∈ points := Finset.mem_biUnion.mpr
      ⟨z, Finset.mem_univ z, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    apply hmem
    simp only [T, Finset.mem_union]
    tauto
  have hmc : ∀ z : S, weights z ∈ R := by
    intro z
    have hz : weights z ∈ moments := Finset.mem_image_of_mem _ (Finset.mem_univ z)
    apply hmem
    simp only [T, Finset.mem_union]
    tauto
  have hwc : ∀ (z : S) e, ∀ c ∈ (w z e).coeffs, c ∈ R := by
    intro z e c hc
    have he : c ∈ witnesses := Finset.mem_biUnion.mpr
      ⟨z, Finset.mem_univ z, Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hc⟩⟩
    apply hmem
    simp only [T, Finset.mem_union]
    tauto
  have hic : (MvPolynomial.eval x f)⁻¹ ∈ R := by
    apply hmem
    simp [T]
  obtain ⟨fR, hfR⟩ := compression_lift_polynomial R f hfc
  choose wR hwR using (fun (z : S) e => compression_lift_polynomial R (w z e) (hwc z e))
  let xR : Fin n → R := fun j => ⟨x j, hxc j⟩
  let zR : S → Fin n → R := fun z j => ⟨z.val j, hzc z j⟩
  let weightsR : S → R := fun z => ⟨weights z, hmc z⟩
  let inv : R := ⟨(MvPolynomial.eval x f)⁻¹, hic⟩
  refine ⟨R, Subalgebra.fg_adjoin_finset T, fR, xR, zR, weightsR, inv,
    hfR, (fun _ => rfl), (fun _ _ => rfl), ?_, ?_, ?_⟩
  · apply Subtype.val_injective
    change R.val.toRingHom (MvPolynomial.eval xR fR * inv) = R.val.toRingHom 1
    have heval : R.val.toRingHom (MvPolynomial.eval xR fR) = MvPolynomial.eval x f :=
      compression_eval_lift R fR f hfR xR x (fun _ => rfl)
    rw [map_mul, map_one, heval]
    exact mul_inv_cancel₀ hx
  · intro z
    have heq : fR = ∑ e, wR z e * ∏ i,
        (MvPolynomial.X (e i) - MvPolynomial.C (zR z (e i))) := by
      apply MvPolynomial.map_injective R.val.toRingHom Subtype.val_injective
      rw [hfR]
      simp only [map_sum, map_mul, map_prod, map_sub, MvPolynomial.map_X,
        MvPolynomial.map_C, hwR]
      exact hw z
    rw [compression_span_range_pow]
    apply Ideal.mem_span_range_iff_exists_fun.mpr
    exact ⟨wR z, heq.symm⟩
  · intro a ha
    apply Subtype.val_injective
    change R.val.toRingHom (MvPolynomial.eval xR (MvPolynomial.monomial a 1)) =
      R.val.toRingHom (∑ z : S, weightsR z *
        MvPolynomial.eval (zR z) (MvPolynomial.monomial a 1))
    simp only [map_sum, map_mul, MvPolynomial.map_eval, MvPolynomial.map_monomial, map_one]
    exact hmoments a ha
theorem compression_map_degree_le {n : ℕ} {R F : Type*} [CommSemiring R] [CommSemiring F]
    (φ : R →+* F) (f : MvPolynomial (Fin n) R) :
    (MvPolynomial.map φ f).totalDegree ≤ f.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset φ f)
theorem compression_lift_degree {n : ℕ} (R : Subalgebra ℤ ℂ)
    (fR : MvPolynomial (Fin n) R) (f : Poly n) (hf : MvPolynomial.map R.val.toRingHom fR = f) :
    fR.totalDegree = f.totalDegree := by
  rw [← hf]
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective fR (f := R.val.toRingHom) Subtype.val_injective]
theorem compression_order_specialize {n : ℕ} {R F : Type*} [CommRing R] [Field F]
    (φ : R →+* F) (f : MvPolynomial (Fin n) R) (z : Fin n → R) (r : ℕ)
    (horder : f ∈ (Ideal.span (Set.range (fun j => MvPolynomial.X j - MvPolynomial.C (z j))))^r) :
    OrderAtLeast (MvPolynomial.map φ f) (φ ∘ z) r := by
  have h := Ideal.mem_map_of_mem (MvPolynomial.map φ) horder
  rw [Ideal.map_pow] at h
  have he : (Ideal.span (Set.range (fun j => MvPolynomial.X j - MvPolynomial.C (z j)))).map
      (MvPolynomial.map φ) = pointIdealOver (φ ∘ z) := by
    rw [compression_pointIdeal_eq, OAI.PiExponent.WeightedBezout.pointIdeal_eq_span,
      Ideal.map_span, ← Set.range_comp]
    apply congrArg Ideal.span
    apply congrArg Set.range
    funext j
    simp [Function.comp_def]
  rw [he] at h
  exact h
theorem compression_eval_from_moments {n : ℕ} {R F τ : Type*}
    [CommRing R] [Field F] [Fintype τ] (q : ℕ)
    (x : Fin n → R) (z : τ → Fin n → R) (weights : τ → R)
    (hmoments : ∀ a : Fin n →₀ ℕ, a.degree ≤ q →
      MvPolynomial.eval x (MvPolynomial.monomial a 1) =
        ∑ t, weights t * MvPolynomial.eval (z t) (MvPolynomial.monomial a 1))
    (φ : R →+* F) (g : FieldPoly n F) (hg : g.totalDegree ≤ q) :
    MvPolynomial.eval (φ ∘ x) g =
      ∑ t, φ (weights t) * MvPolynomial.eval (φ ∘ z t) g := by
  have hm (a : Fin n →₀ ℕ) (ha : a.degree ≤ q) :
      MvPolynomial.eval (φ ∘ x) (MvPolynomial.monomial a 1) =
        ∑ t, φ (weights t) * MvPolynomial.eval (φ ∘ z t) (MvPolynomial.monomial a 1) := by
    have h := congrArg φ (hmoments a ha)
    simpa only [map_sum, map_mul, MvPolynomial.map_eval, MvPolynomial.map_monomial, map_one] using h
  have hev (u : Fin n → F) :
      MvPolynomial.eval u g = ∑ a ∈ g.support,
        g.coeff a * MvPolynomial.eval u (MvPolynomial.monomial a 1) := by
    simpa [MvPolynomial.eval_monomial] using MvPolynomial.eval_eq' u g
  rw [hev]
  calc
    (∑ a ∈ g.support, g.coeff a * MvPolynomial.eval (φ ∘ x) (MvPolynomial.monomial a 1)) =
        ∑ a ∈ g.support, g.coeff a *
          ∑ t, φ (weights t) * MvPolynomial.eval (φ ∘ z t) (MvPolynomial.monomial a 1) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hm a (by
        simpa [Finsupp.degree_apply, Finsupp.sum] using (MvPolynomial.le_totalDegree ha).trans hg)]
    _ = ∑ t, φ (weights t) * MvPolynomial.eval (φ ∘ z t) g := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [hev]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RelativePointIsolationSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
theorem minimal_prime_of_enlarged_ideal {n : ℕ} (I J P : Ideal (Poly n))
    (hIJ : I ≤ J) (hJP : J ≤ P) (hP : P ∈ I.minimalPrimes) :
    P ∈ J.minimalPrimes := by
  refine ⟨⟨hP.isPrime, hJP⟩, ?_⟩
  intro Q hQ hQP
  exact hP.2 ⟨hQ.1, hIJ.trans hQ.2⟩ hQP
theorem relative_isolated_point_mem {n : ℕ} (V : AffineVariety n)
    (E : Set (Poly n)) (x : Point n)
    (hx : pointIdeal x ∈ (V.ideal ⊔ Ideal.span E).minimalPrimes) :
    x ∈ V.points := by
  intro f hf
  exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x f).mp
    (hx.le (Ideal.mem_sup_left hf))
theorem relative_isolated_point_transfer {n : ℕ} (V W : AffineVariety n)
    (E : Set (Poly n)) (x : Point n) (hVW : V.ideal ≤ W.ideal)
    (hxW : x ∈ W.points)
    (hx : pointIdeal x ∈ (V.ideal ⊔ Ideal.span E).minimalPrimes) :
    pointIdeal x ∈ (W.ideal ⊔ Ideal.span E).minimalPrimes := by
  apply minimal_prime_of_enlarged_ideal _ _ _ (sup_le_sup_right hVW _)
  · refine sup_le ?_ (le_sup_right.trans hx.le)
    intro f hf
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x f).mpr (hxW f hf)
  · exact hx
theorem pointIdeal_affineDimension_zero {n : ℕ} (x : Point n) :
    OAI.QuarticPowerFree.affineDimension (pointIdeal x) = 0 := by
  let ev : Poly n →ₐ[ℂ] ℂ := MvPolynomial.aeval x
  have hker : pointIdeal x = RingHom.ker ev.toRingHom := by
    ext f
    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker]
    rfl
  have hev : Function.Surjective ev := by
    intro c
    exact ⟨MvPolynomial.C c, by simp [ev]⟩
  let e : (Poly n ⧸ pointIdeal x) ≃ₐ[ℂ] ℂ :=
    (Ideal.quotientEquivAlgOfEq ℂ hker).trans (Ideal.quotientKerAlgEquivOfSurjective hev)
  have h := GenericFiber.affineDimension_eq_trdeg (pointIdeal x)
  rw [e.trdeg_eq, trdeg_eq_zero] at h
  exact_mod_cast h
theorem relative_isolated_proper_equation {n k : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hdim : V.dimension = k+1)
    (E : Set (Poly n)) (x : Point n)
    (hx : pointIdeal x ∈ (V.ideal ⊔ Ideal.span E).minimalPrimes) :
    ∃ f ∈ E, f ∉ V.ideal := by
  letI : V.ideal.IsPrime := hV
  by_contra h
  push_neg at h
  have hspan : Ideal.span E ≤ V.ideal := Ideal.span_le.mpr h
  rw [sup_eq_left.mpr hspan, Ideal.minimalPrimes_eq_subsingleton_self] at hx
  have he : pointIdeal x = V.ideal := Set.mem_singleton_iff.mp hx
  have hz := pointIdeal_affineDimension_zero x
  rw [he] at hz
  change V.dimension = 0 at hz
  omega
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.GAProjAux
noncomputable section
namespace DistinctDistances.TrackA
open scoped BigOperators Classical
def polyDegreeLE (n : ℕ) (F : Type*) [CommRing F] (q : ℕ) : Submodule F (FieldPoly n F) :=
  { add_mem' {a b} ha hb := (MvPolynomial.totalDegree_add a b).trans (max_le ha hb)
    carrier := {g | g.totalDegree ≤ q}
    zero_mem' := by simp
    smul_mem' c x hx := (MvPolynomial.totalDegree_smul_le c x).trans hx }
theorem poly_compression_failed_separation_proof {n : ℕ} {F : Type*} [Field F]
    (S : Finset (FieldPoint n F)) (x : FieldPoint n F) (q : ℕ)
    (hfailure : ∀ g : FieldPoly n F, g.totalDegree ≤ q →
      (∀ z ∈ S, MvPolynomial.eval z g = 0) → MvPolynomial.eval x g = 0) :
    ∃ weights : S → F, ∀ g : FieldPoly n F, g.totalDegree ≤ q →
      MvPolynomial.eval x g = ∑ z : S, weights z * MvPolynomial.eval z.val g := by
  let E := polyDegreeLE n F q
  let L : S → E →ₗ[F] F := fun z =>
    ((MvPolynomial.aeval z.val).toLinearMap).comp E.subtype
  let K : E →ₗ[F] F :=
    ((MvPolynomial.aeval x).toLinearMap).comp E.subtype
  have hker : (⨅ z : S, LinearMap.ker (L z)) ≤ LinearMap.ker K := by
    intro g hg
    rw [Submodule.mem_iInf] at hg
    rw [LinearMap.mem_ker]
    change MvPolynomial.aeval x g.val = 0
    rw [MvPolynomial.aeval_eq_eval]
    apply hfailure g.val g.property
    intro z hz
    have hz' : g ∈ LinearMap.ker (L ⟨z, hz⟩) := hg ⟨z, hz⟩
    rw [LinearMap.mem_ker] at hz'
    change MvPolynomial.aeval z g.val = 0 at hz'
    rwa [MvPolynomial.aeval_eq_eval] at hz'
  have hspan := mem_span_of_iInf_ker_le_ker hker
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hspan
  refine ⟨w, ?_⟩
  intro g hg
  let gE : E := ⟨g, hg⟩
  have hval := LinearMap.congr_fun hw gE
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hval
  have hK : K gE = MvPolynomial.eval x g := by
    change MvPolynomial.aeval x g = _
    rw [MvPolynomial.aeval_eq_eval]
  have hL : ∀ z : S, L z gE = MvPolynomial.eval z.val g := by
    intro z
    change MvPolynomial.aeval z.val g = _
    rw [MvPolynomial.aeval_eq_eval]
  rw [hK] at hval
  simp_rw [hL] at hval
  exact hval.symm
lemma choose_le_pow_two_mul_choose (D q : ℕ) (h2q : 2 * q ≤ D) (k : ℕ) :
    (D + k).choose k ≤ 2^k * (D - q + k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (D + k + 1) * (D + k).choose k = (D + k + 1).choose (k + 1) * (k + 1) :=
      Nat.add_one_mul_choose_eq (D + k) k
    have h2 : (D - q + k + 1) * (D - q + k).choose k = (D - q + k + 1).choose (k + 1) * (k + 1) :=
      Nat.add_one_mul_choose_eq (D - q + k) k
    have hstep : D + k + 1 ≤ 2 * (D - q + k + 1) := by omega
    have hmul : (D + k + 1) * (D + k).choose k ≤ 2 * (D - q + k + 1) * (2^k * (D - q + k).choose k) :=
      Nat.mul_le_mul hstep ih
    rw [h1] at hmul
    have hrew : 2 * (D - q + k + 1) * (2^k * (D - q + k).choose k) =
        (2^(k + 1) * (D - q + k + 1).choose (k + 1)) * (k + 1) := by
      calc
        2 * (D - q + k + 1) * (2^k * (D - q + k).choose k)
        _ = 2^(k + 1) * ((D - q + k + 1) * (D - q + k).choose k) := by ring
        _ = 2^(k + 1) * ((D - q + k + 1).choose (k + 1) * (k + 1)) := by rw [h2]
        _ = (2^(k + 1) * (D - q + k + 1).choose (k + 1)) * (k + 1) := by ring
    rw [hrew] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
lemma choose_sub_choose_le_mul (D : ℕ) (k : ℕ) (hk : 0 < k) (q : ℕ) (hq : q ≤ D) :
    (D + k).choose k - (D - q + k).choose k ≤ q * (D + k - 1).choose (k - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hqD : q ≤ D := by omega
    have ih' := ih hqD
    have hsplit : (D + k).choose k - (D - (q + 1) + k).choose k =
        ((D + k).choose k - (D - q + k).choose k) +
        ((D - q + k).choose k - (D - (q + 1) + k).choose k) := by
      have hle1 : (D - (q + 1) + k).choose k ≤ (D - q + k).choose k := by
        apply Nat.choose_le_choose
        omega
      have hle2 : (D - q + k).choose k ≤ (D + k).choose k := by
        apply Nat.choose_le_choose
        omega
      omega
    have hstep : (D - q + k).choose k - (D - (q + 1) + k).choose k ≤ (D + k - 1).choose (k - 1) := by
      have hM : D - q + k = (D - (q + 1) + k) + 1 := by omega
      have hsucc : ((D - (q + 1) + k) + 1).choose k =
          (D - (q + 1) + k).choose (k - 1) + (D - (q + 1) + k).choose k :=
        Nat.choose_succ_left (D - (q + 1) + k) k hk
      have hdiff : (D - q + k).choose k - (D - (q + 1) + k).choose k = (D - (q + 1) + k).choose (k - 1) := by
        rw [hM, hsucc]
        omega
      rw [hdiff]
      apply Nat.choose_le_choose
      omega
    rw [hsplit]
    calc
      ((D + k).choose k - (D - q + k).choose k) + ((D - q + k).choose k - (D - (q + 1) + k).choose k)
      _ ≤ q * (D + k - 1).choose (k - 1) + (D + k - 1).choose (k - 1) := Nat.add_le_add ih' hstep
      _ = (q + 1) * (D + k - 1).choose (k - 1) := by ring
lemma choose_diff_bound (n D q k : ℕ) (hk : k ≤ n) (hkpos : 0 < k) (hD : 1 ≤ D) (h2q : 2 * q ≤ D) :
    D * ((D + k).choose k - (D - q + k).choose k) ≤ (n * 2^n) * q * (D - q + k).choose k := by
  have hqD : q ≤ D := by omega
  have hsub := choose_sub_choose_le_mul D k hkpos q hqD
  have hmulD : D * ((D + k).choose k - (D - q + k).choose k) ≤ D * (q * (D + k - 1).choose (k - 1)) :=
    Nat.mul_le_mul_left D hsub
  have hchoose_eq : (D + k) * (D + k - 1).choose (k - 1) = k * (D + k).choose k := by
    have h1 := Nat.add_one_mul_choose_eq (D + k - 1) (k - 1)
    have hpred1 : D + k - 1 + 1 = D + k := by omega
    have hpred2 : k - 1 + 1 = k := by omega
    rw [hpred1, hpred2] at h1
    rw [h1]
    ring
  have hD_le : D * (D + k - 1).choose (k - 1) ≤ (D + k) * (D + k - 1).choose (k - 1) := by
    apply Nat.mul_le_mul_right
    omega
  rw [hchoose_eq] at hD_le
  have h2k := choose_le_pow_two_mul_choose D q h2q k
  have hkle : k * (D + k).choose k ≤ (k * 2^k) * (D - q + k).choose k := by
    calc
      k * (D + k).choose k ≤ k * (2^k * (D - q + k).choose k) := Nat.mul_le_mul_left k h2k
      _ = (k * 2^k) * (D - q + k).choose k := by ring
  have hkn : k * 2^k ≤ n * 2^n := by
    have hpow : 2^k ≤ 2^n := Nat.pow_le_pow_right (by decide) hk
    exact Nat.mul_le_mul hk hpow
  have hkle' : k * (D + k).choose k ≤ (n * 2^n) * (D - q + k).choose k :=
    hkle.trans (Nat.mul_le_mul_right _ hkn)
  have hD_le' : D * (D + k - 1).choose (k - 1) ≤ (n * 2^n) * (D - q + k).choose k :=
    hD_le.trans hkle'
  calc
    D * ((D + k).choose k - (D - q + k).choose k)
    _ ≤ D * (q * (D + k - 1).choose (k - 1)) := hmulD
    _ = q * (D * (D + k - 1).choose (k - 1)) := by ring
    _ ≤ q * ((n * 2^n) * (D - q + k).choose k) := Nat.mul_le_mul_left q hD_le'
    _ = (n * 2^n) * q * (D - q + k).choose k := by ring
theorem poly_regularity_binomial_loss_proof (n : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (k q D : ℕ) (a b : ℚ), k ≤ n → 1 ≤ D → 2*q ≤ D →
      0 ≤ a → 0 ≤ b →
      (a+b) * ((D-q+k).choose k : ℚ) ≤ a * ((D+k).choose k : ℚ) →
      b ≤ (C : ℚ) * a * (q : ℚ) / (D : ℚ) := by
  refine ⟨n * 2^n + 1, by omega, ?_⟩
  intro k q D a b hk hD h2q ha hb hle
  by_cases hkzero : k = 0
  · subst hkzero
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one] at hle
    have hb0 : b ≤ 0 := by linarith
    have hbzero : b = 0 := by linarith
    subst hbzero
    have hCpos : 0 ≤ ((n * 2^n + 1 : ℕ) : ℚ) * a * (q : ℚ) / (D : ℚ) := by
      apply div_nonneg
      · apply mul_nonneg
        · apply mul_nonneg (by positivity) ha
        · positivity
      · positivity
    linarith
  have hkpos : 0 < k := by omega
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_add] at hle
    have hpos : 0 < ((D - q + k).choose k : ℚ) := by
      have : 0 < (D - q + k).choose k := Nat.choose_pos (by omega)
      positivity
    have hb0 : b ≤ 0 := by
      nlinarith
    have hbzero : b = 0 := by linarith
    subst hbzero
    have hCpos : 0 ≤ ((n * 2^n + 1 : ℕ) : ℚ) * 0 * (q : ℚ) / (D : ℚ) := by positivity
    linarith
  have hchoose_pos : 0 < (D - q + k).choose k := Nat.choose_pos (by omega)
  have hchoose_qpos : 0 < ((D - q + k).choose k : ℚ) := by positivity
  have hD_qpos : 0 < (D : ℚ) := by positivity
  have hdiff_nat := choose_diff_bound n D q k hk hkpos hD h2q
  have hdiff_q : (D : ℚ) * (((D + k).choose k : ℚ) - ((D - q + k).choose k : ℚ)) ≤
      ((n * 2^n + 1 : ℕ) : ℚ) * (q : ℚ) * ((D - q + k).choose k : ℚ) := by
    have hdiff_cast : ((D * ((D + k).choose k - (D - q + k).choose k) : ℕ) : ℚ) ≤
        (((n * 2^n + 1) * q * (D - q + k).choose k : ℕ) : ℚ) := by
      have hle' : (n * 2^n) * q * (D - q + k).choose k ≤ (n * 2^n + 1) * q * (D - q + k).choose k := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        omega
      exact_mod_cast hdiff_nat.trans hle'
    have hnat_sub : (((D + k).choose k - (D - q + k).choose k : ℕ) : ℚ) =
        ((D + k).choose k : ℚ) - ((D - q + k).choose k : ℚ) :=
      Nat.cast_sub (R := ℚ) (Nat.choose_le_choose k (by omega))
    calc
      (D : ℚ) * (((D + k).choose k : ℚ) - ((D - q + k).choose k : ℚ))
      _ = (D : ℚ) * (((D + k).choose k - (D - q + k).choose k : ℕ) : ℚ) := by rw [hnat_sub]
      _ = ((D * ((D + k).choose k - (D - q + k).choose k) : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ (((n * 2^n + 1) * q * (D - q + k).choose k : ℕ) : ℚ) := hdiff_cast
      _ = ((n * 2^n + 1 : ℕ) : ℚ) * (q : ℚ) * ((D - q + k).choose k : ℚ) := by push_cast; ring
  have hble : b * ((D - q + k).choose k : ℚ) ≤ a * (((D + k).choose k : ℚ) - ((D - q + k).choose k : ℚ)) := by
    linarith
  have hmulD : (D : ℚ) * (b * ((D - q + k).choose k : ℚ)) ≤
      a * ((D : ℚ) * (((D + k).choose k : ℚ) - ((D - q + k).choose k : ℚ))) := by
    calc
      (D : ℚ) * (b * ((D - q + k).choose k : ℚ))
      _ = (D : ℚ) * (b * ((D - q + k).choose k : ℚ)) := rfl
      _ ≤ (D : ℚ) * (a * (((D + k).choose k : ℚ) - ((D - q + k).choose k : ℚ))) := by
        nlinarith
      _ = a * ((D : ℚ) * (((D + k).choose k : ℚ) - ((D - q + k).choose k : ℚ))) := by ring
  have hfinal : (D : ℚ) * (b * ((D - q + k).choose k : ℚ)) ≤
      a * (((n * 2^n + 1 : ℕ) : ℚ) * (q : ℚ) * ((D - q + k).choose k : ℚ)) := by
    apply hmulD.trans
    have := mul_le_mul_of_nonneg_left hdiff_q (by positivity : 0 ≤ a)
    exact this
  have hdiv : b ≤ ((n * 2^n + 1 : ℕ) : ℚ) * a * (q : ℚ) / (D : ℚ) := by
    have h1 : b * ((D : ℚ) * ((D - q + k).choose k : ℚ)) ≤
        (((n * 2^n + 1 : ℕ) : ℚ) * a * (q : ℚ) / (D : ℚ)) * ((D : ℚ) * ((D - q + k).choose k : ℚ)) := by
      calc
        b * ((D : ℚ) * ((D - q + k).choose k : ℚ))
        _ = (D : ℚ) * (b * ((D - q + k).choose k : ℚ)) := by ring
        _ ≤ a * (((n * 2^n + 1 : ℕ) : ℚ) * (q : ℚ) * ((D - q + k).choose k : ℚ)) := hfinal
        _ = (((n * 2^n + 1 : ℕ) : ℚ) * a * (q : ℚ) / (D : ℚ)) * ((D : ℚ) * ((D - q + k).choose k : ℚ)) := by
          have hDne : (D : ℚ) ≠ 0 := by positivity
          calc
            a * (((n * 2^n + 1 : ℕ) : ℚ) * (q : ℚ) * ((D - q + k).choose k : ℚ))
            _ = (((n * 2^n + 1 : ℕ) : ℚ) * a * (q : ℚ) / (D : ℚ) * (D : ℚ)) * ((D - q + k).choose k : ℚ) := by
              rw [div_mul_cancel₀ _ hDne]
              ring
            _ = (((n * 2^n + 1 : ℕ) : ℚ) * a * (q : ℚ) / (D : ℚ)) * ((D : ℚ) * ((D - q + k).choose k : ℚ)) := by ring
    have hprod_pos : 0 < (D : ℚ) * ((D - q + k).choose k : ℚ) := by positivity
    exact le_of_mul_le_mul_right h1 hprod_pos
  exact hdiv
lemma mem_pointIdealOver_iff {n : ℕ} {F : Type*} [Field F] (p : FieldPoint n F) (g : FieldPoly n F) :
    g ∈ pointIdealOver p ↔ MvPolynomial.eval p g = 0 := by
  dsimp [pointIdealOver]
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  simp only [Set.mem_singleton_iff, forall_eq, MvPolynomial.aeval_eq_eval]
lemma finset_prod_mem_ideal_pow {R : Type*} [CommRing R] (I : Ideal R) {ι : Type*}
    (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∈ I) :
    ∏ i ∈ s, f i ∈ I ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Ideal.one_eq_top, Submodule.mem_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, mul_comm (f a)]
    exact Ideal.mul_mem_mul (ih (fun i hi => hf _ (Finset.mem_insert_of_mem hi))) (hf _ (Finset.mem_insert_self _ _))
lemma matrix_det_mem_pow_of_rows_mem {R : Type*} [CommRing R] (I : Ideal R)
    {m : Type*} [Fintype m] [DecidableEq m] (N : Matrix m m R)
    (S : Finset m) (hS : ∀ i ∈ S, ∀ j : m, N i j ∈ I)
    (h : ℕ) (hhS : h ≤ S.card) :
    N.det ∈ I ^ h := by
  rw [Matrix.det_apply]
  apply Ideal.sum_mem
  intro σ _
  let T : Finset m := S.image σ.symm
  have hT_card : T.card = S.card := Finset.card_image_of_injective S σ.symm.injective
  have hT_sub : T ⊆ Finset.univ := Finset.subset_univ T
  have hprod : (∏ i, N (σ i) i) = (∏ i ∈ T, N (σ i) i) * (∏ i ∈ (Finset.univ \ T), N (σ i) i) := by
    rw [← Finset.prod_sdiff hT_sub, mul_comm]
  rw [hprod]
  have hT_mem : ∏ i ∈ T, N (σ i) i ∈ I ^ T.card := by
    apply finset_prod_mem_ideal_pow
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hkS, rfl⟩
    rw [Equiv.apply_symm_apply]
    exact hS k hkS _
  have hT_le : I ^ T.card ≤ I ^ h := by
    rw [hT_card]
    exact Ideal.pow_le_pow_right hhS
  have h1 : ∏ i ∈ T, N (σ i) i ∈ I ^ h := hT_le hT_mem
  have h2 : (∏ i ∈ T, N (σ i) i) * (∏ i ∈ (Finset.univ \ T), N (σ i) i) ∈ I ^ h :=
    Ideal.mul_mem_right _ _ h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
  · rw [hsign, one_smul]
    exact h2
  · rw [hsign, Units.neg_smul, one_smul]
    exact Submodule.neg_mem (I ^ h) h2
theorem poly_matrix_multiplicity_proof {n a b q h : ℕ}
    (A : Matrix (Fin a) (Fin b) (Poly n)) (p : Point n)
    (rows : Fin q ↪ Fin a) (cols : Fin q ↪ Fin b) (hhq : h ≤ q)
    (hrank : Matrix.rank (fun i j => MvPolynomial.eval p (A i j)) ≤ q-h) :
    OrderAtLeast (Matrix.det (A.submatrix rows cols)) p h := by
  by_cases hh : h = 0
  · subst hh
    change Matrix.det (A.submatrix rows cols) ∈ (pointIdealOver p) ^ 0
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  have hpos : 1 ≤ h := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hh)
  have hqpos : 1 ≤ q := hpos.trans hhq
  let M := A.submatrix rows cols
  let Ap : Matrix (Fin a) (Fin b) ℂ := fun i j => MvPolynomial.eval p (A i j)
  let Mp : Matrix (Fin q) (Fin q) ℂ := fun i j => MvPolynomial.eval p (M i j)
  have hMp_sub : Mp = Ap.submatrix rows cols := by
    ext i j
    rfl
  have hMp_rank : Mp.rank ≤ q - h := by
    rw [hMp_sub]
    exact (Matrix.rank_submatrix_le Ap rows cols).trans hrank
  obtain ⟨V, U, e, hV, hU, heq⟩ := Matrix.exists_rank_normal_form Mp
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det (A := V)).1 hV
  have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det (A := U)).1 hU
  let c : ℂ := V.det * U.det
  have hc : IsUnit c := IsUnit.mul hVdet hUdet
  have hcne : c ≠ 0 := hc.ne_zero
  let VP : Matrix (Fin q) (Fin q) (Poly n) := V.map MvPolynomial.C
  let UP : Matrix (Fin q) (Fin q) (Poly n) := U.map MvPolynomial.C
  let N : Matrix (Fin q) (Fin q) (Poly n) := VP * M * UP
  let S : Finset (Fin q) :=
    Finset.image (fun k : Fin (Fintype.card (Fin q) - Mp.rank) => e.symm (Sum.inr k)) Finset.univ
  have hS_card : S.card = q - Mp.rank := by
    have hinj : Function.Injective (fun k : Fin (Fintype.card (Fin q) - Mp.rank) => e.symm (Sum.inr k)) := by
      intro k1 k2 hk
      have h1 := e.symm.injective hk
      exact Sum.inr.inj h1
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hhS : h ≤ S.card := by
    rw [hS_card]
    omega
  have hN_eval : ∀ i j, MvPolynomial.eval p (N i j) = (V * Mp * U) i j := by
    intro i j
    have hNmap : N.map (MvPolynomial.eval p) = V * Mp * U := by
      dsimp [N, VP, UP]
      rw [Matrix.map_mul, Matrix.map_mul]
      have hVP : VP.map (MvPolynomial.eval p) = V := by
        ext i1 j1
        change MvPolynomial.eval p (MvPolynomial.C (V i1 j1)) = V i1 j1
        exact MvPolynomial.eval_C (V i1 j1)
      have hUP : UP.map (MvPolynomial.eval p) = U := by
        ext i1 j1
        change MvPolynomial.eval p (MvPolynomial.C (U i1 j1)) = U i1 j1
        exact MvPolynomial.eval_C (U i1 j1)
      have hMmap : M.map (MvPolynomial.eval p) = Mp := by
        ext i1 j1
        rfl
      rw [hVP, hUP, hMmap]
    have := congr_fun (congr_fun hNmap i) j
    exact this
  have hN_rows : ∀ i ∈ S, ∀ j, N i j ∈ pointIdealOver p := by
    intro i hi j
    rw [mem_pointIdealOver_iff, hN_eval, heq]
    rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    cases h : e j with
    | inl j1 =>
      rw [Matrix.fromBlocks_apply₂₁]
      rfl
    | inr j2 =>
      rw [Matrix.fromBlocks_apply₂₂]
      rfl
  have hNdet_mem : N.det ∈ pointIdealOver p ^ h :=
    matrix_det_mem_pow_of_rows_mem (pointIdealOver p) N S hN_rows h hhS
  have hNdet_eq : N.det = MvPolynomial.C c * M.det := by
    have h1 : N.det = VP.det * M.det * UP.det := by
      dsimp [N]
      rw [Matrix.det_mul, Matrix.det_mul]
    have hVPdet : VP.det = MvPolynomial.C V.det := (RingHom.map_det MvPolynomial.C V).symm
    have hUPdet : UP.det = MvPolynomial.C U.det := (RingHom.map_det MvPolynomial.C U).symm
    rw [h1, hVPdet, hUPdet]
    dsimp [c]
    rw [map_mul]
    ring
  have hMdet : M.det = MvPolynomial.C c⁻¹ * N.det := by
    rw [hNdet_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcne, map_one, one_mul]
  rw [hMdet]
  exact Ideal.mul_mem_left (pointIdealOver p ^ h) (MvPolynomial.C c⁻¹) hNdet_mem
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.CompressionFrobenius
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open OAI.PiExponent.PowerCover
def compressionPowerIdeal {n : ℕ} {F : Type*} [Field F] (z : FieldPoint n F) (p : ℕ) :
    Ideal (FieldPoly n F) :=
  Ideal.span (Set.range (fun i : Fin n => (MvPolynomial.X i - MvPolynomial.C (z i))^p))
theorem compression_point_pow_le {n : ℕ} {F : Type*} [Field F]
    (z : FieldPoint n F) (p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    pointIdealOver z ^ (n*p) ≤ compressionPowerIdeal z p := by
  rw [compression_pointIdeal_eq, OAI.PiExponent.WeightedBezout.pointIdeal_eq_span,
    compression_span_range_pow]
  apply Ideal.span_le.mpr
  rintro a ⟨e, rfl⟩
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := Fintype.exists_le_card_fiber_of_mul_le_card e
    (show Fintype.card (Fin n) * p ≤ Fintype.card (Fin (n*p)) by simp)
  let t : Finset (Fin (n*p)) := Finset.univ.filter (fun j => e j = i)
  have ht : p ≤ t.card := hi
  let gen : Fin n → FieldPoly n F := fun j => MvPolynomial.X j - MvPolynomial.C (z j)
  have hprod : (∏ j ∈ t, gen (e j)) = (gen i)^t.card := by
    calc
      (∏ j ∈ t, gen (e j)) = ∏ _j ∈ t, gen i := by
        apply Finset.prod_congr rfl
        intro j hj
        exact congrArg gen (Finset.mem_filter.mp hj).2
      _ = (gen i)^t.card := by simp
  have hd : (gen i)^p ∣ ∏ j : Fin (n*p), gen (e j) := by
    apply (pow_dvd_pow (gen i) ht).trans
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset t Finset.univ (fun j => gen (e j))
      (Finset.filter_subset _ _)
  obtain ⟨b, hb⟩ := hd
  change (∏ j : Fin (n*p), gen (e j)) ∈ compressionPowerIdeal z p
  rw [hb]
  exact (compressionPowerIdeal z p).mul_mem_right b (Ideal.subset_span ⟨i, rfl⟩)
theorem compression_quotient_degree {n : ℕ} (p : ℕ) (a : Fin n →₀ ℕ) :
    p * (quotient (fun _ => p) a).degree ≤ a.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa [quotient, Nat.mul_comm] using Nat.div_mul_le_self (a i) p
theorem compression_digit_degree {n : ℕ} {F : Type*} [Field F]
    (p : ℕ) (hp : 0 < p) (P : FieldPoly n F) (r : Fin n → Fin p) :
    (decompositionAddEquiv (fun _ => p) (fun _ => hp) P r).totalDegree ≤ P.totalDegree/p := by
  have he : decompositionAddEquiv (fun _ => p) (fun _ => hp) P r =
      ∑ a ∈ P.support, if residue (fun _ => p) (fun _ => hp) a = r then
        MvPolynomial.monomial (quotient (fun _ => p) a) (P.coeff a) else 0 := by
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    simp only [map_sum, decompositionAddEquiv_monomial, Finsupp.finsetSum_apply,
      Finsupp.single_apply]
  apply OAI.QuarticPowerFree.mem_totalSpace.mp
  rw [he]
  apply Submodule.sum_mem
  intro a ha
  split_ifs
  · apply OAI.QuarticPowerFree.mem_totalSpace.mpr
    have hq : (quotient (fun _ => p) a).degree ≤ P.totalDegree/p := by
      apply (Nat.le_div_iff_mul_le hp).mpr
      have ha' : a.degree ≤ P.totalDegree := by
        simpa [Finsupp.degree_apply, Finsupp.sum] using MvPolynomial.le_totalDegree ha
      simpa only [Nat.mul_comm] using (compression_quotient_degree p a).trans ha'
    apply le_trans ?_ hq
    simpa [Finsupp.degree_apply, Finsupp.sum] using
      MvPolynomial.totalDegree_monomial_le (quotient (fun _ => p) a) (P.coeff a)
  · exact Submodule.zero_mem _
theorem compression_digit_reconstruction {n : ℕ} {F : Type*} [Field F]
    (p : ℕ) (hp : 0 < p) (P : FieldPoly n F) :
    P = ∑ r : Fin n → Fin p,
      MvPolynomial.monomial (combine (fun _ => p) (0, r)) 1 *
        powerSubstitution (fun _ => p)
          (decompositionAddEquiv (fun _ => p) (fun _ => hp) P r) := by
  let w : Fin n → ℕ := fun _ => p
  let hw : ∀ i, 0 < w i := fun _ => hp
  let v : PowerModule w F := (toPolynomial w).symm P
  have h := congrArg (toPolynomial w) ((basis (k := F) w hw).sum_repr v)
  simp only [map_sum, toPolynomial_smul, basis_toPolynomial] at h
  change (∑ r, powerSubstitution w (decompositionAddEquiv w hw P r) *
    MvPolynomial.monomial (combine w (0, r)) 1) = P at h
  simpa only [mul_comm] using h.symm
theorem compression_power_generator {n : ℕ} {F : Type*} [Field F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (z : FieldPoint n F) (i : Fin n) :
    (MvPolynomial.X i - MvPolynomial.C (z i))^p =
      powerSubstitution (fun _ => p) (MvPolynomial.X i - MvPolynomial.C ((z i)^p)) := by
  simp only [powerSubstitution, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  have h := map_sub (frobenius (FieldPoly n F) p) (MvPolynomial.X i) (MvPolynomial.C (z i))
  change (MvPolynomial.X i - MvPolynomial.C (z i))^p =
    (MvPolynomial.X i)^p - (MvPolynomial.C (z i))^p at h
  have hc : (MvPolynomial.C (z i))^p = MvPolynomial.C ((z i)^p) :=
    (map_pow (MvPolynomial.C : F →+* FieldPoly n F) (z i) p).symm
  rw [hc] at h
  exact h
theorem compression_digit_vanish {n : ℕ} {F : Type*} [Field F]
    (p : ℕ) (hp : Nat.Prime p) [CharP F p] (P : FieldPoly n F) (z : FieldPoint n F)
    (hP : P ∈ compressionPowerIdeal z p) (r : Fin n → Fin p) :
    MvPolynomial.eval (fun i => (z i)^p)
      (decompositionAddEquiv (fun _ => p) (fun _ => hp.pos) P r) = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hP
  have heP : P = ∑ i : Fin n,
      powerSubstitution (fun _ => p) (MvPolynomial.X i - MvPolynomial.C ((z i)^p)) * a i := by
    calc
      P = ∑ i, a i * (MvPolynomial.X i - MvPolynomial.C (z i))^p := ha.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [compression_power_generator p z i]
        exact mul_comm _ _
  have he : decompositionAddEquiv (fun _ => p) (fun _ => hp.pos) P r =
      ∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C ((z i)^p)) *
        decompositionAddEquiv (fun _ => p) (fun _ => hp.pos) (a i) r := by
    rw [heP]
    simp only [map_sum, decompositionAddEquiv_power_mul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
  rw [he]
  simp
theorem compression_frobenius_columns {n : ℕ} {F : Type*} [Field F] [IsAlgClosed F]
    (p : ℕ) (hp : Nat.Prime p) [CharP F p] (P : FieldPoly n F) :
    ∃ h : (Fin n → Fin p) → FieldPoly n F,
      (∀ r, p*(h r).totalDegree ≤ P.totalDegree) ∧
      P = ∑ r : Fin n → Fin p, MvPolynomial.monomial (combine (fun _ => p) (0, r)) 1 * (h r)^p ∧
      ∀ z : FieldPoint n F, P ∈ compressionPowerIdeal z p →
        ∀ r, MvPolynomial.eval z (h r) = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let invFrob : F →+* F := (frobeniusEquiv F p).symm.toRingHom
  let columns := decompositionAddEquiv (fun _ : Fin n => p) (fun _ => hp.pos) P
  let h : (Fin n → Fin p) → FieldPoly n F := fun r => MvPolynomial.map invFrob (columns r)
  have hmap (r) : MvPolynomial.map (frobenius F p) (h r) = columns r := by
    ext a
    simp only [h, MvPolynomial.coeff_map]
    change frobeniusEquiv F p ((frobeniusEquiv F p).symm ((columns r).coeff a)) = _
    exact (frobeniusEquiv F p).apply_symm_apply _
  have hfrob : (powerSubstitution (fun _ : Fin n => p)).toRingHom.comp
      (MvPolynomial.map (frobenius F p)) = frobenius (FieldPoly n F) p := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [powerSubstitution, frobenius_def]
    · intro i
      simp [powerSubstitution, frobenius_def]
  have hpow (r) : powerSubstitution (fun _ : Fin n => p) (columns r) = (h r)^p := by
    have he := congrArg (fun e : FieldPoly n F →+* FieldPoly n F => e (h r)) hfrob
    change powerSubstitution (fun _ => p) (MvPolynomial.map (frobenius F p) (h r)) = (h r)^p at he
    rwa [hmap] at he
  refine ⟨h, ?_, ?_, ?_⟩
  · intro r
    have hdeg : (h r).totalDegree ≤ P.totalDegree/p :=
      (compression_map_degree_le invFrob (columns r)).trans (compression_digit_degree p hp.pos P r)
    exact (Nat.mul_le_mul_left p hdeg).trans (by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self P.totalDegree p)
  · rw [compression_digit_reconstruction p hp.pos P]
    apply Finset.sum_congr rfl
    intro r _
    rw [hpow]
  · intro z hz r
    have he := MvPolynomial.map_eval (frobenius F p) z (h r)
    change (MvPolynomial.eval z (h r))^p =
      MvPolynomial.eval (fun i => (z i)^p) (MvPolynomial.map (frobenius F p) (h r)) at he
    rw [hmap] at he
    exact eq_zero_of_pow_eq_zero (he.trans (compression_digit_vanish p hp P z hz r))
theorem compression_positive_characteristic_core {F : Type*} [Field F] [IsAlgClosed F]
    (n p : ℕ) (hp : Nat.Prime p) [CharP F p]
    (S : Finset (FieldPoint n F)) (x : FieldPoint n F) (f : FieldPoly n F)
    (E r : ℕ) (hr : 1 ≤ r) (hrp : r ≤ p) (hf : f.totalDegree ≤ E)
    (horder : ∀ z ∈ S, OrderAtLeast f z r) (hx : MvPolynomial.eval x f ≠ 0) :
    ∃ g : FieldPoly n F, r*g.totalDegree ≤ (n+1)*E ∧
      (∀ z ∈ S, MvPolynomial.eval z g = 0) ∧ MvPolynomial.eval x g ≠ 0 := by
  by_cases hS : S.Nonempty
  · by_cases hn0 : n = 0
    · subst n
      obtain ⟨z, hz⟩ := hS
      have hi : pointIdealOver z = ⊥ := by
        rw [compression_pointIdeal_eq, OAI.PiExponent.WeightedBezout.pointIdeal_eq_span]
        simp
      have ho : f ∈ pointIdealOver z ^ r := horder z hz
      rw [hi] at ho
      have hle := (⊥ : Ideal (FieldPoly 0 F)).pow_le_pow_right hr
      have hf0 : f = 0 := by simpa only [pow_one, Submodule.mem_bot] using hle ho
      exact (hx (by simp [hf0])).elim
    · have hn : 1 ≤ n := by omega
      let m : ℕ := n*p/r+1
      let P : FieldPoly n F := f^m
      have hr0 : 0 < r := by omega
      have hnp : n*p ≤ r*m := by
        have hdiv := Nat.div_add_mod (n*p) r
        have hmod := Nat.mod_lt (n*p) hr0
        dsimp [m]
        nlinarith
      have hrm : r*m ≤ (n+1)*p := by
        have hd : r*(n*p/r) ≤ n*p := by
          simpa only [Nat.mul_comm] using Nat.div_mul_le_self (n*p) r
        calc
          r*m = r*(n*p/r)+r := by dsimp [m]; ring
          _ ≤ n*p+p := Nat.add_le_add hd hrp
          _ = (n+1)*p := by ring
      have hPdegree : P.totalDegree ≤ m*E :=
        (MvPolynomial.totalDegree_pow f m).trans (Nat.mul_le_mul_left m hf)
      have hPorder : ∀ z ∈ S, P ∈ compressionPowerIdeal z p := by
        intro z hz
        have ho : f ∈ pointIdealOver z ^ r := horder z hz
        have hom := Ideal.pow_mem_pow ho m
        rw [← pow_mul] at hom
        exact compression_point_pow_le z p hn hp.one_le
          ((pointIdealOver z).pow_le_pow_right hnp hom)
      obtain ⟨columns, hdegree, hrep, hzero⟩ := compression_frobenius_columns p hp P
      have hex : ∃ a, MvPolynomial.eval x (columns a) ≠ 0 := by
        by_contra! hvanish
        have hPx : MvPolynomial.eval x P = 0 := by
          rw [hrep]
          simp only [map_sum, map_mul, map_pow, hvanish, zero_pow hp.ne_zero, mul_zero,
            Finset.sum_const_zero]
        exact pow_ne_zero m hx (by simpa only [P, map_pow] using hPx)
      obtain ⟨a, ha⟩ := hex
      refine ⟨columns a, ?_, (fun z hz => hzero z (hPorder z hz) a), ha⟩
      have hd := (hdegree a).trans hPdegree
      have hbound : p*(r*(columns a).totalDegree) ≤ p*((n+1)*E) := by
        calc
          p*(r*(columns a).totalDegree) = r*(p*(columns a).totalDegree) := by ring
          _ ≤ r*(m*E) := Nat.mul_le_mul_left r hd
          _ = (r*m)*E := by ring
          _ ≤ ((n+1)*p)*E := Nat.mul_le_mul_right E hrm
          _ = p*((n+1)*E) := by ring
      exact le_of_mul_le_mul_left hbound hp.pos
  · refine ⟨1, by simp, ?_, by simp⟩
    intro z hz
    exact False.elim (hS ⟨z, hz⟩)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.Compression
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem poly_compression_failed_separation {n : ℕ} {F : Type*} [Field F]
    (S : Finset (FieldPoint n F)) (x : FieldPoint n F) (q : ℕ)
    (hfailure : ∀ g : FieldPoly n F, g.totalDegree ≤ q →
      (∀ z ∈ S, MvPolynomial.eval z g = 0) → MvPolynomial.eval x g = 0) :
    ∃ weights : S → F, ∀ g : FieldPoly n F, g.totalDegree ≤ q →
      MvPolynomial.eval x g = ∑ z : S, weights z * MvPolynomial.eval z.val g :=
  poly_compression_failed_separation_proof S x q hfailure
theorem poly_compression_positive_characteristic {F : Type*} [Field F] [IsAlgClosed F]
    (n p : ℕ) (hp : Nat.Prime p) [CharP F p]
    (S : Finset (FieldPoint n F)) (x : FieldPoint n F) (f : FieldPoly n F)
    (E r : ℕ) (hr : 1 ≤ r) (hrp : r ≤ p) (hf : f.totalDegree ≤ E)
    (horder : ∀ z ∈ S, OrderAtLeast f z r) (hx : MvPolynomial.eval x f ≠ 0) :
    ∃ g : FieldPoly n F, r * g.totalDegree ≤ (n+1)*E ∧
      (∀ z ∈ S, MvPolynomial.eval z g = 0) ∧ MvPolynomial.eval x g ≠ 0 := by
  exact compression_positive_characteristic_core n p hp S x f E r hr hrp hf horder hx
private theorem compression_integers_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  letI : P.IsPrime := hP
  by_cases hbot : P = ⊥
  · subst P
    apply le_antisymm ?_ Ideal.le_jacobson
    intro x hx
    have hu := (Ideal.mem_jacobson_bot.mp hx) (3 : ℤ)
    have hunit := Int.isUnit_iff.mp hu
    have hz : x = 0 := by rcases hunit with h | h <;> omega
    simpa using hz
  · letI : P.IsMaximal := IsPrime.to_maximal_ideal hbot
    exact Ideal.jacobson_eq_self_of_isMaximal
theorem poly_compression_specialization (R : Subalgebra ℤ ℂ) (hfg : R.FG) (bound : ℕ) :
    ∃ (p : ℕ) (hp : Nat.Prime p), bound ≤ p ∧
      (letI : Fact (Nat.Prime p) := ⟨hp⟩;
        Nonempty (R →+* AlgebraicClosure (ZMod p))) := by
  letI : IsJacobsonRing ℤ := compression_integers_jacobson
  let d : ℂ := (bound.factorial : ℂ)
  let S : Subalgebra ℤ ℂ := R ⊔ Algebra.adjoin ℤ {d⁻¹}
  have hSfg : S.FG := hfg.sup (by
    simpa using Subalgebra.fg_adjoin_finset (R := ℤ) ({d⁻¹} : Finset ℂ))
  letI : Algebra.FiniteType ℤ S := S.fg_iff_finiteType.mp hSfg
  obtain ⟨M, hM⟩ := Ideal.exists_maximal S
  letI : M.IsMaximal := hM
  let K := S ⧸ M
  letI : Field K := Ideal.Quotient.field M
  letI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  rcases CharP.exists' K with hzero | ⟨p, hp, hchar⟩
  · letI : CharZero K := hzero
    exact (Int.not_isField (isField_of_isIntegral_of_isField
      (FaithfulSMul.algebraMap_injective ℤ K) (Field.toIsField K))).elim
  · letI : Fact p.Prime := hp
    letI : CharP K p := hchar
    have hinv : d⁻¹ ∈ S :=
      (show Algebra.adjoin ℤ {d⁻¹} ≤ S from le_sup_right)
        (Algebra.subset_adjoin (by simp))
    let invd : S := ⟨d⁻¹, hinv⟩
    have hid : (bound.factorial : S) * invd = 1 := by
      apply Subtype.ext
      change d * d⁻¹ = 1
      exact mul_inv_cancel₀ (by
        change (bound.factorial : ℂ) ≠ 0
        exact_mod_cast Nat.factorial_ne_zero bound)
    have hnz : (bound.factorial : K) ≠ 0 := by
      intro hz
      have h := congrArg (Ideal.Quotient.mk M) hid
      exact zero_ne_one (by
        simpa only [map_mul, map_natCast, map_one, hz, zero_mul] using h)
    have hbound : bound ≤ p := by
      by_contra! hlt
      exact hnz ((CharP.cast_eq_zero_iff K p _).mpr
        (Nat.dvd_factorial hp.out.pos (Nat.le_of_lt hlt)))
    letI : Algebra (ZMod p) K := (ZMod.castHom (m := p) dvd_rfl K).toAlgebra
    letI : Module.IsTorsionFree (ZMod p) K :=
      (Module.isTorsionFree_iff_algebraMap_injective).mpr (RingHom.injective _)
    letI : Algebra.FiniteType (ZMod p) K :=
      Algebra.FiniteType.of_restrictScalars_finiteType ℤ (ZMod p) K
    letI : Module.Finite (ZMod p) K :=
      finite_of_finite_type_of_isJacobsonRing (ZMod p) K
    let embedding : K →+* AlgebraicClosure (ZMod p) :=
      (IsAlgClosed.lift : K →ₐ[ZMod p] AlgebraicClosure (ZMod p)).toRingHom
    refine ⟨p, hp.out, hbound, ⟨embedding.comp
      ((Ideal.Quotient.mk M).comp (Subalgebra.inclusion (show R ≤ S from le_sup_left)).toRingHom)⟩⟩
theorem poly_compression {n : ℕ} (S : Finset (Point n)) (x : Point n) (f : Poly n)
    (E r : ℕ) (hr : 1 ≤ r) (hf : f.totalDegree ≤ E)
    (horder : ∀ z ∈ S, OrderAtLeast f z r) (hx : MvPolynomial.eval x f ≠ 0) :
    ∃ g : Poly n, r * g.totalDegree ≤ (n+1)*E ∧
      (∀ z ∈ S, MvPolynomial.eval z g = 0) ∧ MvPolynomial.eval x g ≠ 0 := by
  by_contra h
  let q := (n+1)*E/r
  have hfailure : ∀ g : Poly n, g.totalDegree ≤ q →
      (∀ z ∈ S, MvPolynomial.eval z g = 0) → MvPolynomial.eval x g = 0 := by
    intro g hg hzero
    by_contra hstar
    apply h
    refine ⟨g, ?_, hzero, hstar⟩
    calc
      r*g.totalDegree ≤ r*q := Nat.mul_le_mul_left r hg
      _ ≤ (n+1)*E := by
        simpa [q, Nat.mul_comm] using Nat.div_mul_le_self ((n+1)*E) r
  obtain ⟨weights, hweights⟩ := poly_compression_failed_separation S x q hfailure
  have hmoments (a : Fin n →₀ ℕ) (ha : a.degree ≤ q) :
      MvPolynomial.eval x (MvPolynomial.monomial a 1) =
        ∑ z : S, weights z * MvPolynomial.eval z.val (MvPolynomial.monomial a 1) := by
    apply hweights
    simpa [MvPolynomial.totalDegree_monomial a one_ne_zero,
      Finsupp.degree_apply, Finsupp.sum] using ha
  obtain ⟨R, hR, fR, xR, zR, weightsR, inv, hfR, hxR, hzR, hunit, horders, hmomentsR⟩ :=
    compression_finite_data S x f r q weights horder hx hmoments
  obtain ⟨p, hp, hpr, hφ⟩ := poly_compression_specialization R hR r
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ⟩ := hφ
  let K := AlgebraicClosure (ZMod p)
  let f' : FieldPoly n K := MvPolynomial.map φ fR
  let x' : FieldPoint n K := φ ∘ xR
  let S' : Finset (FieldPoint n K) := Finset.univ.image (fun z : S => φ ∘ zR z)
  have hdegree : f'.totalDegree ≤ E :=
    (compression_map_degree_le φ fR).trans ((compression_lift_degree R fR f hfR).le.trans hf)
  have hunit' : MvPolynomial.eval x' f' * φ inv = 1 := by
    have he := congrArg φ hunit
    simpa only [map_mul, map_one, MvPolynomial.map_eval] using he
  have hx' : MvPolynomial.eval x' f' ≠ 0 := by
    intro hz
    exact zero_ne_one (by simpa only [hz, zero_mul] using hunit')
  have horder' : ∀ z ∈ S', OrderAtLeast f' z r := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    exact compression_order_specialize φ fR (zR a) r (horders a)
  obtain ⟨g, hg, hgzero, hgstar⟩ :=
    poly_compression_positive_characteristic n p hp S' x' f' E r hr hpr hdegree horder' hx'
  have hqg : g.totalDegree ≤ q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr
    simpa only [Nat.mul_comm] using hg
  have heval := compression_eval_from_moments q xR zR weightsR hmomentsR φ g hqg
  have hgx : MvPolynomial.eval x' g = 0 := by
    change MvPolynomial.eval (φ ∘ xR) g = 0
    rw [heval]
    apply Finset.sum_eq_zero
    intro z _
    rw [hgzero (φ ∘ zR z) (Finset.mem_image_of_mem _ (Finset.mem_univ z)), mul_zero]
  exact hgstar hgx
theorem poly_matrix_multiplicity {n a b q h : ℕ}
    (A : Matrix (Fin a) (Fin b) (Poly n)) (p : Point n)
    (rows : Fin q ↪ Fin a) (cols : Fin q ↪ Fin b) (hhq : h ≤ q)
    (hrank : Matrix.rank (fun i j => MvPolynomial.eval p (A i j)) ≤ q-h) :
    OrderAtLeast (Matrix.det (A.submatrix rows cols)) p h :=
  poly_matrix_multiplicity_proof A p rows cols hhq hrank
theorem poly_matrix_multiplicity_compression {n a b q h : ℕ}
    (A : Matrix (Fin a) (Fin b) (Poly n)) (S : Finset (Point n)) (x : Point n)
    (rows : Fin q ↪ Fin a) (cols : Fin q ↪ Fin b) (hh : 1 ≤ h) (hhq : h ≤ q)
    (E : ℕ) (hdegree : (Matrix.det (A.submatrix rows cols)).totalDegree ≤ E)
    (hrank : ∀ p ∈ S, Matrix.rank (fun i j => MvPolynomial.eval p (A i j)) ≤ q-h)
    (hx : MvPolynomial.eval x (Matrix.det (A.submatrix rows cols)) ≠ 0) :
    ∃ g : Poly n, h * g.totalDegree ≤ (n+1)*E ∧
      (∀ z ∈ S, MvPolynomial.eval z g = 0) ∧ MvPolynomial.eval x g ≠ 0 :=
  poly_compression S x (Matrix.det (A.submatrix rows cols)) E h hh hdegree
    (fun z hz => poly_matrix_multiplicity A z rows cols hhq (hrank z hz)) hx
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.HypersurfaceOrderSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
open Filter
theorem hypersurface_multiplicity_eq_order {n : ℕ} (V : AffineVariety n) (f : Poly n)
    (hf : f ≠ 0) (hV : V.ideal = Ideal.span {f}) (p : Point n) (s : ℕ)
    (hs : ((OAI.PiExponent.WeightedBezout.translationEquiv p f : Poly n) :
      MvPowerSeries (Fin n) ℂ).order = (s : ℕ∞)) :
    V.multiplicity p = (s : ℚ) := by
  obtain ⟨N, hN⟩ := (V.localHilbert_eventually_polynomial p).choose_spec.2
  change ∀ t ≥ N, ∃ a : ℕ, V.localHilbert p t = (a : ℕ∞) ∧
    (V.localHilbertPolynomial p).eval (t : ℚ) = (a : ℚ) at hN
  by_cases hs0 : s = 0
  · subst s
    have heq : V.localHilbertPolynomial p = 0 := by
      apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
      apply eventually_atTop.mpr
      refine ⟨N, ?_⟩
      intro t ht
      obtain ⟨a, ha, hPa⟩ := hN t ht
      have hzero := hypersurface_local_jet_length V f hV p 0 hs t (Nat.zero_le _)
      have ha0 : a = 0 := by
        rw [hzero] at ha
        have hh : (a : ℕ∞) = (0 : ℕ∞) := by
          simpa only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero] using ha.symm
        exact WithTop.coe_inj.mp hh
      rw [hPa, ha0]
      simp
    simp [AffineVariety.multiplicity, AffineVariety.localDimension, heq]
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    subst n
    let g := OAI.PiExponent.WeightedBezout.translationEquiv p f
    have hg : g ≠ 0 := by
      intro h
      apply hf
      exact (OAI.PiExponent.WeightedBezout.translationEquiv p).injective (by simpa [g] using h)
    have hg' : (g : MvPowerSeries (Fin 0) ℂ) ≠ 0 := by
      intro h
      apply hg
      apply MvPolynomial.coe_injective (Fin 0) ℂ
      simpa only [MvPolynomial.coe_zero] using h
    obtain ⟨d, _, hd⟩ := MvPowerSeries.exists_coeff_ne_zero_and_order
      (MvPowerSeries.ne_zero_iff_order_finite.mp hg')
    have hd0 : d = 0 := Subsingleton.elim _ _
    have hzero : (d.degree : ℕ∞) = 0 := by rw [hd0]; simp
    have hh : (0 : ℕ∞) = s := hzero.symm.trans (hd.trans hs)
    exact hs0 (by exact_mod_cast hh.symm)
  let P := hypersurfaceJetPolynomial n s
  have heq : V.localHilbertPolynomial p = P := by
    apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
    apply eventually_atTop.mpr
    refine ⟨max N s, ?_⟩
    intro t ht
    obtain ⟨a, ha, hPa⟩ := hN t (le_trans (le_max_left _ _) ht)
    have hst : s ≤ t := le_trans (le_max_right _ _) ht
    have hj := hypersurface_local_jet_length V f hV p s hs t hst
    have haeq : a = (t+n).choose n - (t-s+n).choose n := WithTop.coe_inj.mp (ha.symm.trans hj)
    rw [hPa, haeq, hypersurfaceJetPolynomial_eval n s t hn hst]
  have hcoeff : P.coeff (n-1) = (s : ℚ) * ((n-1).factorial : ℚ)⁻¹ :=
    hypersurfaceJetPolynomial_coeff n s
  have hcoeff_ne : P.coeff (n-1) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (by exact_mod_cast hs0) (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (n-1)))
  have hdegree : P.natDegree = n-1 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (hypersurfaceJetPolynomial_degree_le n s) hcoeff_ne
  have hdim : V.localDimension p = n-1 := by
    unfold AffineVariety.localDimension
    rw [heq, hdegree]
  unfold AffineVariety.multiplicity
  rw [hdim, heq, hcoeff]
  field_simp
theorem hypersurface_order_core {n : ℕ} (V : AffineVariety n) (f : Poly n)
    (hf : f ≠ 0) (hV : V.ideal = Ideal.span {f}) (p : Point n) (r : ℕ) :
    OrderAtLeast f p r ↔ (r : ℚ) ≤ V.multiplicity p := by
  let e := OAI.PiExponent.WeightedBezout.translationEquiv p
  let g := e f
  have hg : g ≠ 0 := by
    intro h
    apply hf
    exact e.injective (by simpa [g] using h)
  have hg' : (g : MvPowerSeries (Fin n) ℂ) ≠ 0 := by
    intro h
    apply hg
    apply MvPolynomial.coe_injective (Fin n) ℂ
    simpa only [MvPolynomial.coe_zero] using h
  let s := (g : MvPowerSeries (Fin n) ℂ).order.toNat
  have hs : (g : MvPowerSeries (Fin n) ℂ).order = (s : ℕ∞) :=
    (MvPowerSeries.ne_zero_iff_order_finite.mp hg').symm
  have hmult := hypersurface_multiplicity_eq_order V f hf hV p s hs
  have hp : (pointIdealOver p).map e.toRingHom = MvPolynomial.idealOfVars (Fin n) ℂ :=
    (separator_translation_pointIdeal p).trans (pointIdeal_origin_eq_vars n)
  have hpow : (pointIdealOver p^r).map e.toRingHom = MvPolynomial.idealOfVars (Fin n) ℂ ^ r := by
    rw [Ideal.map_pow e.toRingHom (pointIdealOver p) r, hp]
  change f ∈ pointIdealOver p^r ↔ _
  rw [← Ideal.apply_mem_of_equiv_iff (f := e.toRingEquiv)]
  change e f ∈ (pointIdealOver p^r).map e.toRingHom ↔ _
  rw [hpow, mem_vars_power_iff_series_order]
  change (r : ℕ∞) ≤ (g : MvPowerSeries (Fin n) ℂ).order ↔ _
  rw [hs, hmult]
  norm_cast
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.TangentHyperplaneSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
def tangentLinearPart {n : ℕ} (f : Poly n) (p : Point n) : Poly n :=
  ∑ i : Fin n, C (aeval p (pderiv i f)) * (X i - C (p i))
theorem tangentLinearPart_degree {n : ℕ} (f : Poly n) (p : Point n) :
    (tangentLinearPart f p).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i hi
  calc
    _ ≤ (C (aeval p (pderiv i f))).totalDegree + (X i - C (p i)).totalDegree :=
      totalDegree_mul _ _
    _ ≤ 0 + 1 := Nat.add_le_add (by simp) (by
      simpa only [totalDegree_X, totalDegree_C, Nat.max_zero] using totalDegree_sub (X i) (C (p i)))
    _ = 1 := rfl
theorem tangentLinearPart_eval {n : ℕ} (f : Poly n) (p z : Point n) :
    eval z (tangentLinearPart f p) = differential f p (z-p) := by
  simp [tangentLinearPart, differential, LinearMap.sum_apply,
    LinearMap.smul_apply, Pi.sub_apply, smul_eq_mul]
theorem tangentLinearPart_mem {n : ℕ} (f : Poly n) (p : Point n) :
    tangentLinearPart f p ∈ pointIdeal p := by
  rw [pointIdeal, mem_vanishingIdeal_singleton_iff]
  simp [tangentLinearPart]
theorem tangentLinearPart_C {n : ℕ} (a : ℂ) (p : Point n) :
    tangentLinearPart (C a) p = 0 := by
  simp [tangentLinearPart, pderiv_C]
theorem tangentLinearPart_add {n : ℕ} (f g : Poly n) (p : Point n) :
    tangentLinearPart (f+g) p = tangentLinearPart f p + tangentLinearPart g p := by
  simp only [tangentLinearPart, map_add, C_add, add_mul, Finset.sum_add_distrib]
theorem tangentLinearPart_mul_X {n : ℕ} (f : Poly n) (p : Point n) (j : Fin n) :
    tangentLinearPart (f * X j) p =
      C (p j) * tangentLinearPart f p + C (aeval p f) * (X j - C (p j)) := by
  have hc (i : Fin n) :
      aeval p (pderiv i (f * X j)) =
        aeval p (pderiv i f) * p j + if i = j then aeval p f else 0 := by
    by_cases hi : i = j
    · subst i
      simp [pderiv_mul, mul_comm, add_comm]
    · simp [pderiv_mul, hi, Ne.symm hi, mul_comm]
  unfold tangentLinearPart
  simp_rw [hc, C_add, add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [C_mul]
    ring
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hij
      simp [hij]
    · simp
theorem tangent_first_order_remainder {n : ℕ} (f : Poly n) (p : Point n) :
    f - C (aeval p f) - tangentLinearPart f p ∈ pointIdeal p ^ 2 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [tangentLinearPart_C]
  | add f g hf hg =>
    have heq :
        f + g - C (aeval p (f+g)) - tangentLinearPart (f+g) p =
          (f - C (aeval p f) - tangentLinearPart f p) +
            (g - C (aeval p g) - tangentLinearPart g p) := by
      rw [map_add, C_add, tangentLinearPart_add]
      ring
    rw [heq]
    exact (pointIdeal p ^ 2).add_mem hf hg
  | mul_X f j hf =>
    have heq :
        f * X j - C (aeval p (f * X j)) - tangentLinearPart (f*X j) p =
          (f - C (aeval p f) - tangentLinearPart f p) * X j +
            tangentLinearPart f p * (X j - C (p j)) := by
      rw [map_mul, aeval_X, C_mul, tangentLinearPart_mul_X]
      ring
    rw [heq]
    apply (pointIdeal p ^ 2).add_mem ((pointIdeal p ^ 2).mul_mem_right _ hf)
    have hj : X j - C (p j) ∈ pointIdeal p := by
      rw [pointIdeal, mem_vanishingIdeal_singleton_iff]
      simp
    simpa only [pow_two] using
      Ideal.mul_mem_mul (tangentLinearPart_mem f p) hj
theorem tangent_linear_local_order {n : ℕ} (V : AffineVariety n) (p : Point n)
    (f : Poly n) (hf : f ∈ V.ideal) (hp : p ∈ V.points) :
    localClass V p (tangentLinearPart f p) ∈ carrierMaximalIdeal V p ^ 2 := by
  letI : CommRing (CarrierLocalRing V p) :=
    { __ := (inferInstance : Ring (CarrierLocalRing V p))
      mul_comm := fun a b => mul_comm a b }
  let θ : Poly n →+* CarrierLocalRing V p :=
    (Ideal.Quotient.mk (localizedIdeal V.ideal p)).comp
      (algebraMap (Poly n) (PointLocalRing p))
  have hzero : θ f = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_map_of_mem _ hf
  have heval : aeval p f = 0 := hp f hf
  have hrem := tangent_first_order_remainder f p
  rw [heval, C_0, sub_zero] at hrem
  have hmap : θ (f - tangentLinearPart f p) ∈ (pointIdeal p ^ 2).map θ :=
    Ideal.mem_map_of_mem θ hrem
  rw [Ideal.map_pow θ (pointIdeal p) 2, map_sub, hzero, zero_sub] at hmap
  exact (carrierMaximalIdeal V p ^ 2).neg_mem_iff.mp hmap
theorem transverse_defining_differential {n : ℕ} (V : AffineVariety n)
    (p v : Point n) (hv : v ∉ V.tangentSpace p) :
    ∃ f : Poly n, f ∈ V.ideal ∧ differential f p v ≠ 0 := by
  change v ∉ ⨅ f : V.ideal, LinearMap.ker (differential f.val p) at hv
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv
  push Not at hv
  obtain ⟨f, hf⟩ := hv
  exact ⟨f.val, f.property, hf⟩
theorem tangent_hyperplane_core {n : ℕ} (C X : AffineVariety n)
    (hCX : C.Subvariety X) (p z : Point n) (hp : p ∈ C.points)
    (htransverse : z-p ∉ X.tangentSpace p) :
    ∃ f : Poly n, f.totalDegree ≤ 1 ∧ eval z f ≠ 0 ∧
      localClass C p f ∈ carrierMaximalIdeal C p ^ 2 := by
  obtain ⟨f, hf, hd⟩ := transverse_defining_differential X p (z-p) htransverse
  refine ⟨tangentLinearPart f p, tangentLinearPart_degree f p, ?_, ?_⟩
  · rw [tangentLinearPart_eval]
    exact hd
  · exact tangent_linear_local_order C p f (hCX hf) hp
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.PolarAlgebraSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open UniqueFactorizationMonoid
def firstPolar {n : ℕ} (f : Poly n) : (Fin n → ℂ) →ₗ[ℂ] Poly n where
  toFun w := ∑ i, w i • MvPolynomial.pderiv i f
  map_add' w v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]
theorem prime_factor_detected_by_partial {n : ℕ} (f q : Poly n)
    (hsquare : Squarefree f) (hq : Prime q) (hqf : q ∣ f) :
    ∃ i : Fin n, ¬ q ∣ MvPolynomial.pderiv i f := by
  have hvars : q.vars.Nonempty := by
    by_contra hn
    have hconstant := MvPolynomial.vars_eq_empty_iff_eq_C.mp
      (Finset.not_nonempty_iff_eq_empty.mp hn)
    have hc : q.coeff 0 ≠ 0 := by
      intro hz
      apply hq.ne_zero
      rw [hconstant, hz, map_zero]
    exact hq.not_unit (hconstant.symm ▸
      ((isUnit_iff_ne_zero.mpr hc).map (MvPolynomial.C : ℂ →+* Poly n)))
  obtain ⟨i, hi⟩ := hvars
  have hpartial := OAI.QuarticPowerFree.pderiv_ne_zero_of_mem_vars i q hi
  have hnotpartial : ¬ q ∣ MvPolynomial.pderiv i q := by
    intro hdvd
    exact (not_le_of_gt (OAI.QuarticPowerFree.pderiv_totalDegree_lt i q hpartial))
      (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hpartial)
  obtain ⟨a, rfl⟩ := hqf
  have hnotqa : ¬ q ∣ a := by
    rintro ⟨b, rfl⟩
    exact hq.not_unit (hsquare q ⟨b, by ring⟩)
  refine ⟨i, ?_⟩
  intro hdvd
  have hterm := dvd_sub hdvd (dvd_mul_right q (MvPolynomial.pderiv i a))
  have heq : MvPolynomial.pderiv i (q*a) - q*MvPolynomial.pderiv i a =
      a*MvPolynomial.pderiv i q := by
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  rw [heq] at hterm
  exact (hq.dvd_mul.mp hterm).elim hnotqa hnotpartial
theorem firstPolar_degree {n : ℕ} (f : Poly n) (w : Fin n → ℂ) :
    (firstPolar f w).totalDegree ≤ f.totalDegree - 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  apply (MvPolynomial.totalDegree_smul_le (w i) _).trans
  by_cases hzero : MvPolynomial.pderiv i f = 0
  · simp [hzero]
  · have hlt := OAI.QuarticPowerFree.pderiv_totalDegree_lt i f hzero
    omega
theorem exists_coprime_firstPolar {n : ℕ} (f : Poly n) (hf : f ≠ 0)
    (hsquare : Squarefree f) :
    ∃ w : Fin n → ℂ, ∀ d : Poly n, d ∣ f → d ∣ firstPolar f w → IsUnit d := by
  let F := (factors f).toFinset
  let bad (q : F) : Submodule ℂ (Fin n → ℂ) :=
    ((Ideal.span ({q.val} : Set (Poly n))).restrictScalars ℂ).comap (firstPolar f)
  have hbad (q : F) : bad q ≠ ⊤ := by
    have hqmem : q.val ∈ factors f := Multiset.mem_toFinset.mp q.property
    have hqprime : Prime q.val := prime_of_factor q.val hqmem
    obtain ⟨i, hi⟩ := prime_factor_detected_by_partial f q.val hsquare hqprime
      (dvd_of_mem_factors hqmem)
    intro htop
    have hmem : (Pi.single i 1 : Fin n → ℂ) ∈ bad q := by rw [htop]; trivial
    have hdiv : q.val ∣ firstPolar f (Pi.single i 1) := Ideal.mem_span_singleton.mp hmem
    apply hi
    simpa [firstPolar, Pi.single_apply] using hdiv
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  refine ⟨w, ?_⟩
  intro d hdf hdg
  by_contra hnotunit
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hf hdf
  obtain ⟨q, hqirreducible, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnotunit hd0
  obtain ⟨a, ha, hqa⟩ := exists_mem_factors_of_dvd hf hqirreducible (hqd.trans hdf)
  have hag : a ∣ firstPolar f w := hqa.symm.dvd.trans (hqd.trans hdg)
  exact hw ⟨a, Multiset.mem_toFinset.mpr ha⟩ (Ideal.mem_span_singleton.mpr hag)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RadialProjectionSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
def radialLinearProjection {n : ℕ} (p : Point n) : LinearProjection (n+1) n where
  toFun v j := v j.succ - v 0 * p j
  map_add' v w := by ext j; simp only [Pi.add_apply]; ring
  map_smul' c v := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
@[simp] theorem radialLinearProjection_cons {n : ℕ} (p x : Point n) :
    radialLinearProjection p (Fin.cons 1 x) = x-p := by
  ext j
  simp [radialLinearProjection]
theorem radialLinearProjection_surjective {n : ℕ} (p : Point n) :
    Function.Surjective (radialLinearProjection p) := by
  intro x
  refine ⟨Fin.cons 0 x, ?_⟩
  ext j
  simp [radialLinearProjection]
theorem radialLinearProjection_kernel {n : ℕ} (p : Point n) :
    LinearMap.ker (radialLinearProjection p) = (affineEmbedding p).submodule := by
  rw [affineEmbedding, Projectivization.submodule_mk]
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨v 0, ?_⟩
    ext j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      have h := congrFun hv j
      exact (sub_eq_zero.mp h).symm
  · rintro ⟨c, rfl⟩
    ext j
    simp [radialLinearProjection, Pi.smul_apply, smul_eq_mul]
theorem linearPullback_eval {n m : ℕ} (φ : LinearProjection n m) (F : Poly m) (v : Point n) :
    MvPolynomial.eval v (linearPullback φ F) = MvPolynomial.eval (φ v) F := by
  change MvPolynomial.aeval v (MvPolynomial.aeval (linearCoordinate φ) F) = _
  rw [MvPolynomial.comp_aeval_apply]
  have hcoords : (fun j => MvPolynomial.aeval v (linearCoordinate φ j)) = φ v := by
    funext j
    exact linearCoordinate_eval φ v j
  rw [hcoords, MvPolynomial.aeval_eq_eval]
theorem affineEmbedding_mem_closure {n : ℕ} (X : AffineVariety n) (x : Point n) :
    affineEmbedding x ∈ (projectiveClosure X).points ↔ x ∈ X.points := by
  change affineEmbedding x ∈ projectiveClosure X ↔ x ∈ X
  rw [← (projectiveClosure X).chart_mem_iff (affineEmbedding x) 0
    (chartCoordinates_affineEmbedding x).2, projectiveClosure_chart_zero,
    (chartCoordinates_affineEmbedding x).1]
theorem affineEmbedding_injective {n : ℕ} :
    Function.Injective (affineEmbedding (n := n)) := by
  intro x y h
  have hh := congrArg (chartCoordinates 0) h
  simpa only [(chartCoordinates_affineEmbedding x).1,
    (chartCoordinates_affineEmbedding y).1] using hh
theorem affineEmbedding_chartCoordinates {n : ℕ} (q : ProjectivePoint (n+1))
    (hq : q.rep 0 ≠ 0) : affineEmbedding (chartCoordinates 0 q) = q := by
  rw [← Projectivization.mk_rep q]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨(q.rep 0)⁻¹, ?_⟩
  ext j
  cases j using Fin.cases with
  | zero => simp [Pi.smul_apply, smul_eq_mul, hq]
  | succ j => simp [chartCoordinates, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
theorem radialLinearProjection_embedding_nonzero {n : ℕ} (p x : Point n) :
    radialLinearProjection p (affineEmbedding x).rep ≠ 0 ↔ x ≠ p := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
    (Fin.cons (α := fun _ => ℂ) (1 : ℂ) x) (by
      intro hz
      have h0 := congrFun hz (0 : Fin (n+1))
      exact one_ne_zero (by simpa only [Fin.cons_zero, Pi.zero_apply] using h0))
  change (u : ℂ) • Fin.cons (1 : ℂ) x = (affineEmbedding x).rep at hu
  rw [← hu, map_smul, radialLinearProjection_cons]
  simp [Units.ne_zero u, sub_ne_zero]
theorem projectiveMap_radial {n : ℕ} (p x : Point n) (hx : x ≠ p)
    (hφ : radialLinearProjection p (affineEmbedding x).rep ≠ 0) :
    projectiveMap (radialLinearProjection p) (affineEmbedding x) hφ = radialProjection p x hx := by
  obtain ⟨hv, he⟩ := projectiveMap_embedding_data (radialLinearProjection p) x hφ
  simpa only [radialLinearProjection_cons, radialProjection] using he
theorem radial_projective_image {n : ℕ} (X : AffineVariety n) (p : Point n)
    (hactual : ∃ x ∈ X.points, x ≠ p) :
    projectiveImage (radialLinearProjection p) (projectiveClosure X) = radialImage p X := by
  let φ := radialLinearProjection p
  let Y := radialImage p X
  let T : Set (ProjectivePoint n) :=
    {z | ∃ v : Point (n+1), ∃ hv : v ≠ 0,
      Projectivization.mk ℂ v hv ∈ projectiveClosure X ∧
      ∃ hφ : φ v ≠ 0, Projectivization.mk ℂ (φ v) hφ = z}
  have hrad : {z | ∃ x ∈ X.points, ∃ hx : x ≠ p, radialProjection p x hx = z} ⊆ T := by
    rintro z ⟨x, hx, hxne, rfl⟩
    have hv : Fin.cons (α := fun _ => ℂ) (1 : ℂ) x ≠ 0 := by
      intro hz
      have h0 := congrFun hz (0 : Fin (n+1))
      exact one_ne_zero (by simpa only [Fin.cons_zero, Pi.zero_apply] using h0)
    refine ⟨Fin.cons 1 x, hv, (affineEmbedding_mem_closure X x).mpr hx,
      by simpa only [φ, radialLinearProjection_cons] using sub_ne_zero.mpr hxne, ?_⟩
    simp only [φ, radialLinearProjection_cons, radialProjection]
  obtain ⟨x₀, hx₀, hx₀ne⟩ := hactual
  have hY0 : (0 : Point n) ∈ Y.affineCone.points := by
    have hz : radialProjection p x₀ hx₀ne ∈ Y.points :=
      ProjectiveVariety.subset_closure _ ⟨x₀, hx₀, hx₀ne, rfl⟩
    have hvec : x₀-p ∈ Y.affineCone.points :=
      (Y.mem_points_mk_iff _ (sub_ne_zero.mpr hx₀ne)).mp hz
    simpa using cone_smul_mem Y (x₀-p) hvec 0
  have hpull (G : Poly n) (d : ℕ) (hG : G.IsHomogeneous d) (hGY : G ∈ Y.ideal) :
      linearPullback φ G ∈ (projectiveClosure X).ideal := by
    have hhom : (linearPullback φ G).IsHomogeneous d := by
      change (MvPolynomial.aeval (linearCoordinate φ) G).IsHomogeneous d
      simpa only [one_mul] using hG.aeval (linearCoordinate φ) (linearCoordinate_homogeneous φ)
    apply (projectiveClosure_homogeneous_mem X _ hhom).mpr
    rw [← X.vanishingIdeal_points]
    intro x hx
    change MvPolynomial.aeval x
      (MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X) (linearPullback φ G)) = 0
    rw [MvPolynomial.comp_aeval_apply]
    have hcoords : (fun j => MvPolynomial.aeval x
        (Fin.cons (α := fun _ => Poly n) 1 MvPolynomial.X j)) = Fin.cons (1 : ℂ) x := by
      funext j
      cases j using Fin.cases <;> simp
    rw [hcoords, MvPolynomial.aeval_eq_eval, linearPullback_eval]
    change MvPolynomial.eval (radialLinearProjection p (Fin.cons 1 x)) G = 0
    rw [radialLinearProjection_cons]
    by_cases hxne : x = p
    · subst x
      simpa using hY0 G hGY
    · have hz : radialProjection p x hxne ∈ Y.points :=
        ProjectiveVariety.subset_closure _ ⟨x, hx, hxne, rfl⟩
      exact hz (x-p) (sub_ne_zero.mpr hxne) rfl G hGY
  have hT : T ⊆ Y.points := by
    rintro z ⟨v, hv, hvX, hφ, rfl⟩
    apply (Y.mem_points_mk_iff _ hφ).mpr
    intro F hF
    rw [← MvPolynomial.sum_homogeneousComponent F]
    simp only [map_sum, MvPolynomial.aeval_eq_eval]
    apply Finset.sum_eq_zero
    intro d hd
    have hcomp := MvPolynomial.homogeneousComponent_mem_of_mem Y.isHomogeneous hF d
    have hmem := hpull _ d (MvPolynomial.homogeneousComponent_isHomogeneous d F) hcomp
    have hz := hvX v hv rfl (linearPullback φ (MvPolynomial.homogeneousComponent d F)) hmem
    simpa only [MvPolynomial.aeval_eq_eval, linearPullback_eval] using hz
  apply ProjectiveVariety.ext
  apply le_antisymm
  · exact MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) (by
      intro v hv
      exact ⟨hv.1, hrad hv.2⟩)
  · change Y.ideal ≤ ProjectiveVariety.vanishingIdeal T
    rw [← Y.vanishingIdeal_points]
    exact MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) (by
      intro v hv
      exact ⟨hv.1, hT hv.2⟩)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RayPolynomialSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
def rayPolynomial {n : ℕ} (p v : Point n) (f : Poly n) : Polynomial ℂ :=
  let T := OAI.PiExponent.WeightedBezout.translationEquiv p f
  ∑ j ∈ Finset.range (T.totalDegree+1),
    Polynomial.monomial j (MvPolynomial.eval v (MvPolynomial.homogeneousComponent j T))
theorem rayPolynomial_eval {n : ℕ} (p v : Point n) (f : Poly n) (t : ℂ) :
    (rayPolynomial p v f).eval t = MvPolynomial.eval (p + t • v) f := by
  rw [← separator_translation_eval p (t • v) f]
  unfold rayPolynomial
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (OAI.PiExponent.WeightedBezout.translationEquiv p f)]
  simp only [map_sum, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Bridges.homogeneous_eval_smul _ (MvPolynomial.homogeneousComponent_isHomogeneous j _)]
  ring
theorem rayPolynomial_coeff {n : ℕ} (p v : Point n) (f : Poly n) (j : ℕ)
    (hj : j ≤ (OAI.PiExponent.WeightedBezout.translationEquiv p f).totalDegree) :
    (rayPolynomial p v f).coeff j = MvPolynomial.eval v
      (MvPolynomial.homogeneousComponent j (OAI.PiExponent.WeightedBezout.translationEquiv p f)) := by
  simp only [rayPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  simp [Finsupp.single_apply, Nat.lt_succ_iff, hj]
theorem rayPolynomial_degree_translated {n : ℕ} (p v : Point n) (f : Poly n) :
    (rayPolynomial p v f).natDegree ≤
      (OAI.PiExponent.WeightedBezout.translationEquiv p f).totalDegree := by
  unfold rayPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  apply le_trans (Polynomial.natDegree_monomial_le _)
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
theorem rayPolynomial_degree {n : ℕ} (p v : Point n) (f : Poly n) :
    (rayPolynomial p v f).natDegree ≤ f.totalDegree :=
  (rayPolynomial_degree_translated p v f).trans (separator_translation_degree p f)
theorem ray_nonzero_principal_open {n : ℕ} (p : Point n) (Y : AffineVariety n)
    (f : Poly n) (hzero : f ∈ Y.ideal)
    (hproper : ∃ y ∈ Y.points, ∃ t : ℂ, MvPolynomial.eval (p + t • (y-p)) f ≠ 0) :
    ∃ (H : Poly n) (e : ℕ), H.IsHomogeneous e ∧ H ∉ (radialImage p Y).ideal ∧
      ∀ z : ProjectivePoint n, MvPolynomial.eval z.rep H ≠ 0 →
        rayPolynomial p z.rep f ≠ 0 := by
  obtain ⟨y, hy, t, hnonzero⟩ := hproper
  have hyne : y ≠ p := by
    intro h
    subst y
    apply hnonzero
    simpa [MvPolynomial.aeval_eq_eval] using hy f hzero
  have hQne : rayPolynomial p (y-p) f ≠ 0 := by
    intro h
    apply hnonzero
    rw [← rayPolynomial_eval, h]
    simp
  obtain ⟨j, hj⟩ : ∃ j, (rayPolynomial p (y-p) f).coeff j ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hQne (Polynomial.ext (fun j => by simpa using hn j))
  have hjdeg : j ≤ (OAI.PiExponent.WeightedBezout.translationEquiv p f).totalDegree :=
    (Polynomial.le_natDegree_of_ne_zero hj).trans (rayPolynomial_degree_translated p (y-p) f)
  let H := MvPolynomial.homogeneousComponent j (OAI.PiExponent.WeightedBezout.translationEquiv p f)
  have hyH : MvPolynomial.eval (y-p) H ≠ 0 := by
    simpa only [rayPolynomial_coeff p (y-p) f j hjdeg] using hj
  refine ⟨H, j, MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_, ?_⟩
  · intro hH
    change H ∈ MvPolynomial.vanishingIdeal ℂ (ProjectiveVariety.nonzeroRepresentatives
      {z | ∃ x ∈ Y.points, ∃ hx : x ≠ p, radialProjection p x hx = z}) at hH
    have hyrep : y-p ∈ ProjectiveVariety.nonzeroRepresentatives
        {z | ∃ x ∈ Y.points, ∃ hx : x ≠ p, radialProjection p x hx = z} :=
      ⟨sub_ne_zero.mpr hyne, y, hy, hyne, rfl⟩
    apply hyH
    simpa only [MvPolynomial.aeval_eq_eval] using hH (y-p) hyrep
  · intro z hz hQ
    have hcoeff := rayPolynomial_coeff p z.rep f j hjdeg
    rw [hQ, Polynomial.coeff_zero] at hcoeff
    exact hz hcoeff.symm
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RadialRootCountSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
def rayParameter {n : ℕ} (p : Point n) (z : ProjectivePoint n) (x : Point n) : ℂ :=
  (x (chartIndex z) - p (chartIndex z)) / z.rep (chartIndex z)
theorem radial_fiber_parameter {n : ℕ} (p : Point n) (z : ProjectivePoint n)
    (V : AffineVariety n) (x : Point n) (hx : x ∈ radialFiber p V z) :
    x = p + rayParameter p z x • z.rep := by
  obtain ⟨hxV, hxne, hproj⟩ := hx
  have heq : Projectivization.mk ℂ (x-p) (sub_ne_zero.mpr hxne) =
      Projectivization.mk ℂ z.rep z.rep_nonzero := by
    simpa only [radialProjection, Projectivization.mk_rep] using hproj
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp heq
  have hxline : x = p + c • z.rep := by
    ext i
    have h := congrFun hc i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -h
  have hparam : rayParameter p z x = c := by
    rw [rayParameter, hxline]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [chartIndex_nonzero z]
    ring
  rwa [hparam]
theorem radial_fiber_sum_le_ray_degree {n : ℕ} (J : AffineFamily.Family n)
    (p : Point n) (z : ProjectivePoint n) (f : Poly n)
    (hzero : ∀ V ∈ J, f ∈ V.ideal)
    (hfinite : ∀ V ∈ J, (radialFiber p V z).Finite)
    (hdisjoint : ∀ V ∈ J, ∀ W ∈ J, V ≠ W → Disjoint (radialFiber p V z) (radialFiber p W z))
    (hQne : rayPolynomial p z.rep f ≠ 0) :
    ∑ V ∈ J, (radialFiber p V z).ncard ≤ f.totalDegree := by
  let S : Set (Point n) := ⋃ V : J, radialFiber p V.val z
  let Q := rayPolynomial p z.rep f
  let T : Set ℂ := {t | Q.eval t = 0}
  have hT : T.Finite := Polynomial.finite_setOfPred_isRoot hQne
  have hS_card : S.ncard = ∑ V ∈ J, (radialFiber p V z).ncard := by
    have h := Set.ncard_iUnion_of_finite (fun V : J => hfinite V.val V.property)
      (fun V W hne => hdisjoint V.val V.property W.val W.property
        (fun he => hne (Subtype.ext he)))
    rw [finsum_eq_sum_of_fintype] at h
    exact h.trans (Finset.sum_coe_sort J (fun V => (radialFiber p V z).ncard))
  have hmaps : ∀ x ∈ S, rayParameter p z x ∈ T := by
    intro x hx
    obtain ⟨V, hxV⟩ := Set.mem_iUnion.mp hx
    change Q.eval (rayParameter p z x) = 0
    rw [rayPolynomial_eval, ← radial_fiber_parameter p z V.val x hxV]
    simpa only [MvPolynomial.aeval_eq_eval] using hxV.1 f (hzero V.val V.property)
  have hinj : Set.InjOn (rayParameter p z) S := by
    intro x hx y hy he
    obtain ⟨V, hxV⟩ := Set.mem_iUnion.mp hx
    obtain ⟨W, hyW⟩ := Set.mem_iUnion.mp hy
    rw [radial_fiber_parameter p z V.val x hxV, radial_fiber_parameter p z W.val y hyW, he]
  have hTdegree : T.ncard ≤ Q.natDegree := by
    rw [Set.ncard_eq_toFinset_card T hT]
    apply Polynomial.card_le_degree_of_subset_roots
    intro t ht
    exact (Polynomial.mem_roots hQne).2 (hT.mem_toFinset.mp ht)
  rw [← hS_card]
  exact (Set.ncard_le_ncard_of_injOn (rayParameter p z) hmaps hinj hT).trans
    (hTdegree.trans (rayPolynomial_degree p z.rep f))
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.PrincipalPointIsolationSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
theorem pointIdeal_span_coordinates {n : ℕ} (x : Point n) :
    pointIdeal x = Ideal.span (Set.range (fun i : Fin n => MvPolynomial.X i - MvPolynomial.C (x i))) := by
  have he : pointIdeal x = OAI.PiExponent.WeightedBezout.pointIdeal x := by
    ext f
    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    rfl
  rw [he, OAI.PiExponent.WeightedBezout.pointIdeal_eq_span]
theorem point_minimal_of_principal_finite_locus {n : ℕ} (I : Ideal (Poly n))
    (x : Point n) (hx : x ∈ MvPolynomial.zeroLocus ℂ I) (g : Poly n)
    (hgx : MvPolynomial.eval x g ≠ 0)
    (hfinite : {y : Point n | y ∈ MvPolynomial.zeroLocus ℂ I ∧ MvPolynomial.eval y g ≠ 0}.Finite) :
    pointIdeal x ∈ I.minimalPrimes := by
  have hxI : I ≤ pointIdeal x := by
    intro f hf
    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    exact hx f hf
  refine ⟨⟨(pointIdeal_isMaximal x).isPrime, hxI⟩, ?_⟩
  intro Q hQ hQx
  letI : Q.IsPrime := hQ.1
  have hgQ : g ∉ Q := by
    intro h
    exact hgx (hQx h x (by simp))
  let T := hfinite.toFinset
  have hcoordinates (i : Fin n) : MvPolynomial.X i - MvPolynomial.C (x i) ∈ Q := by
    let F : Poly n := ∏ y ∈ T, (MvPolynomial.X i - MvPolynomial.C (y i))
    have hFg : F*g ∈ Q := by
      rw [← hQ.1.isRadical.radical, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) Q]
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro y hy
      change MvPolynomial.eval y (F*g) = 0
      rw [map_mul]
      by_cases hgy : MvPolynomial.eval y g = 0
      · rw [hgy, mul_zero]
      · have hyI : y ∈ MvPolynomial.zeroLocus ℂ I := fun f hf => hy f (hQ.2 hf)
        have hyT : y ∈ T := hfinite.mem_toFinset.mpr ⟨hyI, hgy⟩
        have hFy : MvPolynomial.eval y F = 0 := by
          simp only [F, map_prod]
          apply Finset.prod_eq_zero hyT
          simp
        rw [hFy, zero_mul]
    have hF : F ∈ Q := (hQ.1.mem_or_mem hFg).resolve_right hgQ
    obtain ⟨y, hyT, hyQ⟩ := Ideal.IsPrime.prod_mem_iff.mp hF
    have hycoord : x i = y i := by
      have hz := hQx hyQ x (by simp)
      exact sub_eq_zero.mp (by simpa using hz)
    simpa only [← hycoord] using hyQ
  rw [pointIdeal_span_coordinates]
  exact Ideal.span_le.mpr (by rintro f ⟨i,rfl⟩; exact hcoordinates i)
theorem minimal_point_principal_open {n : ℕ} (I : Ideal (Poly n)) (x : Point n)
    (hx : pointIdeal x ∈ I.minimalPrimes) :
    ∃ g : Poly n, MvPolynomial.eval x g ≠ 0 ∧
      ∀ y ∈ MvPolynomial.zeroLocus ℂ I, MvPolynomial.eval y g ≠ 0 → y = x := by
  let T := (I.finite_minimalPrimes_of_isNoetherianRing (Poly n)).toFinset.erase (pointIdeal x)
  have hw (Q : T) : ∃ f : Poly n, f ∈ Q.val ∧ f ∉ pointIdeal x := by
    have hQ : Q.val ∈ I.minimalPrimes :=
      (I.finite_minimalPrimes_of_isNoetherianRing (Poly n)).mem_toFinset.mp
        (Finset.mem_erase.mp Q.property).2
    have hne : Q.val ≠ pointIdeal x := (Finset.mem_erase.mp Q.property).1
    have hnot : ¬ Q.val ≤ pointIdeal x := by
      intro hle
      exact hne (le_antisymm hle (hx.2 hQ.1 hle))
    change ¬ ∀ f, f ∈ Q.val → f ∈ pointIdeal x at hnot
    push Not at hnot
    exact hnot
  choose f hf hnot using hw
  let g := ∏ Q : T, f Q
  have hg : g ∉ pointIdeal x := by
    intro h
    obtain ⟨Q, _, hQ⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hnot Q hQ
  have hgx : MvPolynomial.eval x g ≠ 0 := by
    simpa only [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_eq_eval] using hg
  refine ⟨g, hgx, ?_⟩
  intro y hy hgy
  have hyI : I ≤ pointIdeal y := by
    intro f hf
    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    exact hy f hf
  obtain ⟨Q, hQ, hQy⟩ := Ideal.exists_minimalPrimes_le hyI
  have he : Q = pointIdeal x := by
    by_contra hne
    let q : T := ⟨Q, Finset.mem_erase.mpr ⟨hne,
      (I.finite_minimalPrimes_of_isNoetherianRing (Poly n)).mem_toFinset.mpr hQ⟩⟩
    have hz : MvPolynomial.eval y (f q) = 0 := hQy (hf q) y (by simp)
    have hprod : (∏ Q : T, MvPolynomial.eval y (f Q)) ≠ 0 := by
      simpa only [g, map_prod] using hgy
    exact ((Finset.prod_ne_zero_iff.mp hprod) q (Finset.mem_univ _)) hz
  rw [he] at hQy
  funext i
  have hi : MvPolynomial.X i - MvPolynomial.C (x i) ∈ pointIdeal x := by
    simp [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff]
  have hz := hQy hi y (by simp)
  exact sub_eq_zero.mp (by simpa using hz)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.IsolatedPolynomialPreimageSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
def polynomialPoint {n m : ℕ} (a : Fin m → Poly n) (x : Point n) : Point m :=
  fun i => MvPolynomial.eval x (a i)
def polynomialPointPullback {n m : ℕ} (a : Fin m → Poly n) : Poly m →ₐ[ℂ] Poly n :=
  MvPolynomial.aeval a
theorem polynomialPointPullback_eval {n m : ℕ} (a : Fin m → Poly n) (x : Point n)
    (f : Poly m) :
    MvPolynomial.eval x (polynomialPointPullback a f) = MvPolynomial.eval (polynomialPoint a x) f := by
  change MvPolynomial.aeval x (MvPolynomial.aeval a f) =
    MvPolynomial.aeval (fun i => MvPolynomial.aeval x (a i)) f
  rw [MvPolynomial.comp_aeval_apply]
theorem polynomial_preimage_zeroLocus {n m : ℕ} (I : Ideal (Poly n))
    (K : Ideal (Poly m)) (a : Fin m → Poly n) (x : Point n) :
    x ∈ MvPolynomial.zeroLocus ℂ (I ⊔ K.map (polynomialPointPullback a).toRingHom) ↔
      x ∈ MvPolynomial.zeroLocus ℂ I ∧ polynomialPoint a x ∈ MvPolynomial.zeroLocus ℂ K := by
  constructor
  · intro hx
    refine ⟨fun f hf => hx f (Ideal.mem_sup_left hf), ?_⟩
    intro f hf
    have h := hx _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hf))
    change MvPolynomial.eval x (polynomialPointPullback a f) = 0 at h
    simpa only [polynomialPointPullback_eval, MvPolynomial.aeval_eq_eval] using h
  · rintro ⟨hx, hy⟩
    have hI : I ⊔ K.map (polynomialPointPullback a).toRingHom ≤ pointIdeal x := by
      apply sup_le
      · intro f hf
        rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff]
        exact hx f hf
      · rw [Ideal.map_le_iff_le_comap]
        intro f hf
        change polynomialPointPullback a f ∈ pointIdeal x
        rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff]
        change MvPolynomial.eval x (polynomialPointPullback a f) = 0
        rw [polynomialPointPullback_eval]
        exact hy f hf
    intro f hf
    have h := hI hf
    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff] at h
    exact h
theorem point_minimal_polynomial_preimage {n m : ℕ} (I : Ideal (Poly n))
    (K : Ideal (Poly m)) (a : Fin m → Poly n) (x : Point n)
    (hx : x ∈ MvPolynomial.zeroLocus ℂ I)
    (hcenter : pointIdeal (polynomialPoint a x) ∈ K.minimalPrimes)
    (g : Poly n) (hgx : MvPolynomial.eval x g ≠ 0)
    (hfinite : {z : Point n | z ∈ MvPolynomial.zeroLocus ℂ I ∧ MvPolynomial.eval z g ≠ 0 ∧
      polynomialPoint a z = polynomialPoint a x}.Finite) :
    pointIdeal x ∈ (I ⊔ K.map (polynomialPointPullback a).toRingHom).minimalPrimes := by
  obtain ⟨h, hhx, hopen⟩ := minimal_point_principal_open K (polynomialPoint a x) hcenter
  let J := I ⊔ K.map (polynomialPointPullback a).toRingHom
  let k := polynomialPointPullback a h * g
  have hxK : polynomialPoint a x ∈ MvPolynomial.zeroLocus ℂ K := by
    intro f hf
    have h := hcenter.le hf
    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff] at h
    exact h
  have hxJ : x ∈ MvPolynomial.zeroLocus ℂ J :=
    (polynomial_preimage_zeroLocus I K a x).mpr ⟨hx, hxK⟩
  have hkx : MvPolynomial.eval x k ≠ 0 := by
    simpa only [k, map_mul, polynomialPointPullback_eval, mul_ne_zero_iff] using And.intro hhx hgx
  apply point_minimal_of_principal_finite_locus J x hxJ k hkx
  apply hfinite.subset
  intro z hz
  obtain ⟨hzJ, hzk⟩ := hz
  obtain ⟨hzI, hzK⟩ := (polynomial_preimage_zeroLocus I K a z).mp hzJ
  have hzparts : MvPolynomial.eval (polynomialPoint a z) h ≠ 0 ∧ MvPolynomial.eval z g ≠ 0 := by
    simpa only [k, map_mul, polynomialPointPullback_eval, mul_ne_zero_iff] using hzk
  exact ⟨hzI, hzparts.2, hopen (polynomialPoint a z) hzK hzparts.1⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.Foundations.DegreeFacts
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace DegreeFacts
theorem exists_ker_not_ker {m : ℕ} {A B : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing B] [IsDomain B] [Algebra ℂ B]
    (ρ : Poly m →ₐ[ℂ] A) (π : Poly m →ₐ[ℂ] B) (hπ : Function.Surjective π)
    (h : Algebra.trdeg ℂ A < Algebra.trdeg ℂ B) :
    ∃ g : Poly m, ρ g = 0 ∧ π g ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let Kρ := RingHom.ker ρ
  let Kπ := RingHom.ker π
  haveI : Kρ.IsPrime := RingHom.ker_isPrime ρ
  haveI : Kπ.IsPrime := RingHom.ker_isPrime π
  have hle : Kρ ≤ Kπ := fun g hg => hcon g hg
  have hdim := GenericFiber.affineDimension_mono hle
  have hρ : (OAI.QuarticPowerFree.affineDimension Kρ : Cardinal) ≤ Algebra.trdeg ℂ A := by
    rw [GenericFiber.affineDimension_eq_trdeg]
    exact trdeg_le_of_injective (Ideal.kerLiftAlg ρ) (Ideal.kerLiftAlg_injective ρ)
  have hπ' : (OAI.QuarticPowerFree.affineDimension Kπ : Cardinal) = Algebra.trdeg ℂ B := by
    rw [GenericFiber.affineDimension_eq_trdeg]
    exact (Ideal.quotientKerAlgEquivOfSurjective hπ).trdeg_eq
  have hcast : (OAI.QuarticPowerFree.affineDimension Kπ : Cardinal) ≤
      (OAI.QuarticPowerFree.affineDimension Kρ : Cardinal) := by exact_mod_cast hdim
  exact absurd (lt_of_le_of_lt (hπ'.symm.le.trans (hcast.trans hρ)) h) (lt_irrefl _)
def freeSubst (a f : ℕ) (N : Ideal (Poly a)) : Poly (a + f) →ₐ[ℂ] MvPolynomial (Fin f) (Poly a ⧸ N) :=
  MvPolynomial.aeval (Fin.append (fun j : Fin a => MvPolynomial.C (Ideal.Quotient.mk N
    (MvPolynomial.X j))) (fun j : Fin f => MvPolynomial.X j))
theorem trdeg_freeExtension (a f : ℕ) (N : Ideal (Poly a)) [N.IsPrime] :
    Algebra.trdeg ℂ (MvPolynomial (Fin f) (Poly a ⧸ N)) =
      (OAI.QuarticPowerFree.affineDimension N : Cardinal) + f := by
  haveI h1 : FaithfulSMul ℂ (Poly a ⧸ N) :=
    (faithfulSMul_iff_algebraMap_injective ℂ (Poly a ⧸ N)).mpr (algebraMap ℂ _).injective
  haveI h2 : FaithfulSMul (Poly a ⧸ N) (MvPolynomial (Fin f) (Poly a ⧸ N)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (MvPolynomial.C_injective _ _)
  have h := trdeg_add_eq ℂ (Poly a ⧸ N) (A := MvPolynomial (Fin f) (Poly a ⧸ N))
  rw [MvPolynomial.trdeg_of_isDomain] at h
  rw [← h, ← GenericFiber.affineDimension_eq_trdeg]
  simp
def freeEval {a f : ℕ} (N : Ideal (Poly a)) (x : Point a)
    (hx : N ≤ RingHom.ker (MvPolynomial.aeval x : Poly a →ₐ[ℂ] ℂ).toRingHom) (t : Point f) :
    MvPolynomial (Fin f) (Poly a ⧸ N) →+* ℂ :=
  MvPolynomial.eval₂Hom (Ideal.Quotient.lift N (MvPolynomial.aeval x).toRingHom hx) t
theorem freeEval_freeSubst {a f : ℕ} (N : Ideal (Poly a)) (x : Point a)
    (hx : N ≤ RingHom.ker (MvPolynomial.aeval x : Poly a →ₐ[ℂ] ℂ).toRingHom) (t : Point f)
    (q : Poly (a + f)) :
    freeEval N x hx t (freeSubst a f N q) = MvPolynomial.aeval (Fin.append x t) q := by
  have hring : (freeEval N x hx t).comp (freeSubst a f N).toRingHom =
      (MvPolynomial.aeval (Fin.append x t) : Poly (a + f) →ₐ[ℂ] ℂ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [freeEval, freeSubst, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      rw [MvPolynomial.algebraMap_apply, MvPolynomial.eval₂_C, ← Ideal.Quotient.mk_algebraMap,
        Ideal.Quotient.lift_mk]
      simp
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [freeEval, freeSubst]
      · simp [freeEval, freeSubst]
  exact RingHom.congr_fun hring q
theorem exists_vanishing_on_parametrized_image {a f m k : ℕ} (J : Ideal (Poly a))
    (hJ : ∀ N : Ideal (Poly a), N.IsPrime → J ≤ N →
      OAI.QuarticPowerFree.affineDimension N ≤ k)
    (Φ : Fin m → Poly (a + f)) {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B]
    (π : Poly m →ₐ[ℂ] B) (hπ : Function.Surjective π)
    (hB : ((k + f : ℕ) : Cardinal) < Algebra.trdeg ℂ B) :
    ∃ g : Poly m, π g ≠ 0 ∧ ∀ x ∈ MvPolynomial.zeroLocus ℂ J, ∀ t : Point f,
      MvPolynomial.aeval (fun i => MvPolynomial.aeval (Fin.append x t) (Φ i)) g = 0 := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (Poly a) J
  let M := hfin.toFinset
  have hchoice : ∀ N ∈ M, ∃ g : Poly m,
      (MvPolynomial.aeval (fun i => freeSubst a f N (Φ i)) :
          Poly m →ₐ[ℂ] MvPolynomial (Fin f) (Poly a ⧸ N)) g = 0 ∧ π g ≠ 0 := by
    intro N hN
    have hNmin : N ∈ J.minimalPrimes := (Set.Finite.mem_toFinset _).mp hN
    haveI : N.IsPrime := hNmin.isPrime
    let ρ : Poly m →ₐ[ℂ] MvPolynomial (Fin f) (Poly a ⧸ N) :=
      MvPolynomial.aeval (fun i => freeSubst a f N (Φ i))
    refine exists_ker_not_ker (A := MvPolynomial (Fin f) (Poly a ⧸ N)) ρ π hπ ?_
    rw [trdeg_freeExtension]
    have hk := hJ N hNmin.isPrime hNmin.1.2
    refine lt_of_le_of_lt ?_ hB
    have : ((OAI.QuarticPowerFree.affineDimension N : ℕ) : Cardinal) + (f : Cardinal) =
        ((OAI.QuarticPowerFree.affineDimension N + f : ℕ) : Cardinal) := by push_cast; rfl
    rw [this]
    exact_mod_cast (by omega : OAI.QuarticPowerFree.affineDimension N + f ≤ k + f)
  let gs : Ideal (Poly a) → Poly m := fun N =>
    if hN : N ∈ M then Classical.choose (hchoice N hN) else 1
  refine ⟨∏ N ∈ M, gs N, ?_, ?_⟩
  · rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro N hN
    simp only [gs, dite_eq_left_of_eq_true (eq_true hN)]
    exact (Classical.choose_spec (hchoice N hN)).2
  · intro x hx t
    let mx : Ideal (Poly a) := RingHom.ker (MvPolynomial.aeval x : Poly a →ₐ[ℂ] ℂ).toRingHom
    have hmx : mx.IsPrime := RingHom.ker_isPrime _
    have hJx : J ≤ mx := fun q hq => (MvPolynomial.mem_zeroLocus_iff.mp hx) q hq
    obtain ⟨N, hNmin, hNx⟩ := Ideal.exists_minimalPrimes_le hJx
    have hN : N ∈ M := (Set.Finite.mem_toFinset _).mpr hNmin
    rw [map_prod]
    apply Finset.prod_eq_zero hN
    haveI : N.IsPrime := hNmin.isPrime
    have hspec := (Classical.choose_spec (hchoice N hN)).1
    simp only [gs, dite_eq_left_of_eq_true (eq_true hN)]
    have hcomp : (freeEval N x hNx t).comp
        ((MvPolynomial.aeval (fun i => freeSubst a f N (Φ i)) :
          Poly m →ₐ[ℂ] MvPolynomial (Fin f) (Poly a ⧸ N)).toRingHom) =
        (MvPolynomial.aeval (fun i => MvPolynomial.aeval (Fin.append x t) (Φ i)) :
          Poly m →ₐ[ℂ] ℂ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [freeEval, RingHom.coe_comp, Function.comp_apply,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
        rw [MvPolynomial.algebraMap_apply, MvPolynomial.eval₂_C, ← Ideal.Quotient.mk_algebraMap,
          Ideal.Quotient.lift_mk]
        simp
      · intro i
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
        exact freeEval_freeSubst N x hNx t (Φ i)
    have := RingHom.congr_fun hcomp (Classical.choose (hchoice N hN))
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    rw [← this, hspec, map_zero]
end DegreeFacts
end
end DistinctDistances
end

-- DistinctDistances.Bridges.PairFlatEnvelope
noncomputable section
namespace DistinctDistances.Bridges
noncomputable section
open scoped BigOperators Classical Matrix
open Reduction
variable {d : ℕ}
lemma card_skewIdx (d : ℕ) : Fintype.card (SkewIdx d) = Nat.choose d 2 := by
  classical
  change Fintype.card {ij : Fin d × Fin d // ij.1 < ij.2} = Nat.choose d 2
  rw [Fintype.card_subtype]
  simpa using (Fintype.card_product_filter_lt (α := Fin d))
def skewEmbed (ij : SkewIdx d) : SkewIdx (d + 1) :=
  ⟨(ij.1.1.castSucc, ij.1.2.castSucc), by simpa using ij.2⟩
def zIndex (d : ℕ) (ij : SkewIdx d) : Fin (Nat.choose d 2) :=
  Fin.cast (card_skewIdx d) ((Fintype.equivFin (SkewIdx d)) ij)
def zCoord (d : ℕ) (a : Fin (Nat.choose d 2)) : Fin (Fintype.card (SkewIdx (d + 1))) :=
  Fintype.equivFin (SkewIdx (d + 1))
    (skewEmbed ((Fintype.equivFin (SkewIdx d)).symm (Fin.cast (card_skewIdx d).symm a)))
def pointZ (t : Point (Nat.choose d 2)) : SkewIdx d → ℂ :=
  fun ij => t (zIndex d ij)
def zPoint (Z : SkewIdx d → ℂ) : Point (Nat.choose d 2) :=
  fun a => Z ((Fintype.equivFin (SkewIdx d)).symm (Fin.cast (card_skewIdx d).symm a))
lemma pointZ_zPoint (Z : SkewIdx d → ℂ) : pointZ (zPoint Z) = Z := by
  funext ij
  simp only [pointZ, zPoint, zIndex]
  rw [Fin.leftInverse_cast (card_skewIdx d), Equiv.symm_apply_apply]
lemma extendFirstNe {a : SkewIdx (d + 1)} (h : a.1.2 = Fin.last d) : a.1.1 ≠ Fin.last d :=
  ne_of_lt (show a.1.1 < Fin.last d by simpa [h] using a.2)
lemma extendElseNe (a : SkewIdx (d + 1)) : a.1.1 ≠ Fin.last d :=
  Fin.ne_of_lt (Fin.lt_of_lt_of_le a.2 (Fin.le_last _))
def extendPairFlatCoordinates (Z : SkewIdx d → ℂ) (c : Fin d → ℂ) (a : SkewIdx (d + 1)) : ℂ :=
  if h : a.1.2 = Fin.last d then
    c (a.1.1.castPred (extendFirstNe h))
  else
    Z ⟨(a.1.1.castPred (extendElseNe a), a.1.2.castPred h),
      (Fin.castPred_lt_castPred_iff (hi := extendElseNe a) (hj := h)).2 a.2⟩
lemma zBlock_extendPairFlatCoordinates (Z : SkewIdx d → ℂ) (c : Fin d → ℂ) :
    zBlock (extendPairFlatCoordinates Z c) = Z := by
  funext ij
  have hlast : (ij.1.2.castSucc : Fin (d + 1)) ≠ Fin.last d := (Fin.castSucc_lt_last ij.1.2).ne
  rw [zBlock, extendPairFlatCoordinates, dite_eq_right hlast]
  apply congrArg Z
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    rw [Fin.coe_castPred, Fin.val_castSucc]
  · apply Fin.ext
    rw [Fin.coe_castPred, Fin.val_castSucc]
lemma lastColumn_extendPairFlatCoordinates (Z : SkewIdx d → ℂ) (c : Fin d → ℂ) (i : Fin d) :
    extendPairFlatCoordinates Z c ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩ = c i := by
  rw [extendPairFlatCoordinates, dite_eq_left rfl]
  apply congrArg c
  apply Fin.ext
  rw [Fin.coe_castPred, Fin.val_castSucc]
lemma eq_extend_zBlock_lastColumn (z : SkewIdx (d + 1) → ℂ) :
    extendPairFlatCoordinates (zBlock z)
      (fun i => z ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩) = z := by
  funext a
  by_cases h : a.1.2 = Fin.last d
  · rw [extendPairFlatCoordinates, dite_eq_left h]
    apply congrArg z
    apply Subtype.ext
    apply Prod.ext
    · exact (Fin.castSucc_castPred a.1.1 (extendFirstNe h)).symm
    · exact h.symm
  · rw [extendPairFlatCoordinates, dite_eq_right h, zBlock]
    apply congrArg z
    apply Subtype.ext
    apply Prod.ext
    · exact (Fin.castSucc_castPred a.1.1 (extendElseNe a)).symm
    · exact (Fin.castSucc_castPred a.1.2 h).symm
def pairFlatLift (p q : RPoint d) (Z : SkewIdx d → ℂ) : SkewIdx (d + 1) → ℂ :=
  extendPairFlatCoordinates Z
    (cplx (pairHalfDiff p q) - (skewMatrix Z).mulVec (cplx (pairMid p q)))
lemma pairFlatLift_mem (p q : RPoint d) (Z : SkewIdx d → ℂ) :
    pairFlatLift p q Z ∈ pairFlat p q := by
  apply (mem_pairFlat_iff p q _).mpr
  unfold pairFlatLift
  rw [zBlock_extendPairFlatCoordinates]
  have hcols : (fun i : Fin d => extendPairFlatCoordinates Z
      (cplx (pairHalfDiff p q) - (skewMatrix Z).mulVec (cplx (pairMid p q)))
      ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩) =
      cplx (pairHalfDiff p q) - (skewMatrix Z).mulVec (cplx (pairMid p q)) := by
    funext i
    exact lastColumn_extendPairFlatCoordinates Z _ i
  rw [hcols]
  funext i
  simp [Pi.add_apply, Pi.sub_apply]
lemma mem_eq_pairFlatLift (p q : RPoint d) {z : SkewIdx (d + 1) → ℂ} (hz : z ∈ pairFlat p q) :
    z = pairFlatLift p q (zBlock z) := by
  have hc : (fun i : Fin d => z ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩) =
      cplx (pairHalfDiff p q) - (skewMatrix (zBlock z)).mulVec (cplx (pairMid p q)) := by
    funext i
    have hi := congrFun ((mem_pairFlat_iff p q z).mp hz) i
    rw [Pi.add_apply, add_comm] at hi
    rw [Pi.sub_apply]
    exact eq_sub_of_add_eq hi
  calc
    z = extendPairFlatCoordinates (zBlock z)
        (fun i => z ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩) :=
      (eq_extend_zBlock_lastColumn z).symm
    _ = extendPairFlatCoordinates (zBlock z)
        (cplx (pairHalfDiff p q) - (skewMatrix (zBlock z)).mulVec (cplx (pairMid p q))) :=
      congrArg _ hc
    _ = pairFlatLift p q (zBlock z) := rfl
def pairFlatPoint (p q : RPoint d) (t : Point (Nat.choose d 2)) :
    Point (Fintype.card (SkewIdx (d + 1))) :=
  skewToPoint (pairFlatLift p q (pointZ t))
lemma pairFlatPoint_zCoord (p q : RPoint d) (t : Point (Nat.choose d 2))
    (a : Fin (Nat.choose d 2)) :
    pairFlatPoint p q t (zCoord d a) = t a := by
  have hblock := congrFun
    (zBlock_extendPairFlatCoordinates (pointZ t)
      (cplx (pairHalfDiff p q) - (skewMatrix (pointZ t)).mulVec (cplx (pairMid p q))))
    ((Fintype.equivFin (SkewIdx d)).symm (Fin.cast (card_skewIdx d).symm a))
  simp only [zBlock] at hblock
  calc
    pairFlatPoint p q t (zCoord d a) =
        pairFlatLift p q (pointZ t) (skewEmbed
          ((Fintype.equivFin (SkewIdx d)).symm (Fin.cast (card_skewIdx d).symm a))) := by
      simp only [pairFlatPoint, skewToPoint, zCoord, Equiv.symm_apply_apply]
    _ = pointZ t ((Fintype.equivFin (SkewIdx d)).symm (Fin.cast (card_skewIdx d).symm a)) := hblock
    _ = t a := by
      simp only [pointZ, zIndex]
      rw [Equiv.apply_symm_apply, Fin.rightInverse_cast (card_skewIdx d)]
def skewMatrixPoly {m : ℕ} (Z : SkewIdx d → Poly m) : Matrix (Fin d) (Fin d) (Poly m) :=
  fun i j =>
    if h : i < j then Z ⟨(i, j), h⟩
    else if h' : j < i then -Z ⟨(j, i), h'⟩
    else 0
lemma aeval_skewMatrixPoly {m : ℕ} (t : Point m) (Z : SkewIdx d → Poly m) (i j : Fin d) :
    MvPolynomial.aeval t (skewMatrixPoly Z i j) =
      skewMatrix (fun ij => MvPolynomial.aeval t (Z ij)) i j := by
  unfold skewMatrixPoly skewMatrix
  split_ifs <;> simp
def extendPoly {m : ℕ} (Z : SkewIdx d → Poly m) (c : Fin d → Poly m) (a : SkewIdx (d + 1)) :
    Poly m :=
  if h : a.1.2 = Fin.last d then
    c (a.1.1.castPred (extendFirstNe h))
  else
    Z ⟨(a.1.1.castPred (extendElseNe a), a.1.2.castPred h),
      (Fin.castPred_lt_castPred_iff (hi := extendElseNe a) (hj := h)).2 a.2⟩
lemma aeval_extendPoly {m : ℕ} (t : Point m) (Z : SkewIdx d → Poly m) (c : Fin d → Poly m)
    (a : SkewIdx (d + 1)) :
    MvPolynomial.aeval t (extendPoly Z c a) =
      extendPairFlatCoordinates (fun ij => MvPolynomial.aeval t (Z ij))
        (fun i => MvPolynomial.aeval t (c i)) a := by
  unfold extendPoly extendPairFlatCoordinates
  split_ifs <;> rfl
def lastColumnPoly (p q : RPoint d) (i : Fin d) : Poly (Nat.choose d 2) :=
  MvPolynomial.C (cplx (pairHalfDiff p q) i) -
    ((skewMatrixPoly (fun ij => MvPolynomial.X (zIndex d ij))).mulVec
      (fun j => MvPolynomial.C (cplx (pairMid p q) j))) i
lemma aeval_lastColumnPoly (p q : RPoint d) (t : Point (Nat.choose d 2)) (i : Fin d) :
    MvPolynomial.aeval t (lastColumnPoly p q i) =
      (cplx (pairHalfDiff p q) -
        (skewMatrix (pointZ t)).mulVec (cplx (pairMid p q))) i := by
  have hrow : MvPolynomial.aeval t
      (((skewMatrixPoly (fun ij => MvPolynomial.X (zIndex d ij))).mulVec
        (fun j => MvPolynomial.C (cplx (pairMid p q) j))) i) =
      ((skewMatrix (pointZ t)).mulVec (cplx (pairMid p q))) i := by
    rw [Matrix.mulVec_apply_eq_sum, map_sum, Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_mul, MvPolynomial.aeval_C, aeval_skewMatrixPoly]
    have hfun : (fun ij =>
        MvPolynomial.aeval t (MvPolynomial.X (zIndex d ij) : Poly (Nat.choose d 2))) = pointZ t := by
      funext ij
      simp [pointZ, MvPolynomial.aeval_X]
    rw [hfun, Algebra.algebraMap_self_apply]
  rw [lastColumnPoly, map_sub, MvPolynomial.aeval_C, hrow, Pi.sub_apply,
    Algebra.algebraMap_self_apply]
def pairFlatCoordPoly (p q : RPoint d) (i : Fin (Fintype.card (SkewIdx (d + 1)))) :
    Poly (Nat.choose d 2) :=
  extendPoly (fun ij => MvPolynomial.X (zIndex d ij)) (lastColumnPoly p q)
    ((Fintype.equivFin (SkewIdx (d + 1))).symm i)
lemma aeval_pairFlatCoordPoly (p q : RPoint d) (t : Point (Nat.choose d 2))
    (i : Fin (Fintype.card (SkewIdx (d + 1)))) :
    MvPolynomial.aeval t (pairFlatCoordPoly p q i) = pairFlatPoint p q t i := by
  unfold pairFlatCoordPoly pairFlatPoint skewToPoint
  rw [aeval_extendPoly]
  refine congrArg₂ (fun Z c => extendPairFlatCoordinates Z c
      ((Fintype.equivFin (SkewIdx (d + 1))).symm i)) ?_ ?_
  · funext ij
    simp [pointZ, MvPolynomial.aeval_X]
  · funext j
    exact aeval_lastColumnPoly p q t j
lemma coordPoly_zCoord (p q : RPoint d) (a : Fin (Nat.choose d 2)) :
    pairFlatCoordPoly p q (zCoord d a) = MvPolynomial.X a := by
  apply MvPolynomial.funext
  intro t
  change MvPolynomial.aeval t (pairFlatCoordPoly p q (zCoord d a)) =
    MvPolynomial.aeval t (MvPolynomial.X a)
  rw [aeval_pairFlatCoordPoly, pairFlatPoint_zCoord, MvPolynomial.aeval_X]
def pairFlatPullback (p q : RPoint d) :
    Poly (Fintype.card (SkewIdx (d + 1))) →ₐ[ℂ] Poly (Nat.choose d 2) :=
  MvPolynomial.aeval (pairFlatCoordPoly p q)
lemma pairFlatPullback_rename (p q : RPoint d) :
    (pairFlatPullback p q).comp (MvPolynomial.rename (zCoord d)) =
      AlgHom.id ℂ (Poly (Nat.choose d 2)) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp only [AlgHom.comp_apply, AlgHom.coe_id, id_eq, pairFlatPullback,
    MvPolynomial.rename_X, MvPolynomial.aeval_X]
  exact coordPoly_zCoord p q a
lemma pairFlat_vanishingIdeal_eq_ker (p q : RPoint d) :
    MvPolynomial.vanishingIdeal ℂ (skewToPoint '' pairFlat p q) =
      RingHom.ker (pairFlatPullback p q).toRingHom := by
  ext f
  constructor
  · intro hf
    apply MvPolynomial.funext
    intro t
    change MvPolynomial.aeval t (pairFlatPullback p q f) = 0
    rw [pairFlatPullback, MvPolynomial.comp_aeval_apply]
    have hcoord : (fun i => MvPolynomial.aeval t (pairFlatCoordPoly p q i)) =
        pairFlatPoint p q t := by
      funext i
      exact aeval_pairFlatCoordPoly p q t i
    rw [hcoord]
    have hmem : pairFlatLift p q (pointZ t) ∈ pairFlat p q := pairFlatLift_mem p q (pointZ t)
    have hvan := (MvPolynomial.mem_vanishingIdeal_iff.mp hf)
      (skewToPoint (pairFlatLift p q (pointZ t))) ⟨_, hmem, rfl⟩
    simpa [pairFlatPoint] using hvan
  · intro hf x hx
    obtain ⟨z, hz, rfl⟩ := hx
    let t : Point (Nat.choose d 2) := zPoint (zBlock z)
    have ht : pairFlatPoint p q t = skewToPoint z := by
      rw [mem_eq_pairFlatLift p q hz, pairFlatPoint, pointZ_zPoint]
    rw [← ht]
    have h0 : MvPolynomial.aeval t (pairFlatPullback p q f) = 0 := by
      simpa [pairFlatPullback] using congrArg (MvPolynomial.aeval t) hf
    rw [pairFlatPullback, MvPolynomial.comp_aeval_apply] at h0
    have hcoord : (fun i => MvPolynomial.aeval t (pairFlatCoordPoly p q i)) =
        pairFlatPoint p q t := by
      funext i
      exact aeval_pairFlatCoordPoly p q t i
    rw [hcoord] at h0
    exact h0
lemma pairFlat_vanishingIdeal_prime (p q : RPoint d) :
    (MvPolynomial.vanishingIdeal ℂ (skewToPoint '' pairFlat p q)).IsPrime := by
  rw [pairFlat_vanishingIdeal_eq_ker]
  exact RingHom.ker_isPrime _
lemma zCoord_algebraicIndependent (p q : RPoint d)
    (I : Ideal (Poly (Fintype.card (SkewIdx (d + 1)))))
    (hI : I ≤ MvPolynomial.vanishingIdeal ℂ (skewToPoint '' pairFlat p q)) :
    AlgebraicIndependent ℂ
      (fun a : Fin (Nat.choose d 2) => Ideal.Quotient.mk I (MvPolynomial.X (zCoord d a))) := by
  rw [algebraicIndependent_iff]
  intro r hr
  have he : MvPolynomial.aeval
      (fun a => Ideal.Quotient.mk I (MvPolynomial.X (zCoord d a))) =
      (Ideal.Quotient.mkₐ ℂ I).comp (MvPolynomial.rename (zCoord d)) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp
  rw [he] at hr
  have hmem : MvPolynomial.rename (zCoord d) r ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hr
  have hker : pairFlatPullback p q (MvPolynomial.rename (zCoord d) r) = 0 := by
    have hvan := hI hmem
    rw [pairFlat_vanishingIdeal_eq_ker] at hvan
    exact hvan
  have hid := congrArg (fun φ : Poly (Nat.choose d 2) →ₐ[ℂ] Poly (Nat.choose d 2) => φ r)
    (pairFlatPullback_rename p q)
  simpa [hker] using hid.symm
def chooseBinomial (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((k.factorial : ℚ)⁻¹) *
    (ascPochhammer ℚ k).comp (Polynomial.X + Polynomial.C 1)
lemma chooseBinomial_natDegree (k : ℕ) : (chooseBinomial k).natDegree = k := by
  rw [chooseBinomial, Polynomial.natDegree_C_mul, Polynomial.natDegree_comp,
    ascPochhammer_natDegree, Polynomial.natDegree_X_add_C, mul_one]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
lemma chooseBinomial_eval (k T : ℕ) :
    (chooseBinomial k).eval (T : ℚ) = ((T + k).choose k : ℚ) := by
  rw [chooseBinomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
  have hinner : (Polynomial.X + Polynomial.C (1 : ℚ)).eval (T : ℚ) = ((T + 1 : ℕ) : ℚ) := by
    simp [Polynomial.eval_add, Polynomial.eval_X, Nat.cast_add]
  rw [hinner, ascPochhammer_nat_eq_natCast_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose]
  push_cast
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) _
lemma affineDimension_ge_of_independent_coordinates {n h : ℕ} (V : AffineVariety n)
    (j : Fin h → Fin n)
    (hj : AlgebraicIndependent ℂ (fun a => Ideal.Quotient.mk V.ideal (MvPolynomial.X (j a)))) :
    h ≤ V.dimension := by
  have hdeg := OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds (chooseBinomial h)
    V.hilbertPolynomial
    (Filter.Eventually.of_forall fun T => by
      rw [chooseBinomial_eval]
      exact_mod_cast Nat.zero_le ((T + h).choose h))
    (by
      filter_upwards [V.hilbert_eventually] with T hT
      rw [chooseBinomial_eval, ← hT]
      exact_mod_cast OAI.QuarticPowerFree.independent_coordinates_hilbert_lower V.ideal j hj T)
  rw [chooseBinomial_natDegree] at hdeg
  simpa [AffineVariety.dimension, AffineVariety.hilbertPolynomial,
    OAI.QuarticPowerFree.affineDimension] using hdeg
def envelopeComponents {n : ℕ} (T : Set (Point n)) (D : ℕ) : AffineFamily.Family n :=
  Finset.univ.image (fun W : (envelope T D).Component => W.variety)
lemma subset_envelope {n : ℕ} (T : Set (Point n)) (D : ℕ) : T ⊆ (envelope T D).points := by
  have hspan : Ideal.span {f : Poly n | f ∈ MvPolynomial.vanishingIdeal ℂ T ∧ f.totalDegree ≤ D} ≤
      MvPolynomial.vanishingIdeal ℂ T := by
    apply Ideal.span_le.mpr
    intro f hf
    exact hf.1
  rw [envelope, AffineVariety.points_ofIdeal]
  intro x hx f hf
  exact hspan hf x hx
lemma envelope_components_defined {n : ℕ} (T : Set (Point n)) (D : ℕ)
    (F : AffineFamily.Family n) (hF : F ⊆ envelopeComponents T D) :
    AffineFamily.ComponentsDefinedInDegree F D := by
  refine ⟨{f : Poly n | f ∈ MvPolynomial.vanishingIdeal ℂ T ∧ f.totalDegree ≤ D},
    (fun f hf => hf.2), ?_⟩
  intro V hV
  obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp (hF hV)
  change W.val ∈ (Ideal.span {f : Poly n |
    f ∈ MvPolynomial.vanishingIdeal ℂ T ∧ f.totalDegree ≤ D}).minimalPrimes
  simpa only [envelope, AffineVariety.ofIdeal, Ideal.radical_minimalPrimes] using W.property
lemma component_family_locus {n : ℕ} (V : AffineVariety n) :
    AffineFamily.locus (Finset.univ.image (fun W : V.Component => W.variety)) = V := by
  apply (AffineVariety.points_eq_iff _ _).mp
  rw [AffineFamily.points_locus, AffineVariety.points_components V]
  ext x
  simp
lemma pairFlat_in_component (p q : RPoint d) (E : AffineVariety (Fintype.card (SkewIdx (d + 1))))
    (hE : skewToPoint '' pairFlat p q ⊆ E.points) :
    ∃ C : E.Component, skewToPoint '' pairFlat p q ⊆ C.variety.points := by
  let S := skewToPoint '' pairFlat p q
  let I := MvPolynomial.vanishingIdeal ℂ S
  have hprime : I.IsPrime := pairFlat_vanishingIdeal_prime p q
  have hle : E.ideal ≤ I := by
    intro f hf x hx
    exact hE hx f hf
  obtain ⟨Q, hQ, hQI⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨⟨Q, hQ⟩, ?_⟩
  intro x hx f hf
  exact (MvPolynomial.mem_vanishingIdeal_iff.mp (hQI hf)) x hx
theorem pair_flat_envelope_carriers (d : ℕ) (W : Finset (RPoint d × RPoint d)) (D : ℕ) :
    ∃ F : AffineFamily.Family (Fintype.card (SkewIdx (d + 1))),
      (∀ V ∈ F, V.IsIrreducible) ∧ AffineFamily.ComponentsDefinedInDegree F D ∧
      AffineFamily.locus F = envelope (skewToPoint '' (⋃ x ∈ W, Reduction.pairFlat x.1 x.2)) D ∧
      ∀ x ∈ W, ∃ V ∈ F,
        skewToPoint '' Reduction.pairFlat x.1 x.2 ⊆ V.points ∧ Nat.choose d 2 ≤ V.dimension := by
  classical
  let T : Set (Point (Fintype.card (SkewIdx (d + 1)))) :=
    skewToPoint '' (⋃ x ∈ W, pairFlat x.1 x.2)
  let E := envelope T D
  let F : AffineFamily.Family (Fintype.card (SkewIdx (d + 1))) := envelopeComponents T D
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hV
    exact C.irreducible
  · exact envelope_components_defined T D F le_rfl
  · simpa [F, envelopeComponents, E] using component_family_locus E
  · intro x hx
    let S := skewToPoint '' pairFlat x.1 x.2
    have hST : S ⊆ T := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨w, Set.mem_iUnion₂.mpr ⟨x, hx, hw⟩, rfl⟩
    have hSE : S ⊆ E.points := hST.trans (subset_envelope T D)
    obtain ⟨C, hCS⟩ := pairFlat_in_component x.1 x.2 E hSE
    refine ⟨C.variety, Finset.mem_image_of_mem _ (Finset.mem_univ C), hCS, ?_⟩
    have hI : C.val ≤ MvPolynomial.vanishingIdeal ℂ S := by
      intro f hf z hz
      exact hCS hz f hf
    exact affineDimension_ge_of_independent_coordinates C.variety (zCoord d)
      (zCoord_algebraicIndependent x.1 x.2 C.val hI)
end
end DistinctDistances.Bridges
end

-- DistinctDistances.TrackE.RequestsRank
noncomputable section
namespace DistinctDistances.Request
open scoped BigOperators Classical
noncomputable section
theorem pair_flat_envelope_carriers (d : ℕ) (W : Finset (RPoint d × RPoint d)) (D : ℕ) :
    ∃ F : AffineFamily.Family (Fintype.card (SkewIdx (d + 1))),
      (∀ V ∈ F, V.IsIrreducible) ∧ AffineFamily.ComponentsDefinedInDegree F D ∧
      AffineFamily.locus F = envelope (skewToPoint '' (⋃ x ∈ W, Reduction.pairFlat x.1 x.2)) D ∧
      ∀ x ∈ W, ∃ V ∈ F,
        skewToPoint '' Reduction.pairFlat x.1 x.2 ⊆ V.points ∧ Nat.choose d 2 ≤ V.dimension :=
  Bridges.pair_flat_envelope_carriers d W D
end
end DistinctDistances.Request
end
