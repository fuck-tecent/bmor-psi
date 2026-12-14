import Mathlib
import Conjectures.Erdos.P1083.Part033

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackA.DividedDifferenceSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
private theorem totalDegree_le_add_of_disjoint {F : Type*} [Field F] {c : ℕ}
    (p q : FieldPoly c F) (h : Disjoint p.support q.support) :
    p.totalDegree ≤ (p+q).totalDegree := by
  apply totalDegree_le_of_support_subset
  have hh := support_sdiff_support_subset_support_add p q
  intro m hm
  exact hh (Finset.mem_sdiff.mpr ⟨hm, fun hq => Finset.disjoint_left.mp h hm hq⟩)
theorem divided_difference_exists {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {c : ℕ} (p : FieldPoly c F) (z : Fin c → A) :
    ∃ Q : Fin c → MvPolynomial (Fin c) A,
      (∀ i, Q i = 0 ∨ (Q i).totalDegree < p.totalDegree) ∧
      MvPolynomial.map (algebraMap F A) p - C (aeval z p) =
        ∑ i, Q i * (X i - C (z i)) := by
  induction p using MvPolynomial.induction_on'' with
  | C a =>
    refine ⟨0, by simp, ?_⟩
    simp
  | monomial_add a b f ha hb hf hm =>
    obtain ⟨Q, hQ, heQ⟩ := hm
    obtain ⟨T, hT, heT⟩ := hf
    have hdis := disjoint_support_monomial ha hb
    have hpdeg := totalDegree_le_add_of_disjoint (monomial a b) f hdis
    have hfdeg : f.totalDegree ≤ (monomial a b+f).totalDegree := by
      simpa only [add_comm] using totalDegree_le_add_of_disjoint f (monomial a b) hdis.symm
    refine ⟨fun i => Q i+T i, ?_, ?_⟩
    · intro i
      by_cases hi : Q i+T i = 0
      · exact Or.inl hi
      · right
        have hD : 0 < (monomial a b+f).totalDegree := by
          rcases hQ i with hQi | hQi
          · have hTi : T i ≠ 0 := by intro ht; exact hi (by rw [hQi, ht, add_zero])
            rcases hT i with ht | ht
            · exact False.elim (hTi ht)
            · omega
          · omega
        have hQi : (Q i).totalDegree ≤ (monomial a b+f).totalDegree-1 := by
          rcases hQ i with hqi | hqi
          · simp [hqi]
          · omega
        have hTi : (T i).totalDegree ≤ (monomial a b+f).totalDegree-1 := by
          rcases hT i with hti | hti
          · simp [hti]
          · omega
        have hsum := (totalDegree_add (Q i) (T i)).trans (max_le hQi hTi)
        change (Q i+T i).totalDegree < (monomial a b+f).totalDegree
        omega
    · simp only [map_add, C_add, add_mul, Finset.sum_add_distrib]
      rw [← heQ, ← heT]
      ring
  | mul_X p n hp =>
    by_cases hp0 : p = 0
    · subst p
      refine ⟨0, by simp, ?_⟩
      simp
    obtain ⟨Q, hQ, heQ⟩ := hp
    have hdeg : (p*X n).totalDegree = p.totalDegree+1 := by
      rw [totalDegree_mul_of_isDomain hp0 (X_ne_zero n), totalDegree_X]
    refine ⟨fun i => Q i * X n + if i=n then C (aeval z p) else 0, ?_, ?_⟩
    · intro i
      right
      have hQi : (Q i * X n).totalDegree ≤ p.totalDegree := by
        rcases hQ i with hqi | hqi
        · simp [hqi]
        · have hh := totalDegree_mul (Q i) (X n)
          have hX : (X n : MvPolynomial (Fin c) A).totalDegree ≤ 1 := by
            exact (isHomogeneous_X A n).totalDegree_le
          omega
      have hconst : (if i=n then C (aeval z p) else (0 : MvPolynomial (Fin c) A)).totalDegree = 0 := by
        split_ifs <;> simp only [totalDegree_C, totalDegree_zero]
      have hh := totalDegree_add (Q i*X n) (if i=n then C (aeval z p) else 0)
      rw [hconst] at hh
      change (Q i*X n + if i=n then C (aeval z p) else 0).totalDegree < (p*X n).totalDegree
      rw [hdeg]
      omega
    · simp only [map_mul, map_X, aeval_X]
      have hs : (∑ i, (Q i * X n + if i=n then C (aeval z p) else 0) * (X i-C (z i))) =
          (∑ i, Q i*(X i-C (z i))) * X n + C (aeval z p)*(X n-C (z n)) := by
        simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hs, ← heQ]
      ring
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.SeparatorAlgebraSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
theorem scalar_separator_from_algebra {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {c : ℕ} (p : MvPolynomial (Fin c) A) (D : ℕ) (hp : p.totalDegree ≤ D)
    (z : FieldPoint c F) (hz : eval (fun i => algebraMap F A (z i)) p ≠ 0)
    (T : Set (FieldPoint c F))
    (hT : ∀ y ∈ T, y ≠ z → eval (fun i => algebraMap F A (y i)) p = 0) :
    ∃ s : FieldPoly c F, s.totalDegree ≤ D ∧ eval z s = 1 ∧
      ∀ y ∈ T, y ≠ z → eval y s = 0 := by
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one F hz
  let s : FieldPoly c F := ∑ m ∈ p.support, monomial m (ℓ (p.coeff m))
  have hdegree : s.totalDegree ≤ D := by
    apply totalDegree_finsetSum_le
    intro m hm
    exact (totalDegree_monomial_le m _).trans ((le_totalDegree hm).trans hp)
  have heval (y : FieldPoint c F) : eval y s = ℓ (eval (fun i => algebraMap F A (y i)) p) := by
    conv_rhs => rw [p.as_sum]
    simp only [s, map_sum, eval_monomial]
    apply Finset.sum_congr rfl
    intro m _
    have hprod : m.prod (fun i e => algebraMap F A (y i)^e) =
        algebraMap F A (m.prod (fun i e => y i^e)) := by
      simp only [map_finsuppProd, map_pow]
    rw [hprod, mul_comm (p.coeff m)]
    rw [← Algebra.smul_def, ℓ.map_smul]
    simp only [smul_eq_mul, mul_comm]
  refine ⟨s, hdegree, ?_, ?_⟩
  · rw [heval, hℓ]
  · intro y hy hne
    rw [heval, hT y hy hne, map_zero]
theorem polynomial_matrix_det_degree_le {R : Type*} [CommRing R] {c a : ℕ}
    (Q : Matrix (Fin a) (Fin a) (MvPolynomial (Fin c) R)) (L : ℕ)
    (hQ : ∀ i j, (Q i j).totalDegree ≤ L) :
    Q.det.totalDegree ≤ a*L := by
  rw [Matrix.det_apply]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro e _
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum (fun i _ => hQ (e i) i)).trans_eq (by simp)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.SeparatorMatrixSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
theorem separator_from_divided_matrix {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    (c B : ℕ) (f : Fin c → FieldPoly c F) (u t : Fin c → R)
    (Q : Matrix (Fin c) (Fin c) (MvPolynomial (Fin c) R))
    (hdegree : ∀ i j, (Q i j).totalDegree ≤ B)
    (hdiv : ∀ i, MvPolynomial.map (algebraMap F R) (f i) - C (u i) =
      ∑ j, Q i j * (X j-C (t j)))
    (hsocle : (Q.map (eval (0 : Fin c → R))).det ∉ Ideal.span (Set.range u))
    (hunit : ∀ y : FieldPoint c F, y ≠ 0 → ∃ j, IsUnit (algebraMap F R (y j)-t j)) :
    ∃ s : FieldPoly c F, s.totalDegree ≤ c*B ∧ eval 0 s = 1 ∧
      ∀ y : FieldPoint c F, (∀ i, eval y (f i) = 0) → y ≠ 0 → eval y s = 0 := by
  let J := Ideal.span (Set.range u)
  let A := R ⧸ J
  let δ : MvPolynomial (Fin c) A := MvPolynomial.map (Ideal.Quotient.mk J) Q.det
  have hmapdeg : δ.totalDegree ≤ Q.det.totalDegree :=
    Finset.sup_mono (support_map_subset ..)
  have hδdeg : δ.totalDegree ≤ c*B :=
    hmapdeg.trans (polynomial_matrix_det_degree_le Q B hdegree)
  have hδeval (y : FieldPoint c F) :
      eval (fun i => algebraMap F A (y i)) δ =
        (Ideal.Quotient.mk J) (eval (fun i => algebraMap F R (y i)) Q.det) := by
    have hh := MvPolynomial.map_eval (Ideal.Quotient.mk J)
      (fun i => algebraMap F R (y i)) Q.det
    exact hh.symm
  have hzero : eval (fun i => algebraMap F A ((0 : FieldPoint c F) i)) δ ≠ 0 := by
    rw [hδeval]
    simp only [Pi.zero_apply, map_zero]
    rw [RingHom.map_det]
    exact fun hh => hsocle (Ideal.Quotient.eq_zero_iff_mem.mp hh)
  have hvanish (y : FieldPoint c F) (hy : ∀ i, eval y (f i) = 0) (hne : y ≠ 0) :
      eval (fun i => algebraMap F A (y i)) δ = 0 := by
    let ey : MvPolynomial (Fin c) R →+* R := eval (fun i => algebraMap F R (y i))
    let M : Matrix (Fin c) (Fin c) A := (Q.map ey).map (Ideal.Quotient.mk J)
    let v : Fin c → A := fun j => (Ideal.Quotient.mk J) (algebraMap F R (y j)-t j)
    have hu (i : Fin c) : (Ideal.Quotient.mk J) (u i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    have hf (i : Fin c) : ey (MvPolynomial.map (algebraMap F R) (f i)) = 0 := by
      change eval ((algebraMap F R) ∘ y) (MvPolynomial.map (algebraMap F R) (f i)) = 0
      rw [← MvPolynomial.map_eval, hy i, map_zero]
    have hM : Matrix.mulVec M v = 0 := by
      funext i
      have hh := congrArg (fun p => (Ideal.Quotient.mk J) (ey p)) (hdiv i)
      simp only [map_sub, map_sum, map_mul] at hh
      simp only [hf, ey, eval_X, eval_C, hu, map_zero, sub_self] at hh
      change (∑ j, (Ideal.Quotient.mk J) (ey (Q i j)) *
        (Ideal.Quotient.mk J) (algebraMap F R (y j)-t j)) = 0
      simpa only [map_sub, ey] using hh.symm
    obtain ⟨j, hj⟩ := hunit y hne
    have hv : v j ∈ nonZeroDivisors A :=
      (hj.map (Ideal.Quotient.mk J)).mem_nonZeroDivisors
    have hdet := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hM hv
    rw [hδeval, RingHom.map_det ey Q, RingHom.map_det]
    exact hdet
  obtain ⟨s, hsdeg, hsval, hszero⟩ := scalar_separator_from_algebra δ (c*B) hδdeg
    0 hzero {y : FieldPoint c F | ∀ i, eval y (f i) = 0}
      (fun y hy hne => hvanish y hy hne)
  exact ⟨s, hsdeg, hsval, fun y hy hne => hszero y hy hne⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.SeparatorOriginSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
theorem origin_isolated_separator {F : Type*} [Field F] [IsAlgClosed F]
    (c L : ℕ) (E : Set (FieldPoly c F)) (hE : ∀ f ∈ E, f.totalDegree ≤ L)
    (hmin : pointIdealOver (0 : FieldPoint c F) ∈ (Ideal.span E).minimalPrimes)
    (hsocle : ∀ (f : Fin c → OriginLocalRing c F)
      (Q : Matrix (Fin c) (Fin c) (OriginLocalRing c F)),
      Module.length (OriginLocalRing c F)
        (OriginLocalRing c F ⧸ Ideal.span (Set.range f)) < ⊤ →
      (∀ i, f i = ∑ j, Q i j *
        algebraMap (FieldPoly c F) (OriginLocalRing c F) (X j)) →
      Q.det ∉ Ideal.span (Set.range f)) :
    ∃ s : FieldPoly c F, s.totalDegree ≤ c*(L-1) ∧ eval 0 s = 1 ∧
      ∀ y ∈ zeroLocus F (Ideal.span E), y ≠ 0 → eval y s = 0 := by
  let R := OriginLocalRing c F
  letI : CommRing R :=
    { __ := (inferInstance : Ring R)
      mul_comm := fun a b => mul_comm a b }
  let t : Fin c → R := fun j => algebraMap (FieldPoly c F) R (X j)
  obtain ⟨f, hf, hfinite⟩ := origin_bounded_parameters c L E hE hmin
  let u : Fin c → R := fun i => algebraMap (FieldPoly c F) R (f i)
  have heval : aeval t = IsScalarTower.toAlgHom F (FieldPoly c F) R := by
    ext i
    simp [t]
  have hfi0 (i : Fin c) : eval (0 : FieldPoint c F) (f i) = 0 := by
    have hh := hmin.le (hf i).2
    have hzero := (MvPolynomial.mem_vanishingIdeal_singleton_iff 0 (f i)).mp hh
    simpa only [MvPolynomial.aeval_eq_eval] using hzero
  choose Q hdegree hdiff using fun i => divided_difference_exists (f i) t
  have hQdegree : ∀ i j, (Q i j).totalDegree ≤ L-1 := by
    intro i j
    rcases hdegree i j with hh | hh
    · simp [hh]
    · have hh' := (hf i).1
      omega
  have hdiv (i : Fin c) : MvPolynomial.map (algebraMap F R) (f i)-C (u i) =
      ∑ j, Q i j*(X j-C (t j)) := by
    simpa only [heval, IsScalarTower.toAlgHom_apply, u] using hdiff i
  let Q₀ : Matrix (Fin c) (Fin c) R := fun i j => eval (0 : Fin c → R) (Q i j)
  have hfmap (i : Fin c) : eval (0 : Fin c → R) (MvPolynomial.map (algebraMap F R) (f i)) = 0 := by
    have hh := MvPolynomial.map_eval (algebraMap F R) (0 : FieldPoint c F) (f i)
    rw [hfi0 i, map_zero] at hh
    have hfunc : (algebraMap F R) ∘ (0 : FieldPoint c F) = (0 : Fin c → R) := by
      funext i
      simp
    rw [hfunc] at hh
    exact hh.symm
  have hQ₀ (i : Fin c) : u i = ∑ j, Q₀ i j * t j := by
    have hh := congrArg (eval (0 : Fin c → R)) (hdiv i)
    simp only [map_sub, map_sum, map_mul, eval_C, eval_X, Pi.zero_apply,
      hfmap, zero_sub] at hh
    have hh' : -u i = -(∑ j, Q₀ i j * t j) := by
      calc
        -u i = ∑ j, eval (0 : Fin c → R) (Q i j) * -t j := hh
        _ = -(∑ j, Q₀ i j * t j) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j _
          exact mul_neg _ _
    exact neg_injective hh'
  have hdet := hsocle u Q₀ hfinite hQ₀
  have hunit : ∀ y : FieldPoint c F, y ≠ 0 → ∃ j, IsUnit (algebraMap F R (y j)-t j) := by
    intro y hy
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
      by_contra hh
      apply hy
      funext j
      exact not_not.mp (fun hj => hh ⟨j, hj⟩)
    have hraw : (C (y j)-X j : FieldPoly c F) ∉ pointIdealOver (0 : FieldPoint c F) := by
      rw [pointIdealOver, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simpa using hj
    have hmap : algebraMap (FieldPoly c F) R (C (y j)-X j) = algebraMap F R (y j)-t j := by
      rw [map_sub]
      rfl
    refine ⟨j, ?_⟩
    rw [← hmap]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff R
      (pointIdealOver (0 : FieldPoint c F)) _).mpr hraw
  obtain ⟨s, hsdegree, hsvalue, hszero⟩ := separator_from_divided_matrix
    c (L-1) f u t Q hQdegree hdiv hdet hunit
  refine ⟨s, hsdegree, hsvalue, ?_⟩
  intro y hy hne
  apply hszero y _ hne
  intro i
  exact (MvPolynomial.aeval_eq_eval y ▸ hy (f i) (hf i).2)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.SocleSupport
noncomputable section
namespace DistinctDistances.TrackA.Socle
noncomputable section
open scoped BigOperators
open IsLocalRing RingTheory.Sequence Matrix
section Abstract
variable {R : Type*} [CommRing R]
lemma ideal_smul_top (I : Ideal R) : (I • (⊤ : Submodule R R)) = I := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
lemma isRegular_iff_ideal (rs : List R) :
    IsRegular R rs ↔ IsWeaklyRegular R rs ∧ Ideal.ofList rs ≠ ⊤ := by
  rw [isRegular_iff, ideal_smul_top, ne_comm]
lemma isRegular_of_append {rs ss : List R} (h : IsRegular R (rs ++ ss)) : IsRegular R rs := by
  rw [isRegular_iff_ideal] at h ⊢
  refine ⟨((isWeaklyRegular_append_iff R rs ss).mp h.1).1, fun htop => h.2 ?_⟩
  rw [Ideal.ofList_append, htop, top_sup_eq]
lemma mem_of_mul_mem_of_isRegular {rs : List R} {x a : R} (h : IsRegular R (rs ++ [x]))
    (ha : x * a ∈ Ideal.ofList rs) : a ∈ Ideal.ofList rs := by
  have h1 := ((isWeaklyRegular_append_iff R rs [x]).mp h.toIsWeaklyRegular).2
  rw [isWeaklyRegular_singleton_iff] at h1
  have h2 := mem_of_isSMulRegular_quotient_of_smul_mem h1 (x := a)
    (by rw [ideal_smul_top, smul_eq_mul]; exact ha)
  rwa [ideal_smul_top] at h2
lemma mulVec_mem_span {m n : Type*} [Fintype n] (M : Matrix m n R) (w : n → R) (i : m) :
    (M *ᵥ w) i ∈ Ideal.span (Set.range w) := by
  simp only [Matrix.mulVec, dotProduct]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
lemma radical_le_maximalIdeal [IsLocalRing R] {I : Ideal R} (hI : I ≤ maximalIdeal R) :
    I.radical ≤ maximalIdeal R :=
  (maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr hI
lemma mem_minimalPrimes_of_radical_eq [IsLocalRing R] {I : Ideal R}
    (h : I.radical = maximalIdeal R) : maximalIdeal R ∈ I.minimalPrimes := by
  refine ⟨⟨(maximalIdeal.isMaximal R).isPrime, h ▸ Ideal.le_radical⟩, ?_⟩
  rintro q ⟨hq, hIq⟩ -
  rw [← h]
  exact hq.radical_le_iff.mpr hIq
lemma exists_generic_param [IsNoetherianRing R] [IsLocalRing R]
    {F : Type*} [Field F] [Infinite F] [Algebra F R] {k : ℕ}
    (J : Ideal R) (x : R) (z : Fin (k+1) → R)
    (hJx : (J ⊔ Ideal.span {x}).radical = maximalIdeal R)
    (hzm : ∀ j, z j ∈ maximalIdeal R)
    (hz : maximalIdeal R ≤ J ⊔ Ideal.span (Set.range z)) :
    ∃ μ : Fin (k+1) → F, μ ≠ 0 ∧
      (J ⊔ Ideal.span {∑ j, algebraMap F R (μ j) * z j}).radical = maximalIdeal R := by
  classical
  let φ : (Fin (k+1) → F) →ₗ[F] R := Fintype.linearCombination F z
  have hφ : ∀ μ, φ μ = ∑ j, algebraMap F R (μ j) * z j := by
    intro μ
    simp [φ, Fintype.linearCombination_apply, Algebra.smul_def]
  let S : Set (Ideal R) := J.minimalPrimes \ {maximalIdeal R}
  have hSfin : S.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing R J).sdiff
  let U : Ideal R → Submodule F (Fin (k+1) → F) := fun p => (p.restrictScalars F).comap φ
  let s : Finset (Submodule F (Fin (k+1) → F)) := insert ⊥ (hSfin.toFinset.image U)
  have hJm : J ≤ maximalIdeal R := le_sup_left.trans (hJx ▸ Ideal.le_radical)
  have htop : ⊤ ∉ s := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · exact bot_ne_top h.symm
    · obtain ⟨p, hp, hpU⟩ := Finset.mem_image.mp h
      rw [Set.Finite.mem_toFinset] at hp
      obtain ⟨hpmin, hpm⟩ := hp
      have hpprime : p.IsPrime := hpmin.1.1
      have hzp : ∀ j, z j ∈ p := by
        intro j
        have h1 : Pi.single j 1 ∈ U p := by rw [hpU]; trivial
        have h2 : φ (Pi.single j 1) ∈ p := h1
        simpa [hφ, Pi.single_apply] using h2
      have hmp : maximalIdeal R ≤ p := hz.trans
        (sup_le hpmin.1.2 (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hzp j)))
      exact hpm (Set.mem_singleton_iff.mpr
        (le_antisymm (IsLocalRing.le_maximalIdeal hpprime.ne_top) hmp))
  obtain ⟨μ, hμ⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (Subspace.biUnion_ne_univ_of_top_notMem htop)
  simp only [Set.mem_iUnion, not_exists] at hμ
  have hμbot : μ ≠ 0 := fun h0 => hμ ⊥ (Finset.mem_insert_self _ _) (by simp [h0])
  have hμp : ∀ p ∈ S, φ μ ∉ p := fun p hp hmem =>
    hμ (U p) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨p, hSfin.mem_toFinset.mpr hp, rfl⟩)) hmem
  refine ⟨μ, hμbot, ?_⟩
  rw [← hφ]
  apply le_antisymm
  · apply radical_le_maximalIdeal
    refine sup_le hJm ?_
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, hφ]
    exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (hzm j))
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro p ⟨hle, hp⟩
    by_contra hmp
    have hpm : p ≠ maximalIdeal R := fun h => hmp (h ▸ le_rfl)
    have hlt : p < maximalIdeal R :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) hpm
    have hm : maximalIdeal R ∈ (Ideal.span (insert x (J : Set R))).minimalPrimes := by
      apply mem_minimalPrimes_of_radical_eq
      rw [Ideal.span_insert, Ideal.span_eq, sup_comm]
      exact hJx
    have hpmin := Ideal.mem_minimalPrimes_span_of_mem_minimalPrimes_span_insert hlt x
      (J : Set R) hm (J : Set R) (fun y hy => hle (Ideal.mem_sup_left hy))
      (fun y hy => Ideal.le_radical (Ideal.subset_span (Set.mem_insert_of_mem _ hy)))
    rw [Ideal.span_eq] at hpmin
    exact hμp p ⟨hpmin, hpm⟩ (le_sup_right.trans hle (Ideal.mem_span_singleton_self _))
theorem socle_induction [IsNoetherianRing R] [IsLocalRing R]
    {F : Type*} [Field F] [Infinite F] [Algebra F R] (n : ℕ)
    (hL : ∀ (t : List R) (x : R), IsRegular R t → t.length < n →
      (Ideal.ofList (t ++ [x])).radical = maximalIdeal R → IsRegular R (t ++ [x])) :
    ∀ (k : ℕ) (ys : List R) (z f : Fin k → R) (Q : Matrix (Fin k) (Fin k) R),
      ys.length + k = n →
      (∀ i, f i - (Q *ᵥ z) i ∈ Ideal.ofList ys) →
      (∀ j, z j ∈ maximalIdeal R) →
      maximalIdeal R ≤ Ideal.ofList ys ⊔ Ideal.span (Set.range z) →
      IsRegular R (ys ++ List.ofFn f) →
      (Ideal.ofList (ys ++ List.ofFn f)).radical = maximalIdeal R →
      Q.det ∉ Ideal.ofList (ys ++ List.ofFn f) := by
  intro k
  induction k with
  | zero =>
    intro ys z f Q _ _ _ _ _ hrad hdet
    rw [Matrix.det_isEmpty] at hdet
    have htop : Ideal.ofList (ys ++ List.ofFn f) = ⊤ := (Ideal.eq_top_iff_one _).mpr hdet
    rw [htop, Ideal.radical_top] at hrad
    exact (maximalIdeal.isMaximal R).ne_top hrad.symm
  | succ k ih =>
    intro ys z f Q hlen hQ hzm hz hreg hrad hdet
    classical
    set t : List R := ys ++ List.ofFn (fun i : Fin k => f i.castSucc) with ht
    set J : Ideal R := Ideal.ofList t with hJ
    have hsplit : ys ++ List.ofFn f = t ++ [f (Fin.last k)] := by
      rw [List.ofFn_succ', List.concat_eq_append, List.append_assoc]
    rw [hsplit] at hreg hrad hdet
    have hJx : (J ⊔ Ideal.span {f (Fin.last k)}).radical = maximalIdeal R := by
      rw [← Ideal.ofList_singleton, ← Ideal.ofList_append]
      exact hrad
    have hys : Ideal.ofList ys ≤ J := by
      rw [hJ, ht, Ideal.ofList_append]
      exact le_sup_left
    have hfJ : ∀ i : Fin k, f i.castSucc ∈ J := fun i =>
      Ideal.subset_span (List.mem_append_right ys (List.mem_ofFn.mpr ⟨i, rfl⟩))
    obtain ⟨μ, hμ, hrad'⟩ := exists_generic_param (F := F) J (f (Fin.last k)) z hJx hzm
      (hz.trans (sup_le_sup_right hys _))
    set ℓ := ∑ j, algebraMap F R (μ j) * z j with hℓ
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hμ
    let v : Fin (k+1) → R := fun j => algebraMap F R (μ j)
    let D : Matrix (Fin (k+1)) (Fin (k+1)) R := (1 : Matrix _ _ R).updateRow j0 v
    have hDdet : D.det = algebraMap F R (μ j0) := by
      have hv : (∑ m, v m • (1 : Matrix (Fin (k+1)) (Fin (k+1)) R) m) = v := by
        ext j
        simp [Matrix.one_apply]
      have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (k+1)) (Fin (k+1)) R) j0 v
      rw [hv, Matrix.det_one, smul_eq_mul, mul_one] at h
      exact h
    have hDunit : IsUnit D.det := by
      rw [hDdet]
      exact (isUnit_iff_ne_zero.mpr (by simpa using hj0)).map (algebraMap F R)
    let z' : Fin (k+1) → R := D *ᵥ z
    have hz'0 : z' j0 = ℓ := by
      simp [z', D, v, hℓ, Matrix.mulVec, dotProduct, Matrix.updateRow_self]
    have hzz' : z = D⁻¹ *ᵥ z' := by
      simp only [z', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D hDunit, Matrix.one_mulVec]
    let Q' : Matrix (Fin (k+1)) (Fin (k+1)) R := Q * D⁻¹
    have hQz' : Q' *ᵥ z' = Q *ᵥ z := by
      simp only [Q', z', Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul D hDunit, Matrix.mul_one]
    let Q'' : Matrix (Fin k) (Fin k) R := Q'.submatrix Fin.castSucc j0.succAbove
    have hz'm : ∀ j, z' j ∈ maximalIdeal R := fun j =>
      (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hzm i)) (mulVec_mem_span D z j)
    have hIH1 : (ℓ :: ys).length + k = n := by
      simp only [List.length_cons]
      omega
    have hIH2 : ∀ i : Fin k, f i.castSucc - (Q'' *ᵥ fun j => z' (j0.succAbove j)) i ∈
        Ideal.ofList (ℓ :: ys) := by
      intro i
      have h1 := hQ i.castSucc
      rw [← hQz'] at h1
      simp only [Matrix.mulVec, dotProduct] at h1 ⊢
      rw [Fin.sum_univ_succAbove _ j0] at h1
      have e : f i.castSucc - ∑ j : Fin k, Q'' i j * z' (j0.succAbove j) =
          (f i.castSucc - (Q' i.castSucc j0 * z' j0 +
            ∑ j : Fin k, Q' i.castSucc (j0.succAbove j) * z' (j0.succAbove j))) +
          Q' i.castSucc j0 * ℓ := by
        rw [hz'0]
        simp only [Q'', Matrix.submatrix_apply]
        ring
      rw [e, Ideal.ofList_cons]
      exact Ideal.add_mem _ (Ideal.mem_sup_right h1)
        (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    have hIH4 : maximalIdeal R ≤ Ideal.ofList (ℓ :: ys) ⊔
        Ideal.span (Set.range fun j => z' (j0.succAbove j)) := by
      have hspan : Ideal.span (Set.range z') ≤ Ideal.ofList (ℓ :: ys) ⊔
          Ideal.span (Set.range fun j => z' (j0.succAbove j)) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [Ideal.ofList_cons]
        by_cases hi : i = j0
        · rw [hi, hz'0]
          exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
          exact Ideal.mem_sup_right (Ideal.subset_span ⟨i', rfl⟩)
      have hzspan : Ideal.span (Set.range z) ≤ Ideal.span (Set.range z') := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        rw [hzz']
        exact mulVec_mem_span _ _ _
      have hys' : Ideal.ofList ys ≤ Ideal.ofList (ℓ :: ys) := by
        rw [Ideal.ofList_cons]
        exact le_sup_right
      refine hz.trans (sup_le (hys'.trans le_sup_left) (hzspan.trans hspan))
    have hreg' : IsRegular R (ℓ :: t) := by
      have h1 := hL t ℓ (isRegular_of_append hreg)
        (by rw [ht, List.length_append, List.length_ofFn]; omega)
        (by rw [Ideal.ofList_append, Ideal.ofList_singleton]; exact hrad')
      exact IsLocalRing.isRegular_of_perm h1 List.perm_append_comm
    have hrad'' : (Ideal.ofList (ℓ :: t)).radical = maximalIdeal R := by
      rw [Ideal.ofList_cons, sup_comm]
      exact hrad'
    have hIH := ih (ℓ :: ys) (fun j => z' (j0.succAbove j)) (fun i => f i.castSucc) Q''
      hIH1 hIH2 (fun j => hz'm _) hIH4 hreg' hrad''
    have hadj : ∑ i, Q'.adjugate j0 i * (Q' *ᵥ z') i = Q'.det * ℓ := by
      have h : Q'.adjugate *ᵥ (Q' *ᵥ z') = Q'.det • z' := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      have h' := congrFun h j0
      rw [Pi.smul_apply, smul_eq_mul, hz'0] at h'
      exact h'
    have hcs : ∀ i : Fin k, (Q' *ᵥ z') i.castSucc ∈ J := by
      intro i
      have h1 : f i.castSucc - (Q' *ᵥ z') i.castSucc ∈ J := by
        rw [hQz']
        exact hys (hQ _)
      have e : (Q' *ᵥ z') i.castSucc =
          f i.castSucc - (f i.castSucc - (Q' *ᵥ z') i.castSucc) := by ring
      rw [e]
      exact J.sub_mem (hfJ i) h1
    have hlast : f (Fin.last k) - (Q' *ᵥ z') (Fin.last k) ∈ J := by
      rw [hQz']
      exact hys (hQ _)
    set a := Q'.adjugate j0 (Fin.last k) with ha
    have hmem : a * f (Fin.last k) - Q'.det * ℓ ∈ J := by
      rw [← hadj, Fin.sum_univ_castSucc]
      have e : a * f (Fin.last k) - (∑ i : Fin k, Q'.adjugate j0 i.castSucc *
            (Q' *ᵥ z') i.castSucc + Q'.adjugate j0 (Fin.last k) * (Q' *ᵥ z') (Fin.last k)) =
          a * (f (Fin.last k) - (Q' *ᵥ z') (Fin.last k)) -
            ∑ i : Fin k, Q'.adjugate j0 i.castSucc * (Q' *ᵥ z') i.castSucc := by
        rw [ha]
        ring
      rw [e]
      exact J.sub_mem (J.mul_mem_left _ hlast) (J.sum_mem fun i _ => J.mul_mem_left _ (hcs i))
    have hdet' : Q'.det ∈ Ideal.ofList (t ++ [f (Fin.last k)]) := by
      rw [Matrix.det_mul]
      exact Ideal.mul_mem_right _ _ hdet
    rw [Ideal.ofList_append, Ideal.ofList_singleton] at hdet'
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hdet'
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hc
    have hprod : f (Fin.last k) * (a - w * ℓ) ∈ J := by
      have e : f (Fin.last k) * (a - w * ℓ) =
          (a * f (Fin.last k) - Q'.det * ℓ) + b * ℓ := by
        rw [← hbc]
        ring
      rw [e]
      exact J.add_mem hmem (J.mul_mem_right _ hb)
    have haJ : a - w * ℓ ∈ J := mem_of_mul_mem_of_isRegular hreg hprod
    have haℓ : a ∈ Ideal.ofList (ℓ :: t) := by
      rw [Ideal.ofList_cons]
      have e : a = (a - w * ℓ) + w * ℓ := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mem_sup_right haJ)
        (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    apply hIH
    change Q''.det ∈ Ideal.ofList (ℓ :: t)
    have hsign : Q''.det =
        (-1) ^ ((Fin.last k : ℕ) + (j0 : ℕ)) * a := by
      rw [ha, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, ← mul_assoc,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [hsign]
    exact Ideal.mul_mem_left _ _ haℓ
end Abstract
section FiniteLength
variable {R : Type*} [CommRing R] [IsLocalRing R]
lemma radical_eq_maximalIdeal_of_length_lt_top (I : Ideal R) (hI : I ≤ maximalIdeal R)
    (hlen : Module.length R (R ⧸ I) < ⊤) : I.radical = maximalIdeal R := by
  apply le_antisymm (radical_le_maximalIdeal hI)
  rw [Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro p ⟨hIp, hp⟩
  have hfin : IsFiniteLength R (R ⧸ I) := Module.length_ne_top_iff.mp hlen.ne
  have hart : IsArtinian R (R ⧸ I) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
  have hart' : IsArtinian R (R ⧸ p) :=
    isArtinian_of_surjective _ (Submodule.factor hIp) (Submodule.factor_surjective hIp)
  have : IsArtinianRing (R ⧸ p) := isArtinian_of_tower R hart'
  have hfield : IsField (R ⧸ p) := IsArtinianRing.isField_of_isDomain (R ⧸ p)
  have hmax : p.IsMaximal := Ideal.Quotient.maximal_of_isField p hfield
  exact (IsLocalRing.eq_maximalIdeal hmax).ge
end FiniteLength
section Origin
variable {F : Type*} [Field F]
lemma X_mem_maximalIdeal (c : ℕ) (j : Fin c) :
    algebraMap (FieldPoly c F) (OriginLocalRing c F) (MvPolynomial.X j) ∈
      maximalIdeal (OriginLocalRing c F) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  apply Ideal.mem_map_of_mem
  change MvPolynomial.X j ∈ MvPolynomial.vanishingIdeal F {(0 : Fin c → F)}
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
  simp
lemma maximalIdeal_le_span_X (c : ℕ) :
    maximalIdeal (OriginLocalRing c F) ≤ Ideal.span (Set.range fun j : Fin c =>
      algebraMap (FieldPoly c F) (OriginLocalRing c F) (MvPolynomial.X j)) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
  intro p hp
  change p ∈ MvPolynomial.vanishingIdeal F {(0 : Fin c → F)} at hp
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hp
  have hp' : p ∈ Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin c))) := by
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    by_contra h
    push Not at h
    have hm0 : m = 0 := by
      ext i
      exact h i (Set.mem_univ i)
    subst hm0
    have h0 : p.coeff 0 = 0 := by
      rw [MvPolynomial.aeval_zero] at hp
      simpa [MvPolynomial.constantCoeff_eq] using hp
    exact (MvPolynomial.mem_support_iff.mp hm) h0
  rw [Set.image_univ] at hp'
  rw [Ideal.mem_comap]
  have := Ideal.mem_map_of_mem (algebraMap (FieldPoly c F) (OriginLocalRing c F)) hp'
  rwa [Ideal.map_span, ← Set.range_comp] at this
lemma origin_regular_append (c : ℕ) (t : List (OriginLocalRing c F)) (x : OriginLocalRing c F)
    (ht : IsRegular (OriginLocalRing c F) t) (hlen : t.length < c)
    (hrad : (Ideal.ofList (t ++ [x])).radical = maximalIdeal (OriginLocalRing c F)) :
    IsRegular (OriginLocalRing c F) (t ++ [x]) := by
  let P := pointIdealOver (0 : FieldPoint c F)
  have hheight : P.height = (c : ℕ∞) := OAI.QuarticPowerFree.mvPolynomial_maximal_height c P
  have hnot := OAI.PiExponentSiegel.W58.polynomialLocal_regular_prefix_maximal_not_associated
    F c P t ht (by rw [hheight]; exact_mod_cast hlen)
  have hsmul : IsSMulRegular (OriginLocalRing c F ⧸ Ideal.ofList t) x := by
    by_contra hx
    have hx' : x ∈ ⋃ p ∈ associatedPrimes (OriginLocalRing c F)
        (OriginLocalRing c F ⧸ Ideal.ofList t), (p : Set (OriginLocalRing c F)) := by
      rw [biUnion_associatedPrimes_eq_compl_regular]
      exact hx
    simp only [Set.mem_iUnion] at hx'
    obtain ⟨p, hp, hxp⟩ := hx'
    have hp' : IsAssociatedPrime p (OriginLocalRing c F ⧸ Ideal.ofList t) := hp
    have hle : Ideal.ofList t ≤ p := by
      have h := hp'.annihilator_le
      rwa [Submodule.annihilator_top, Ideal.annihilator_quotient] at h
    have hmp : maximalIdeal (OriginLocalRing c F) ≤ p := by
      rw [← hrad]
      refine hp'.isPrime.radical_le_iff.mpr ?_
      rw [Ideal.ofList_append, Ideal.ofList_singleton]
      exact sup_le hle (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxp))
    have hpm : p = maximalIdeal (OriginLocalRing c F) :=
      le_antisymm (IsLocalRing.le_maximalIdeal hp'.isPrime.ne_top) hmp
    exact hnot (hpm ▸ hp')
  rw [isRegular_iff_ideal]
  refine ⟨(isWeaklyRegular_append_iff (OriginLocalRing c F) t [x]).mpr
    ⟨ht.toIsWeaklyRegular, ?_⟩, ?_⟩
  · rw [isWeaklyRegular_singleton_iff, ideal_smul_top]
    exact hsmul
  · intro htop
    rw [htop, Ideal.radical_top] at hrad
    exact (maximalIdeal.isMaximal (OriginLocalRing c F)).ne_top hrad.symm
end Origin
theorem origin_det_not_mem {F : Type*} [Field F] [IsAlgClosed F] (c : ℕ)
    (f : Fin c → OriginLocalRing c F) (Q : Matrix (Fin c) (Fin c) (OriginLocalRing c F))
    (hfinite : Module.length (OriginLocalRing c F)
      (OriginLocalRing c F ⧸ Ideal.span (Set.range f)) < ⊤)
    (hQ : ∀ i, f i = ∑ j, Q i j *
      algebraMap (FieldPoly c F) (OriginLocalRing c F) (MvPolynomial.X j)) :
    Matrix.det Q ∉ Ideal.span (Set.range f) := by
  classical
  let P := pointIdealOver (0 : FieldPoint c F)
  have hheight : P.height = (c : ℕ∞) := OAI.QuarticPowerFree.mvPolynomial_maximal_height c P
  let Z : Fin c → OriginLocalRing c F := fun j =>
    algebraMap (FieldPoly c F) (OriginLocalRing c F) (MvPolynomial.X j)
  have hZm : ∀ j, Z j ∈ maximalIdeal (OriginLocalRing c F) := X_mem_maximalIdeal c
  have hfZ : f = Q *ᵥ Z := funext hQ
  have hfm : Ideal.span (Set.range f) ≤ maximalIdeal (OriginLocalRing c F) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hfZ]
    exact (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hZm j)) (mulVec_mem_span Q Z i)
  have hrad := radical_eq_maximalIdeal_of_length_lt_top _ hfm hfinite
  obtain ⟨cs, hlen, hreg, -, hrad'⟩ :=
    OAI.PiExponentSiegel.W58.polynomialLocal_exists_constant_regular_parameters
      F c P f hrad c hheight
  let AR : Matrix (Fin c) (Fin c) (OriginLocalRing c F) := fun i j =>
    algebraMap F _ (cs.get (Fin.cast hlen.symm i) j)
  let g : Fin c → OriginLocalRing c F := AR *ᵥ f
  have hg : List.ofFn g = cs.map (Finsupp.linearCombination F f) := by
    apply List.ext_get
    · simp [hlen]
    · intro n h1 h2
      simp [g, AR, Matrix.mulVec, dotProduct,
        Finsupp.linearCombination_apply, Finsupp.sum_fintype, Algebra.smul_def]
  have key := socle_induction (R := OriginLocalRing c F) (F := F) c
    (fun t x ht hl hr => origin_regular_append c t x ht hl hr) c [] Z g (AR * Q) (by simp)
    (fun i => by simp [g, hfZ, Matrix.mulVec_mulVec]) hZm
    (by simpa using maximalIdeal_le_span_X c)
    (by simpa [hg] using hreg) (by simpa [hg] using hrad')
  intro hdet
  apply key
  rw [Matrix.det_mul]
  have hspan : Ideal.ofList ([] ++ List.ofFn g) = Ideal.span (Set.range g) := by
    rw [List.nil_append]
    exact congrArg Ideal.span (Set.ext fun r => List.mem_ofFn' g r)
  have hcramer : ∀ j, AR.det * f j ∈ Ideal.ofList ([] ++ List.ofFn g) := by
    intro j
    have h : AR.adjugate *ᵥ g = AR.det • f := by
      simp only [g, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have h' := congrFun h j
    rw [Pi.smul_apply, smul_eq_mul] at h'
    rw [← h', hspan]
    exact mulVec_mem_span _ _ _
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hdet
  rw [← ha, Finset.mul_sum]
  exact Ideal.sum_mem _ fun j _ => by
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ (hcramer j)
end
end DistinctDistances.TrackA.Socle
end

-- DistinctDistances.TrackA.BezoutRefinedSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open OAI.QuarticPowerFree OAI.PiExponentJets.W24 OAI.PiExponentSiegel.W23
variable {n : ℕ}
theorem quotient_krullDim_eq_affineDimension (Q : Ideal (Poly n)) [Q.IsPrime] :
    ringKrullDim (Poly n ⧸ Q) = (affineDimension Q : WithBot ℕ∞) := by
  have htr := hilbert_natDegree_eq_trdeg Q (coordinateHilbert Q)
    (coordinateHilbert_eventually Q)
  have hfin : Algebra.FiniteType ℂ (Poly n ⧸ Q) := inferInstance
  have hkrull := finiteType_domain_krullDim_eq_trdeg (k := ℂ) (B := Poly n ⧸ Q)
  have hto : (Algebra.trdeg ℂ (Poly n ⧸ Q)).toNat = affineDimension Q := by
    rw [← htr]
    exact Cardinal.toNat_natCast _
  simpa only [hto] using hkrull
private theorem nat_of_withBot_add {m a b : ℕ}
    (heq : ((m : ℕ∞) : WithBot ℕ∞) + (a : WithBot ℕ∞) = (b : WithBot ℕ∞)) :
    m + a = b := by
  have hbot : ((m + a : ℕ) : WithBot ℕ∞) = b := by
    rw [← WithBot.coe_natCast, Nat.cast_add, WithBot.coe_add, WithBot.coe_natCast]
    exact heq
  exact WithTop.coe_injective (WithBot.coe_injective hbot)
theorem affineDimension_add_height (Q : Ideal (Poly n)) [Q.IsPrime] :
    (affineDimension Q : ℕ∞) + Q.height = n := by
  have h := fin_polynomial_prime_pair_local_dimension ℂ n (⊥ : Ideal (Poly n)) Q bot_le
  have hbot : parameterLocalizedIdeal (⊥ : Ideal (Poly n)) Q = ⊥ := Ideal.map_bot
  rw [hbot] at h
  have hlocal : ringKrullDim (Localization.AtPrime Q ⧸ (⊥ : Ideal (Localization.AtPrime Q))) =
      ringKrullDim (Localization.AtPrime Q) := by
    with_unfolding_all exact (RingEquiv.quotientBot (Localization.AtPrime Q)).ringKrullDim
  have hpoly : ringKrullDim (Poly n ⧸ (⊥ : Ideal (Poly n))) = ringKrullDim (Poly n) := by
    with_unfolding_all exact (RingEquiv.quotientBot (Poly n)).ringKrullDim
  rw [hlocal, hpoly, IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q),
    quotient_krullDim_eq_affineDimension Q] at h
  have hring : ringKrullDim (Poly n) = (n : WithBot ℕ∞) := by
    simp only [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      ENat.card_eq_coe_natCard, Nat.card_fin, zero_add, WithBot.coe_natCast]
  rw [hring] at h
  have hne : Q.height ≠ ⊤ := by
    intro htop
    rw [htop] at h
    exact ENat.top_ne_natCast n (WithBot.coe_injective h)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  have hnat : m + affineDimension Q = n := nat_of_withBot_add (by
    rw [← hm] at h
    exact h)
  rw [← hm, ← Nat.cast_add]
  exact congr_arg (Nat.cast : ℕ → ℕ∞) (add_comm m (affineDimension Q) ▸ hnat)
theorem height_le_of_range_component {c : ℕ} (f : Fin c → Poly n) (Y : Ideal (Poly n))
    (hY : Y ∈ (Ideal.span (Set.range f)).minimalPrimes) : Y.height ≤ c := by
  classical
  have hspan : Ideal.span (Set.range f) =
      Ideal.span (↑(Finset.univ.image f) : Set (Poly n)) := by simp
  have hcard : Y.height ≤ (Finset.univ.image f).card :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset (by simpa [hspan] using hY)
  have hle : (Finset.univ.image f).card ≤ c := by
    simpa [Fintype.card_fin] using
      (Finset.card_image_le :
        (Finset.univ.image f).card ≤ Finset.card (Finset.univ : Finset (Fin c)))
  exact hcard.trans (by exact_mod_cast hle)
theorem codim_le_affineDimension {c : ℕ} (f : Fin c → Poly n) (Y : Ideal (Poly n))
    (hY : Y ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    n ≤ affineDimension Y + c := by
  have : Y.IsPrime := hY.isPrime
  have hht := height_le_of_range_component f Y hY
  have hsum := affineDimension_add_height Y
  have : (n : ℕ∞) ≤ (affineDimension Y : ℕ∞) + c := by
    calc
      (n : ℕ∞) = (affineDimension Y : ℕ∞) + Y.height := hsum.symm
      _ ≤ (affineDimension Y : ℕ∞) + c := add_le_add_right hht _
  exact_mod_cast this
private theorem le_succ_of_height_add {a b : ℕ} {h : ℕ∞} (hh : h ≤ 1)
    (heq : (h : WithBot ℕ∞) + (a : WithBot ℕ∞) = (b : WithBot ℕ∞)) : b ≤ a + 1 := by
  cases h using WithTop.recTopCoe with
  | top =>
    exact False.elim ((not_le_of_gt (WithTop.coe_lt_top (1 : ℕ))) hh)
  | coe m =>
    have hm : m ≤ 1 := Nat.cast_le.mp hh
    have hsum : m + a = b := nat_of_withBot_add heq
    omega
theorem affineDimension_le_succ_of_cut (Y W : Ideal (Poly n)) [Y.IsPrime] [W.IsPrime]
    (g : Poly n) (hW : W ∈ (Y ⊔ Ideal.span {g}).minimalPrimes) :
    affineDimension Y ≤ affineDimension W + 1 := by
  have hYW : Y ≤ W := le_sup_left.trans hW.le
  have hpair := polynomial_prime_pair_dimension ℂ (Fin n) Y W hYW
  have hht : (W.map (Ideal.Quotient.mk Y)).height ≤ 1 :=
    Ideal.map_height_le_one_of_mem_minimalPrimes hW
  rw [quotient_krullDim_eq_affineDimension W, quotient_krullDim_eq_affineDimension Y] at hpair
  exact le_succ_of_height_add hht hpair
theorem span_range_fin_succ {c : ℕ} (f : Fin (c + 1) → Poly n) :
    Ideal.span (Set.range f) =
      Ideal.span (Set.range (fun i : Fin c => f i.castSucc)) ⊔
        Ideal.span {f (Fin.last c)} := by
  have hr : Set.range f =
      insert (f (Fin.last c)) (Set.range (fun i : Fin c => f i.castSucc)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact Or.inr ⟨j, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨Fin.last c, rfl⟩
      · exact ⟨i.castSucc, rfl⟩
  rw [hr, Ideal.span_insert, sup_comm]
theorem whole_degree (n : ℕ) : (AffineVariety.whole : AffineVariety n).degree = 1 := by
  have hp : (AffineVariety.whole : AffineVariety n).hilbertPolynomial =
      Polynomial.preHilbertPoly ℚ n 0 := by
    apply polynomial_eq_of_eventually_nat_eval_eq
    filter_upwards [(AffineVariety.whole : AffineVariety n).hilbert_eventually] with D hD
    rw [← hD, Polynomial.preHilbertPoly_eq_choose_add_sub ℚ n (Nat.zero_le (D + n))]
    simp only [Nat.sub_zero]
    congr 1
    let H := totalSpace (σ := Fin n) (K := ℂ) D
    let _ := totalSpace_finite (n := n) (K := ℂ) D
    let q : H →ₗ[ℂ] (Poly n ⧸ (⊥ : Ideal (Poly n))) :=
      (Ideal.Quotient.mkₐ ℂ ⊥).toLinearMap.comp H.subtype
    have hker : LinearMap.ker q = ⊥ := by
      ext f
      change Ideal.Quotient.mk ⊥ f.val = 0 ↔ f = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      simp
    have hrange : LinearMap.range q = H.map (Ideal.Quotient.mkₐ ℂ ⊥).toLinearMap := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have h := q.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero, hrange] at h
    have hi : (AffineVariety.whole : AffineVariety n).ideal = ⊥ :=
      Ideal.radical_bot_of_isReduced
    change Module.finrank ℂ ((totalSpace D).map
      (Ideal.Quotient.mkₐ ℂ (AffineVariety.whole : AffineVariety n).ideal).toLinearMap) = _
    rw [hi]
    exact h.trans (totalSpace_finrank D)
  change ((AffineVariety.whole : AffineVariety n).hilbertPolynomial.natDegree.factorial : ℚ) *
      (AffineVariety.whole : AffineVariety n).hilbertPolynomial.coeff
        (AffineVariety.whole : AffineVariety n).hilbertPolynomial.natDegree = 1
  rw [hp, Polynomial.natDegree_preHilbertPoly, Polynomial.coeff_preHilbertPoly_self]
  exact mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n)
theorem components_core (n : ℕ) :
    ∀ c (_hc : c ≤ n) (f : Fin c → Poly n)
      (_hdegree : ∀ i, 1 ≤ (f i).totalDegree) (F : AffineFamily.Family n)
      (_hF : AffineFamily.IsPure F (n - c))
      (_hcomponents : ∀ V ∈ F, V.IsComponentOf (Ideal.span (Set.range f))),
      (∑ V ∈ F, V.degree) ≤ ∏ i, ((f i).totalDegree : ℚ) := by
  classical
  intro c
  induction c with
  | zero =>
    intro _hc f _hdegree F _hF hcomponents
    have hbot : Ideal.span (Set.range f) = ⊥ := by
      simp
    have hwhole : (AffineVariety.whole : AffineVariety n).ideal = ⊥ :=
      Ideal.radical_bot_of_isReduced
    have honly : ∀ V ∈ F, V = AffineVariety.whole := by
      intro V hV
      apply AffineVariety.ext
      have hmem : V.ideal ∈ (⊥ : Ideal (Poly n)).minimalPrimes := by
        rw [← hbot]
        exact hcomponents V hV
      have hid : V.ideal = ⊥ := by
        rw [Ideal.minimalPrimes_eq_subsingleton_self] at hmem
        simpa using hmem
      rw [hid, hwhole]
    have hdeg := whole_degree n
    by_cases hmem : (AffineVariety.whole : AffineVariety n) ∈ F
    · have hFeq : F = {(AffineVariety.whole : AffineVariety n)} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun V hV => honly V hV⟩
      simp [hFeq, hdeg]
    · have hemp : F = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro V hV
        exact hmem ((honly V hV) ▸ hV)
      simp [hemp]
  | succ c ih =>
    intro hc f hdegree F hF hcomponents
    let f' : Fin c → Poly n := fun i => f i.castSucc
    let g : Poly n := f (Fin.last c)
    have hspan := span_range_fin_succ f
    let I' : Ideal (Poly n) := Ideal.span (Set.range f')
    have hdegree' : ∀ i, 1 ≤ (f' i).totalDegree := fun i => hdegree i.castSucc
    have hparent (V : AffineVariety n) (hV : V ∈ F) :
        ∃ P : Ideal (Poly n), P ∈ I'.minimalPrimes ∧ P ≤ V.ideal := by
      have hI' : I' ≤ Ideal.span (Set.range f) := by
        rw [hspan]
        exact le_sup_left
      have : V.ideal.IsPrime := (hF V hV).1
      exact Ideal.exists_minimalPrimes_le (hI'.trans (hcomponents V hV).le)
    let parentOf : AffineVariety n → AffineVariety n := fun V =>
      if hV : V ∈ F then
        ⟨Classical.choose (hparent V hV),
          (Classical.choose_spec (hparent V hV)).1.isPrime.isRadical⟩
      else
        AffineVariety.whole
    have hparentSpec (V : AffineVariety n) (hV : V ∈ F) :
        (parentOf V).ideal ∈ I'.minimalPrimes ∧ (parentOf V).ideal ≤ V.ideal := by
      dsimp only [parentOf]
      rw [dite_eq_left hV]
      exact Classical.choose_spec (hparent V hV)
    have hcut (V : AffineVariety n) (hV : V ∈ F) :
        V.ideal ∈ ((parentOf V).ideal ⊔ Ideal.span {g}).minimalPrimes := by
      have hYle : (parentOf V).ideal ≤ V.ideal := (hparentSpec V hV).2
      have hgW : g ∈ V.ideal := by
        apply (hcomponents V hV).le
        rw [hspan]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)
      have hsup : (parentOf V).ideal ⊔ Ideal.span {g} ≤ V.ideal :=
        sup_le hYle (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgW))
      have hpre : Ideal.span (Set.range f) ≤ (parentOf V).ideal ⊔ Ideal.span {g} := by
        rw [hspan]
        exact sup_le_sup (hparentSpec V hV).1.le le_rfl
      refine ⟨⟨(hF V hV).1, hsup⟩, ?_⟩
      intro J hJ hJW
      exact (hcomponents V hV).2 ⟨hJ.1, hpre.trans hJ.2⟩ hJW
    have hparentDim (V : AffineVariety n) (hV : V ∈ F) :
        (parentOf V).dimension = n - c := by
      let Y := (parentOf V).ideal
      have : Y.IsPrime := (hparentSpec V hV).1.isPrime
      have : V.ideal.IsPrime := (hF V hV).1
      have hlow := codim_le_affineDimension f' Y (hparentSpec V hV).1
      have hup := affineDimension_le_succ_of_cut Y V.ideal g (hcut V hV)
      have hW : affineDimension V.ideal = n - (c + 1) := (hF V hV).2
      have hY : affineDimension Y = n - c := by omega
      simpa [Y, AffineVariety.dimension] using hY
    have hgNot (V : AffineVariety n) (hV : V ∈ F) : g ∉ (parentOf V).ideal := by
      intro hg
      have hsupY : (parentOf V).ideal ⊔ Ideal.span {g} = (parentOf V).ideal := by
        rw [sup_eq_left]
        exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg)
      have hWeq : V.ideal = (parentOf V).ideal := by
        have hmin : V.ideal ∈ (parentOf V).ideal.minimalPrimes := by
          rw [← hsupY]
          exact hcut V hV
        have : (parentOf V).ideal.IsPrime := (hparentSpec V hV).1.isPrime
        rw [Ideal.minimalPrimes_eq_subsingleton_self] at hmin
        simpa using hmin
      have hdimV : V.dimension = n - (c + 1) := (hF V hV).2
      have hdimY : (parentOf V).dimension = n - c := hparentDim V hV
      have hsame : V.dimension = (parentOf V).dimension := by
        change affineDimension V.ideal = affineDimension (parentOf V).ideal
        rw [hWeq]
      omega
    let parents : AffineFamily.Family n := F.image parentOf
    have hparentMem (V : AffineVariety n) (hV : V ∈ F) : parentOf V ∈ parents :=
      Finset.mem_image.mpr ⟨V, hV, rfl⟩
    have hIH : (∑ Y ∈ parents, Y.degree) ≤ ∏ i : Fin c, ((f' i).totalDegree : ℚ) :=
      ih (by omega : c ≤ n) f' hdegree' parents
        (by
          intro Y hY
          obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hY
          exact ⟨(hparentSpec V hV).1.isPrime, hparentDim V hV⟩)
        (by
          intro Y hY
          obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hY
          exact (hparentSpec V hV).1)
    have hbound (Y : AffineVariety n) (hY : Y ∈ parents) :
        (∑ W ∈ F with parentOf W = Y, W.degree) ≤ (g.totalDegree : ℚ) * Y.degree := by
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hY
      let children : AffineFamily.Family n := F.filter (fun W => parentOf W = parentOf V)
      have hch : ∀ W ∈ children,
          W.IsComponentOf ((parentOf V).ideal ⊔ Ideal.span {g}) := by
        intro W hW
        have hWF : W ∈ F := (Finset.mem_filter.mp hW).1
        have hpar : parentOf W = parentOf V := (Finset.mem_filter.mp hW).2
        change W.ideal ∈ ((parentOf V).ideal ⊔ Ideal.span {g}).minimalPrimes
        rw [← hpar]
        exact hcut W hWF
      have : (parentOf V).ideal.IsPrime := (hparentSpec V hV).1.isPrime
      have hQ : ∀ W : children, W.val.ideal ∈
          ((parentOf V).ideal ⊔ Ideal.span {g}).minimalPrimes := fun W =>
        hch W.val W.property
      have hQi : Function.Injective (fun W : children => W.val.ideal) := by
        intro W₁ W₂ h
        exact Subtype.ext (AffineVariety.ext h)
      have hdimCut : affineDimension (parentOf V).ideal = (n - (c + 1)) + 1 := by
        rw [show affineDimension (parentOf V).ideal = (parentOf V).dimension from rfl,
          hparentDim V hV]
        omega
      have hdegreeCut := proper_cut_sum_affineDegree_le (parentOf V).ideal g
        (hgNot V hV) hdimCut (fun W : children => W.val.ideal) hQ hQi
      have hsumAttach : (∑ W ∈ children, affineDegree W.ideal) =
          ∑ W : children, affineDegree W.val.ideal := by
        rw [Finset.univ_eq_attach]
        exact (Finset.sum_attach children _).symm
      have hchildren : AffineFamily.degree children ≤
          (g.totalDegree : ℚ) * (parentOf V).degree := by
        simpa only [AffineFamily.degree, AffineVariety.degree] using hsumAttach.trans_le hdegreeCut
      simpa [children, AffineFamily.degree] using hchildren
    have hfiber := Finset.sum_fiberwise_of_maps_to (s := F) (t := parents) (g := parentOf)
      (f := fun V => V.degree) (fun V hV => hparentMem V hV)
    calc
      (∑ V ∈ F, V.degree) =
          ∑ Y ∈ parents, ∑ W ∈ F with parentOf W = Y, W.degree := hfiber.symm
      _ ≤ ∑ Y ∈ parents, (g.totalDegree : ℚ) * Y.degree :=
        Finset.sum_le_sum fun Y hY => hbound Y hY
      _ = (g.totalDegree : ℚ) * ∑ Y ∈ parents, Y.degree := by rw [Finset.mul_sum]
      _ ≤ (g.totalDegree : ℚ) * ∏ i : Fin c, ((f' i).totalDegree : ℚ) :=
        mul_le_mul_of_nonneg_left hIH (Nat.cast_nonneg _)
      _ = ∏ i, ((f i).totalDegree : ℚ) := by
        rw [mul_comm]
        simpa [f', g] using
          (Fin.prod_univ_castSucc (fun i => ((f i).totalDegree : ℚ))).symm
private theorem field_uniqueFactorizationMonoid (K : Type*) [Field K] :
    UniqueFactorizationMonoid K :=
  UniqueFactorizationMonoid.of_exists_prime_factors fun a ha =>
    ⟨0, by simp, by
      simpa using (associated_one_iff_isUnit.mpr (isUnit_iff_ne_zero.mpr ha)).symm⟩
private theorem withBot_eq_of_add_one {a : WithBot ℕ∞} {n : ℕ}
    (h : a + 1 = (n + 1 : ℕ)) : a = n := by
  have hbot : a ≠ ⊥ := by
    intro hb
    rw [hb, WithBot.bot_add] at h
    exact WithBot.bot_ne_coe h
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have htop : m ≠ ⊤ := by
    intro ht
    rw [← hm, ht] at h
    have hcoe : ((⊤ + (1 : ℕ∞) : ℕ∞) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
      simpa [← WithBot.coe_add, WithBot.coe_one] using h
    exact ENat.top_ne_natCast (n + 1)
      (WithBot.coe_injective (by simpa [WithTop.top_add] using hcoe))
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp htop
  have hnat : t + 1 = n + 1 := nat_of_withBot_add (by
    rw [← hm, ← ht] at h
    simpa [WithBot.coe_natCast] using h)
  have htn : t = n := by omega
  rw [← hm, ← ht, htn, WithBot.coe_natCast]
private theorem colon_singleton_eq_span_cofactor
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {f g : R} (hf : f ≠ 0) :
    ∃ f', (Ideal.span {f}).colon {g} = Ideal.span {f'} := by
  let _ : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  let d := gcd f g
  have hdvd : d ∣ f := gcd_dvd_left f g
  obtain ⟨f', hf'⟩ := hdvd
  refine ⟨f', ?_⟩
  have hgcd : d ≠ 0 := by
    intro h0
    exact hf ((gcd_eq_zero_iff f g).mp (by simpa [d] using h0)).1
  ext r
  rw [Ideal.mem_span_singleton, Submodule.mem_colon_singleton, smul_eq_mul,
    Ideal.mem_span_singleton]
  rw [← dvd_mul_gcd_iff_dvd_mul]
  conv_lhs => arg 1; rw [hf']
  rw [mul_comm r d, mul_dvd_mul_iff_left hgcd]
private theorem prime_colon_height_le_one
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    {f : R} (hf : f ≠ 0) (P : Ideal R) [P.IsPrime]
    (hP : ∃ g, P = (Ideal.span {f}).colon {g}) : P.height ≤ 1 := by
  obtain ⟨g, hg⟩ := hP
  obtain ⟨f', hf'⟩ := colon_singleton_eq_span_cofactor (f := f) (g := g) hf
  have heq : P = Ideal.span {f'} := hg.trans hf'
  have hunit : ¬ IsUnit f' := by
    intro hu
    have htop : P = ⊤ := by
      rw [heq, Ideal.span_singleton_eq_top.mpr hu]
    exact (inferInstance : P.IsPrime).ne_top htop
  rw [heq]
  exact Ideal.height_span_singleton_le_one hunit
private theorem associated_eq_colon_singleton
    {R : Type*} [CommRing R] [IsNoetherianRing R] {J P : Ideal R}
    (hP : IsAssociatedPrime P (R ⧸ J)) : ∃ g, P = J.colon {g} := by
  obtain ⟨x, hx⟩ := (isAssociatedPrime_iff.mp hP).2
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨g, ?_⟩
  ext r
  rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, Submodule.mem_colon_singleton,
    smul_eq_mul]
  have hsmul : r • Ideal.Quotient.mk J g = Ideal.Quotient.mk J (r * g) := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    exact (map_mul (Ideal.Quotient.mk J) r g).symm
  rw [hsmul, Ideal.Quotient.eq_zero_iff_mem]
private theorem maximal_not_associated_principal
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [IsLocalRing R] (hht : (IsLocalRing.maximalIdeal R).height = 2) {f : R} (hf : f ≠ 0) :
    ¬ IsAssociatedPrime (IsLocalRing.maximalIdeal R) (R ⧸ Ideal.span {f}) := by
  intro hAss
  have hle := prime_colon_height_le_one hf (IsLocalRing.maximalIdeal R)
    (associated_eq_colon_singleton hAss)
  have htwo : (2 : ℕ∞) ≤ 1 := by
    rw [← hht]
    exact hle
  have : (2 : ℕ) ≤ 1 := Nat.cast_le.mp htwo
  omega
theorem whole_dimension (n : ℕ) : (AffineVariety.whole (n := n)).dimension = n := by
  have hid : (AffineVariety.whole (n := n)).ideal = ⊥ := Ideal.radical_bot_of_isReduced
  have h := affineDimension_add_height (Q := (⊥ : Ideal (Poly n)))
  rw [Ideal.height_bot, add_zero] at h
  have hdim : affineDimension (⊥ : Ideal (Poly n)) = n := Nat.cast_injective h
  simpa [AffineVariety.dimension, hid] using hdim
theorem ne_zero_of_one_le_totalDegree {p : Poly n} (hp : 1 ≤ p.totalDegree) : p ≠ 0 := by
  intro h0
  rw [h0, MvPolynomial.totalDegree_zero] at hp
  omega
theorem span_fin_two (f : Fin 2 → Poly n) :
    Ideal.span (Set.range f) = Ideal.span {f 0} ⊔ Ideal.span {f 1} := by
  have hr : Set.range f = insert (f 0) {f 1} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hr, Ideal.span_insert]
theorem height_eq_two_of_affineDimension {Q : Ideal (Poly n)} [Q.IsPrime]
    (hn : 2 ≤ n) (hdim : affineDimension Q = n - 2) : Q.height = 2 := by
  have hsum := affineDimension_add_height Q
  rw [hdim] at hsum
  have hne : Q.height ≠ ⊤ := by
    intro ht
    rw [ht, add_top] at hsum
    exact ENat.top_ne_natCast n hsum
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hm, ← Nat.cast_add] at hsum
  have hnat : n - 2 + m = n := Nat.cast_injective hsum
  have hm2 : m = 2 := by omega
  rw [← hm]
  exact (congr_arg (Nat.cast : ℕ → ℕ∞) hm2).trans Nat.cast_ofNat
theorem hypersurface_component_dimension {P : Ideal (Poly n)} {f : Poly n}
    (hf : f ≠ 0) (hP : P ∈ (Ideal.span {f}).minimalPrimes) :
    affineDimension P = n - 1 := by
  have : P.IsPrime := hP.isPrime
  have hle : P.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {f}) P hP
  have hne0 : P.height ≠ 0 := by
    intro h0
    have hbot := (Ideal.height_eq_zero_iff_eq_bot (I := P)).mp h0
    have hfP : f ∈ P := hP.1.2 (Ideal.mem_span_singleton_self f)
    rw [hbot, Ideal.mem_bot] at hfP
    exact hf hfP
  have hht : P.height = 1 := by
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := P))
    rw [← hm] at hle hne0
    have hmle : m ≤ 1 := Nat.cast_le.mp hle
    have hmne : m ≠ 0 := by
      intro hz
      exact hne0 (by rw [hz, Nat.cast_zero])
    have hm1 : m = 1 := by omega
    rw [← hm]
    exact (congr_arg (Nat.cast : ℕ → ℕ∞) hm1).trans Nat.cast_one
  have hsum := affineDimension_add_height P
  rw [hht] at hsum
  have hnat : affineDimension P + 1 = n := Nat.cast_injective (by
    rw [← hsum, Nat.cast_add, Nat.cast_one])
  omega
private theorem localization_at_prime_ufm {Q : Ideal (Poly n)} [Q.IsPrime] :
    UniqueFactorizationMonoid (Localization.AtPrime Q) := by
  let _ : UniqueFactorizationMonoid ℂ := field_uniqueFactorizationMonoid ℂ
  infer_instance
theorem quotient_krullDim_span_singleton_eq_one {Q : Ideal (Poly n)} [Q.IsPrime]
    (hht : Q.height = 2) {f : Poly n} (hf : f ≠ 0) (hfQ : f ∈ Q) :
    ringKrullDim (Localization.AtPrime Q ⧸
      Ideal.span {algebraMap (Poly n) (Localization.AtPrime Q) f}) = 1 := by
  let R := Localization.AtPrime Q
  let a := algebraMap (Poly n) R f
  have hinj := IsLocalization.injective (S := R) (M := Q.primeCompl)
    Q.primeCompl_le_nonZeroDivisors
  have ha0 : a ≠ 0 := by
    intro h0
    exact hf (hinj (h0.trans (RingHom.map_zero (algebraMap (Poly n) R)).symm))
  have haReg : a ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero ha0
  have haMax : a ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R Q f).mpr hfQ
  have hdrop := Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors (r := a) haReg
    (p := IsLocalRing.maximalIdeal R) IsLocalRing.maximalIdeal_height_eq_ringKrullDim haMax
  have hdropRaw : ringKrullDim (R ⧸ Ideal.span {a}) + 1 = ((2 : ℕ) : WithBot ℕ∞) := by
    rw [hdrop, IsLocalization.AtPrime.ringKrullDim_eq_height Q R, hht]
    exact WithBot.coe_natCast 2
  have hdrop' : ringKrullDim (R ⧸ Ideal.span {a}) + 1 = (1 + 1 : ℕ) := by
    rw [hdropRaw]
  exact withBot_eq_of_add_one hdrop'
theorem maximal_not_associated_span_singleton {Q : Ideal (Poly n)} [Q.IsPrime]
    (hht : Q.height = 2) {f : Poly n} (hf : f ≠ 0) :
    ¬ IsAssociatedPrime (IsLocalRing.maximalIdeal (Localization.AtPrime Q))
        (Localization.AtPrime Q ⧸
          Ideal.span {algebraMap (Poly n) (Localization.AtPrime Q) f}) := by
  let R := Localization.AtPrime Q
  let a := algebraMap (Poly n) R f
  have hinj := IsLocalization.injective (S := R) (M := Q.primeCompl)
    Q.primeCompl_le_nonZeroDivisors
  have ha0 : a ≠ 0 := by
    intro h0
    exact hf (hinj (h0.trans (RingHom.map_zero (algebraMap (Poly n) R)).symm))
  let _ : UniqueFactorizationMonoid R := localization_at_prime_ufm (Q := Q)
  have hhtM : (IsLocalRing.maximalIdeal R).height = 2 := by
    apply WithBot.coe_injective
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height Q R, hht]
  exact maximal_not_associated_principal hhtM ha0
theorem quotientMul_second_injective {Q : Ideal (Poly n)} [Q.IsPrime] (f1 f2 : Poly n)
    (hmin : Q ∈ (Ideal.span {f1} ⊔ Ideal.span {f2}).minimalPrimes)
    (hht : Q.height = 2) (hf1 : f1 ≠ 0) :
    Function.Injective
      (OAI.PiExponentJets.W28.LocalIntersection.quotientMul
        ((Ideal.span {f1}).map (algebraMap (Poly n) (Localization.AtPrime Q)))
        (algebraMap (Poly n) (Localization.AtPrime Q) f2)) := by
  let R := Localization.AtPrime Q
  let a1 := algebraMap (Poly n) R f1
  let a2 := algebraMap (Poly n) R f2
  let J := Ideal.span {a1}
  have hmap : (Ideal.span {f1}).map (algebraMap (Poly n) R) = J := by
    rw [Ideal.map_span, Set.image_singleton]
  have hreg : IsSMulRegular (R ⧸ J) a2 := by
    refine OAI.PiExponentSiegel.W58.isSMulRegular_of_avoids_associatedPrimes (R ⧸ J) a2 ?_
    intro P hP ha2
    obtain ⟨g, hg⟩ := associated_eq_colon_singleton hP
    have hJle : J ≤ P := by
      rw [hg]
      exact Ideal.le_colon
    have ha1 : a1 ∈ P := hJle (Ideal.mem_span_singleton_self a1)
    have hleMax : P ≤ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal hP.isPrime.ne_top
    have hleQ : P.under (Poly n) ≤ Q := by
      intro x hx
      have hxP : algebraMap (Poly n) R x ∈ P := by
        simpa only [Ideal.mem_under] using hx
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R Q x).mp (hleMax hxP)
    have hspan : Ideal.span {f1} ⊔ Ideal.span {f2} ≤ P.under (Poly n) := by
      refine sup_le ?_ ?_
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_under]
        exact ha1
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_under]
        exact ha2
    have hprime : (P.under (Poly n)).IsPrime :=
      Ideal.IsPrime.under (A := Poly n) (hP := hP.isPrime)
    have hunder : P.under (Poly n) = Q :=
      le_antisymm hleQ (hmin.2 ⟨hprime, hspan⟩ hleQ)
    have hPeq : P = IsLocalRing.maximalIdeal R := by
      have hmapP := IsLocalization.map_under Q.primeCompl R P
      have hmapMax :=
        IsLocalization.map_under Q.primeCompl R (IsLocalRing.maximalIdeal R)
      rw [← hmapP, ← hmapMax, hunder, IsLocalization.AtPrime.under_maximalIdeal R Q]
    exact maximal_not_associated_span_singleton hht hf1 (hPeq ▸ hP)
  rw [hmap]
  intro y z hyz
  rw [OAI.PiExponentJets.W28.LocalIntersection.quotientMul_apply,
    OAI.PiExponentJets.W28.LocalIntersection.quotientMul_apply] at hyz
  exact hreg hyz
theorem two_local_length_eq {Q : Ideal (Poly n)} [Q.IsPrime] (f1 f2 : Poly n)
    (hmin : Q ∈ (Ideal.span {f1} ⊔ Ideal.span {f2}).minimalPrimes)
    (hht : Q.height = 2) (hf1 : f1 ≠ 0) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ (Ideal.span {f1} ⊔ Ideal.span {f2}).map
        (algebraMap (Poly n) (Localization.AtPrime Q))) =
      OAI.PiExponentJets.W22.globalParentCutSum (Ideal.span {f1}) Q f2 := by
  have hf1Q : f1 ∈ Q := hmin.le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self f1))
  have hdim : ringKrullDim (Localization.AtPrime Q ⧸
      (Ideal.span {f1}).map (algebraMap (Poly n) (Localization.AtPrime Q))) = 1 := by
    rw [Ideal.map_span, Set.image_singleton]
    exact quotient_krullDim_span_singleton_eq_one hht hf1 hf1Q
  have hreg := quotientMul_second_injective f1 f2 hmin hht hf1
  exact OAI.PiExponentJets.W22.localized_onecut_parent_recurrence
    (Ideal.span {f1}) Q f2 hdim hreg
private theorem enat_mul_ne_top {a b : ℕ∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a * b ≠ ⊤ := by
  obtain ⟨na, hna⟩ := ENat.ne_top_iff_exists.mp ha
  obtain ⟨nb, hnb⟩ := ENat.ne_top_iff_exists.mp hb
  rw [← hna, ← hnb, ← Nat.cast_mul]
  exact ENat.natCast_ne_top _
private theorem sum_ne_top {ι : Type*} (s : Finset ι) (a : ι → ℕ∞)
    (ha : ∀ i ∈ s, a i ≠ ⊤) : ∑ i ∈ s, a i ≠ ⊤ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact WithTop.add_ne_top.mpr ⟨ha i (Finset.mem_insert_self i s),
      ih fun j hj => ha j (Finset.mem_insert_of_mem hj)⟩
private theorem toNat_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ∞)
    (ha : ∀ i ∈ s, a i ≠ ⊤) : (∑ i ∈ s, a i).toNat = ∑ i ∈ s, (a i).toNat := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ENat.toNat_add (ha i (Finset.mem_insert_self i s))
        (sum_ne_top s a fun j hj => ha j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => ha j (Finset.mem_insert_of_mem hj)]
theorem refined_two_core (hn : 2 ≤ n) (f : Fin 2 → Poly n)
    (hdegree : ∀ i, 1 ≤ (f i).totalDegree) (F : AffineFamily.Family n)
    (hF : AffineFamily.IsPure F (n - 2))
    (hcomponents : ∀ V ∈ F, V.IsComponentOf (Ideal.span (Set.range f))) :
    ∃ m : AffineVariety n → ℕ,
      (∀ V ∈ F, ∀ hV : V.IsIrreducible,
        componentLength (Ideal.span (Set.range f)) V hV = (m V : ℕ∞)) ∧
      (∑ V ∈ F, (m V : ℚ) * V.degree) ≤ ∏ i, ((f i).totalDegree : ℚ) := by
  classical
  let f1 : Poly n := f 0
  let f2 : Poly n := f 1
  have hf1 : f1 ≠ 0 := ne_zero_of_one_le_totalDegree (hdegree 0)
  have hf2 : f2 ≠ 0 := ne_zero_of_one_le_totalDegree (hdegree 1)
  have hspan : Ideal.span (Set.range f) = Ideal.span {f1} ⊔ Ideal.span {f2} := by
    simpa [f1, f2] using span_fin_two f
  let I1 : Ideal (Poly n) := Ideal.span {f1}
  let I2 : Ideal (Poly n) := Ideal.span {f1} ⊔ Ideal.span {f2}
  have hwholeBot : (AffineVariety.whole (n := n)).ideal = ⊥ := Ideal.radical_bot_of_isReduced
  let m : AffineVariety n → ℕ := fun V =>
    if hV : V ∈ F then
      (componentLength (Ideal.span (Set.range f)) V (hF V hV).1).toNat
    else 0
  let plen : (P : Ideal (Poly n)) → P ∈ I1.minimalPrimes → ℕ∞ := fun P hP =>
    let _ : P.IsPrime := hP.isPrime
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ I1.map (algebraMap (Poly n) (Localization.AtPrime P)))
  let clen : (Q : Ideal (Poly n)) → Q.IsPrime → Ideal (Poly n) → ℕ∞ := fun Q hQ P =>
    let _ : Q.IsPrime := hQ
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ (P ⊔ Ideal.span {f2}).map
        (algebraMap (Poly n) (Localization.AtPrime Q)))
  have hplen_fin (P : Ideal (Poly n)) (hP : P ∈ I1.minimalPrimes) : plen P hP ≠ ⊤ := by
    let _ : P.IsPrime := hP.isPrime
    have hfl := OAI.PiExponentJets.W22.finiteLength_localized_minimal_quotient I1 P hP
    simpa [plen] using (Module.length_ne_top_iff).mpr hfl
  refine ⟨m, ?_, ?_⟩
  · intro V hVF hV
    have : V.ideal.IsPrime := hV
    have hmem : V.ideal ∈ (Ideal.span (Set.range f)).minimalPrimes := hcomponents V hVF
    have hfl := OAI.PiExponentJets.W22.finiteLength_localized_minimal_quotient
      (Ideal.span (Set.range f)) V.ideal hmem
    have hne : componentLength (Ideal.span (Set.range f)) V hV ≠ ⊤ := by
      simpa [componentLength] using (Module.length_ne_top_iff).mpr hfl
    simp only [m]
    rw [dite_eq_left hVF]
    exact (ENat.natCast_toNat hne).symm
  · have hlen (V : AffineVariety n) (hV : V ∈ F) :
        componentLength (Ideal.span (Set.range f)) V (hF V hV).1 =
          @OAI.PiExponentJets.W22.globalParentCutSum (Poly n) _ _ I1 V.ideal
            (hF V hV).1 f2 := by
      have : V.ideal.IsPrime := (hF V hV).1
      have hmin : V.ideal ∈ (Ideal.span {f1} ⊔ Ideal.span {f2}).minimalPrimes := by
        simpa [AffineVariety.IsComponentOf, hspan] using hcomponents V hV
      have hht : V.ideal.height = 2 := height_eq_two_of_affineDimension hn (hF V hV).2
      have hlenEq := two_local_length_eq (Q := V.ideal) f1 f2 hmin hht hf1
      rw [← hspan] at hlenEq
      simpa [componentLength, I1] using hlenEq
    have hchild_min (V : AffineVariety n) (hV : V ∈ F) {P : Ideal (Poly n)}
        (hP : P ∈ I1.minimalPrimes) (hle : P ≤ V.ideal) :
        V.ideal ∈ (P ⊔ Ideal.span {f2}).minimalPrimes := by
      have hPprime : P.IsPrime := hP.isPrime
      have hf2V : f2 ∈ V.ideal := by
        apply (hcomponents V hV).le
        rw [hspan]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self f2)
      have hsup : P ⊔ Ideal.span {f2} ≤ V.ideal :=
        sup_le hle (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf2V))
      refine ⟨⟨(hF V hV).1, hsup⟩, ?_⟩
      intro J hJ hJV
      have hI2 : Ideal.span (Set.range f) ≤ J := by
        rw [hspan]
        refine sup_le ?_ ?_
        · exact le_trans hP.le (le_trans (le_sup_left : P ≤ P ⊔ Ideal.span {f2}) hJ.2)
        · exact le_trans le_sup_right hJ.2
      exact (hcomponents V hV).2 ⟨hJ.1, hI2⟩ hJV
    have hclen_fin (V : AffineVariety n) (hV : V ∈ F) {P : Ideal (Poly n)}
        (hP : P ∈ I1.minimalPrimes) (hle : P ≤ V.ideal) :
        clen V.ideal (hF V hV).1 P ≠ ⊤ := by
      have : V.ideal.IsPrime := (hF V hV).1
      have hmin := hchild_min V hV hP hle
      have hfl := OAI.PiExponentJets.W22.finiteLength_localized_minimal_quotient
        (P ⊔ Ideal.span {f2}) V.ideal hmin
      simpa [clen] using (Module.length_ne_top_iff).mpr hfl
    have hm_sum (V : AffineVariety n) (hV : V ∈ F) :
        m V = ∑ P : OAI.PiExponentJets.W22.MinimalParentsBelow I1 V.ideal,
          (plen P.val P.property.1).toNat * (clen V.ideal (hF V hV).1 P.val).toNat := by
      have hprod : ∀ P : OAI.PiExponentJets.W22.MinimalParentsBelow I1 V.ideal,
          plen P.val P.property.1 * clen V.ideal (hF V hV).1 P.val ≠ ⊤ := by
        intro P
        exact enat_mul_ne_top (hplen_fin P.val P.property.1)
          (hclen_fin V hV P.property.1 P.property.2)
      simp only [m]
      rw [dite_eq_left hV, hlen V hV]
      unfold OAI.PiExponentJets.W22.globalParentCutSum
      have : V.ideal.IsPrime := (hF V hV).1
      have hrewrite :
          (∑ P : OAI.PiExponentJets.W22.MinimalParentsBelow I1 V.ideal,
            Module.length (Localization.AtPrime P.val)
              (Localization.AtPrime P.val ⧸ I1.map
                (algebraMap (Poly n) (Localization.AtPrime P.val))) *
            Module.length (Localization.AtPrime V.ideal)
              (Localization.AtPrime V.ideal ⧸ (P.val ⊔ Ideal.span {f2}).map
                (algebraMap (Poly n) (Localization.AtPrime V.ideal)))) =
          ∑ P : OAI.PiExponentJets.W22.MinimalParentsBelow I1 V.ideal,
            plen P.val P.property.1 * clen V.ideal (hF V hV).1 P.val := by
        refine Finset.sum_congr rfl ?_
        intro P _
        rfl
      rw [hrewrite, toNat_sum Finset.univ _ (fun i _ => hprod i)]
      simp only [ENat.toNat_mul]
    let parents : Finset (Ideal (Poly n)) :=
      (I1.finite_minimalPrimes_of_isNoetherianRing (Poly n)).toFinset
    have hparents (P : Ideal (Poly n)) : P ∈ parents ↔ P ∈ I1.minimalPrimes := by
      simp [parents, Set.Finite.mem_toFinset]
    let plenNat : Ideal (Poly n) → ℕ := fun P =>
      if hP : P ∈ I1.minimalPrimes then (plen P hP).toNat else 0
    let clenNat : Ideal (Poly n) → AffineVariety n → ℕ := fun P V =>
      if hV : V ∈ F then (clen V.ideal (hF V hV).1 P).toNat else 0
    have hterm (V : AffineVariety n) (hV : V ∈ F) :
        (m V : ℚ) * V.degree =
          ∑ P ∈ parents.filter (fun P => P ≤ V.ideal),
            (plenNat P : ℚ) * (clenNat P V : ℚ) * V.degree := by
      have hmemP : ∀ P : Ideal (Poly n),
          P ∈ parents.filter (fun P => P ≤ V.ideal) ↔
            P ∈ I1.minimalPrimes ∧ P ≤ V.ideal := by
        intro P
        simp [Finset.mem_filter, hparents]
      let _ : Fintype {P : Ideal (Poly n) // P ∈ I1.minimalPrimes ∧ P ≤ V.ideal} :=
        OAI.PiExponentJets.W22.minimalParentsBelow_fintype I1 V.ideal
      rw [Finset.sum_subtype (parents.filter (fun P => P ≤ V.ideal)) hmemP
        (fun P => (plenNat P : ℚ) * (clenNat P V : ℚ) * V.degree)]
      have hcast : (m V : ℚ) =
          ∑ P : {P : Ideal (Poly n) // P ∈ I1.minimalPrimes ∧ P ≤ V.ideal},
            ((plen P.1 P.2.1).toNat : ℚ) *
              ((clen V.ideal (hF V hV).1 P.1).toNat : ℚ) := by
        rw [hm_sum V hV]
        have hs :
            (∑ P : OAI.PiExponentJets.W22.MinimalParentsBelow I1 V.ideal,
              (plen P.val P.property.1).toNat *
                (clen V.ideal (hF V hV).1 P.val).toNat) =
            ∑ P : {P : Ideal (Poly n) // P ∈ I1.minimalPrimes ∧ P ≤ V.ideal},
              (plen P.1 P.2.1).toNat * (clen V.ideal (hF V hV).1 P.1).toNat := rfl
        rw [hs, Nat.cast_sum]
        refine Finset.sum_congr rfl ?_
        intro P _
        rw [Nat.cast_mul]
      rw [hcast, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro P _
      simp only [plenNat, clenNat, dite_eq_left P.2.1, dite_eq_left hV]
    have hswap :
        ∑ V ∈ F, (m V : ℚ) * V.degree =
          ∑ P ∈ parents, ∑ V ∈ F.filter (fun V => P ≤ V.ideal),
            (plenNat P : ℚ) * (clenNat P V : ℚ) * V.degree := by
      have h1 : ∑ V ∈ F, (m V : ℚ) * V.degree =
          ∑ V ∈ F, ∑ P ∈ parents.filter (fun P => P ≤ V.ideal),
            (plenNat P : ℚ) * (clenNat P V : ℚ) * V.degree := by
        refine Finset.sum_congr rfl ?_
        intro V hV
        exact hterm V hV
      rw [h1]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      try simp_rw [← Finset.sum_filter]
    have hparent (P : Ideal (Poly n)) (hP : P ∈ parents) :
        ∑ V ∈ F.filter (fun V => P ≤ V.ideal),
            (plenNat P : ℚ) * (clenNat P V : ℚ) * V.degree ≤
          (f2.totalDegree : ℚ) * ((plenNat P : ℚ) * affineDegree P) := by
      have hPmem : P ∈ I1.minimalPrimes := (hparents P).mp hP
      have hPprime : P.IsPrime := hPmem.isPrime
      by_cases hf2P : f2 ∈ P
      · have hzero : ∑ V ∈ F.filter (fun V => P ≤ V.ideal),
            (plenNat P : ℚ) * (clenNat P V : ℚ) * V.degree = 0 := by
          refine Finset.sum_eq_zero ?_
          intro V hV
          have hVF : V ∈ F := (Finset.mem_filter.mp hV).1
          have hle : P ≤ V.ideal := (Finset.mem_filter.mp hV).2
          have hI2le : I2 ≤ P := by
            refine sup_le hPmem.le ?_
            exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf2P)
          have hminV : V.ideal ∈ I2.minimalPrimes := by
            have hmem : V.ideal ∈ (Ideal.span {f1} ⊔ Ideal.span {f2}).minimalPrimes := by
              simpa [AffineVariety.IsComponentOf, hspan] using hcomponents V hVF
            simpa [I2] using hmem
          have hEq : P = V.ideal :=
            le_antisymm hle (hminV.2 ⟨hPprime, hI2le⟩ hle)
          have hdimP : affineDimension P = n - 1 :=
            hypersurface_component_dimension hf1 hPmem
          have hdimV : V.dimension = n - 2 := (hF V hVF).2
          have hbad : n - 1 = n - 2 := by
            rw [← hdimP, hEq]
            simpa [AffineVariety.dimension] using hdimV
          exact False.elim (by omega)
        rw [hzero]
        exact mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _)
            (zero_le_one.trans (one_le_affineDegree P hPprime.ne_top)))
      · let Y : AffineVariety n := ⟨P, hPprime.isRadical⟩
        have hYirr : Y.IsIrreducible := by
          simpa [AffineVariety.IsIrreducible, Y] using hPprime
        have hdimY : Y.dimension = (n - 2) + 1 := by
          rw [show Y.dimension = affineDimension P by rfl,
            hypersurface_component_dimension hf1 hPmem]
          omega
        have hf2Y : f2 ∉ Y.ideal := by
          simpa [Y] using hf2P
        let G : AffineFamily.Family n := F.filter (fun V => P ≤ V.ideal)
        have hG : ∀ W ∈ G, W.IsComponentOf (Y.ideal ⊔ Ideal.span {f2}) := by
          intro W hW
          have hWF := (Finset.mem_filter.mp hW).1
          have hle := (Finset.mem_filter.mp hW).2
          simpa [AffineVariety.IsComponentOf, Y] using hchild_min W hWF hPmem hle
        obtain ⟨mCut, hmCut, hbudget⟩ :=
          weighted_cut_core Y hYirr (n - 2) hdimY f2 hf2Y G hG
        have hsumEq : ∑ V ∈ G, (clenNat P V : ℚ) * V.degree =
            ∑ V ∈ G, (mCut V : ℚ) * V.degree := by
          refine Finset.sum_congr rfl ?_
          intro V hV
          have hVF := (Finset.mem_filter.mp hV).1
          have hlen : clen V.ideal (hF V hVF).1 P =
              componentLength (Y.ideal ⊔ Ideal.span {f2}) V (hF V hVF).1 := by
            simp only [clen, componentLength, Y]
          simp only [clenNat, dite_eq_left hVF, hlen, hmCut V hV (hF V hVF).1,
            ENat.toNat_natCast]
        have hfact : ∑ V ∈ G, (plenNat P : ℚ) * (clenNat P V : ℚ) * V.degree =
            (plenNat P : ℚ) * ∑ V ∈ G, (clenNat P V : ℚ) * V.degree := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro V _
          rw [mul_assoc]
        calc
          ∑ V ∈ G, (plenNat P : ℚ) * (clenNat P V : ℚ) * V.degree
              = (plenNat P : ℚ) * ∑ V ∈ G, (clenNat P V : ℚ) * V.degree := hfact
          _ = (plenNat P : ℚ) * ∑ V ∈ G, (mCut V : ℚ) * V.degree := by rw [hsumEq]
          _ ≤ (plenNat P : ℚ) * ((f2.totalDegree : ℚ) * Y.degree) :=
              mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _)
          _ = (f2.totalDegree : ℚ) * ((plenNat P : ℚ) * affineDegree P) := by
              rw [show Y.degree = affineDegree P by rfl, mul_left_comm]
    have hfirst : ∑ P ∈ parents, (plenNat P : ℚ) * affineDegree P ≤
        (f1.totalDegree : ℚ) * (AffineVariety.whole (n := n)).degree := by
      have hrad (P : {P : Ideal (Poly n) // P ∈ parents}) : P.1.IsRadical :=
        ((hparents P.1).mp P.2).isPrime.isRadical
      let toVar : {P : Ideal (Poly n) // P ∈ parents} → AffineVariety n :=
        fun P => ⟨P.1, hrad P⟩
      let hypFamily : AffineFamily.Family n := parents.attach.image toVar
      have hinj : Set.InjOn toVar parents.attach := by
        intro a _ b _ h
        exact Subtype.ext (congrArg AffineVariety.ideal h)
      have hwholeIrr : (AffineVariety.whole (n := n)).IsIrreducible := by
        rw [AffineVariety.IsIrreducible, hwholeBot]
        exact Ideal.isPrime_bot
      have hdimWhole : (AffineVariety.whole (n := n)).dimension = (n - 1) + 1 := by
        rw [whole_dimension]
        omega
      have hf1out : f1 ∉ (AffineVariety.whole (n := n)).ideal := by
        rw [hwholeBot]
        intro hmem
        exact hf1 (Ideal.mem_bot.mp hmem)
      have hhypComp : ∀ W ∈ hypFamily,
          W.IsComponentOf
            ((AffineVariety.whole (n := n)).ideal ⊔ Ideal.span {f1}) := by
        intro W hW
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hW
        rw [hwholeBot, bot_sup_eq]
        simpa [AffineVariety.IsComponentOf, toVar, I1] using (hparents P.1).mp P.2
      obtain ⟨mHyp, hmHyp, hbudget⟩ := weighted_cut_core (AffineVariety.whole (n := n))
        hwholeIrr (n - 1) hdimWhole f1 hf1out hypFamily hhypComp
      have hmemEq : ∑ W ∈ hypFamily, (mHyp W : ℚ) * W.degree =
          ∑ P ∈ parents, (plenNat P : ℚ) * affineDegree P := by
        rw [Finset.sum_image hinj]
        have hpoint : ∑ P ∈ parents.attach, (mHyp (toVar P) : ℚ) * (toVar P).degree =
            ∑ P ∈ parents.attach, (plenNat P.1 : ℚ) * affineDegree P.1 := by
          refine Finset.sum_congr rfl ?_
          intro P _
          have hPmem := (hparents P.1).mp P.2
          have hIrr : (toVar P).IsIrreducible := by
            simpa [AffineVariety.IsIrreducible, toVar] using hPmem.isPrime
          have hIn : toVar P ∈ hypFamily :=
            Finset.mem_image_of_mem toVar (Finset.mem_attach parents P)
          have hlen : plen P.1 hPmem =
              componentLength
                ((AffineVariety.whole (n := n)).ideal ⊔ Ideal.span {f1})
                (toVar P) hIrr := by
            rw [hwholeBot, bot_sup_eq]
            rfl
          have hnat : mHyp (toVar P) = plenNat P.1 := by
            simp only [plenNat, dite_eq_left hPmem]
            rw [← ENat.toNat_natCast (mHyp (toVar P))]
            exact congrArg ENat.toNat
              ((hlen.trans (hmHyp (toVar P) hIn hIrr)).symm)
          simp only [hnat, AffineVariety.degree, toVar]
        rw [hpoint]
        exact Finset.sum_attach parents (fun P => (plenNat P : ℚ) * affineDegree P)
      exact hmemEq.symm.trans_le hbudget
    have hprodDeg : ∏ i, ((f i).totalDegree : ℚ) =
        ((f 0).totalDegree : ℚ) * ((f 1).totalDegree : ℚ) := by
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.succ_zero_eq_one']
    calc
      ∑ V ∈ F, (m V : ℚ) * V.degree
          = ∑ P ∈ parents, ∑ V ∈ F.filter (fun V => P ≤ V.ideal),
              (plenNat P : ℚ) * (clenNat P V : ℚ) * V.degree := hswap
      _ ≤ ∑ P ∈ parents,
            (f2.totalDegree : ℚ) * ((plenNat P : ℚ) * affineDegree P) :=
          Finset.sum_le_sum hparent
      _ = (f2.totalDegree : ℚ) *
            ∑ P ∈ parents, (plenNat P : ℚ) * affineDegree P :=
          (Finset.mul_sum parents
            (fun P => (plenNat P : ℚ) * affineDegree P) (f2.totalDegree : ℚ)).symm
      _ ≤ (f2.totalDegree : ℚ) *
            ((f1.totalDegree : ℚ) * (AffineVariety.whole (n := n)).degree) :=
          mul_le_mul_of_nonneg_left hfirst (Nat.cast_nonneg _)
      _ = ((f 0).totalDegree : ℚ) * ((f 1).totalDegree : ℚ) := by
          simp only [whole_degree, f1, f2, mul_one]
          ring
      _ = ∏ i, ((f i).totalDegree : ℚ) := hprodDeg.symm
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.MAConeAux
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
local instance ddLocal307x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem mACone_projective_nonempty {n : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) : V.points.Nonempty := by
  classical
  by_contra hne
  have hcone : V.affineCone.points ⊆ ({0} : Set (Point n)) := by
    intro x hx
    by_contra hnot
    have hx0 : x ≠ 0 := by simpa using hnot
    have hproj : Projectivization.mk ℂ x hx0 ∈ V.points :=
      (ProjectiveVariety.mem_points_mk_iff V x hx0).2 hx
    exact hne ⟨Projectivization.mk ℂ x hx0, hproj⟩
  have hcoord : ∀ i : Fin n, MvPolynomial.X i ∈ V.ideal := by
    intro i
    change MvPolynomial.X i ∈ V.affineCone.ideal
    rw [← AffineVariety.vanishingIdeal_points V.affineCone,
      MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := by simpa using hcone hx
    subst x
    simp
  have hone : (1 : Poly n) ∈ V.ideal := by
    apply V.isSaturated
    intro i
    exact ⟨1, by simpa using hcoord i⟩
  exact hV.ne_top (V.ideal.eq_top_iff_one.mpr hone)
theorem mACone_minimalPrime_homogeneous {n : ℕ} (I : Ideal (Poly n))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ))
    (P : Ideal (Poly n)) (hP : P ∈ I.minimalPrimes) :
    P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := by
  classical
  have hPmin : I.IsMinimalPrime P := hP
  have hPprime : P.IsPrime := hPmin.isPrime
  have hIP : I ≤ P := hPmin.le
  have : P.IsPrime := hPprime
  let A := MvPolynomial.homogeneousSubmodule (Fin n) ℂ
  let H : Ideal (Poly n) := (P.homogeneousCore A).toIdeal
  have hHle : H ≤ P := Ideal.toIdeal_homogeneousCore_le A _
  have hHprime : H.IsPrime := hPprime.homogeneousCore
  have hIH : I ≤ H := by
    have hcoreI : (I.homogeneousCore A).toIdeal = I := hI.toIdeal_homogeneousCore_eq_self
    have hmono : (I.homogeneousCore A) ≤ (P.homogeneousCore A) :=
      Ideal.homogeneousCore_mono A hIP
    have hmonoIdeal : (I.homogeneousCore A).toIdeal ≤ (P.homogeneousCore A).toIdeal :=
      hmono
    rwa [hcoreI] at hmonoIdeal
  have hHP : H = P := hPmin.eq_of_le ⟨hHprime, hIH⟩ hHle
  rw [← hHP]
  exact (P.homogeneousCore A).isHomogeneous
theorem mACone_prime_dim2_principal {P : Ideal (Poly 3)} [P.IsPrime]
    (hPdim : OAI.QuarticPowerFree.affineDimension P = 2) :
    ∃ q : Poly 3, Prime q ∧ Ideal.span {q} = P := by
  classical
  have hsum := affineDimension_add_height (Q := P)
  rw [hPdim] at hsum
  have hht : P.height = 1 := by
    have hne : P.height ≠ ⊤ := by
      intro htop
      rw [htop, add_top] at hsum
      exact ENat.top_ne_natCast 3 hsum
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hm, ← Nat.cast_add] at hsum
    have hnat : 2 + m = 3 := Nat.cast_injective hsum
    have hm1 : m = 1 := by omega
    rw [← hm]
    exact (congr_arg (Nat.cast : ℕ → ℕ∞) hm1).trans Nat.cast_one
  have hprincipal : P.IsPrincipal :=
    UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hht
  obtain ⟨q, hq⟩ := hprincipal
  have hqne : q ≠ 0 := by
    intro hz
    have hbot : P = ⊥ := by rw [hq, hz, Ideal.span_singleton_eq_bot]
    have hht0 : P.height = 0 := by rw [hbot, Ideal.height_eq_zero_iff_eq_bot.mpr rfl]
    rw [hht] at hht0
    exact one_ne_zero hht0
  have hspanPrime : (Ideal.span {q}).IsPrime := by
    have hPprime : P.IsPrime := inferInstance
    rwa [hq] at hPprime
  have hprime : Prime q := (Ideal.span_singleton_prime hqne).mp hspanPrime
  exact ⟨q, hprime, hq.symm⟩
theorem mACone_principal_homogeneous {P : Ideal (Poly 3)}
    (hPhom : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ))
    (q : Poly 3) (hprime : Prime q) (hP : Ideal.span {q} = P) :
    q.IsHomogeneous q.totalDegree := by
  classical
  have hqne : q ≠ 0 := hprime.ne_zero
  have hqmem : q ∈ P := by rw [← hP]; exact Ideal.mem_span_singleton_self q
  set D := q.totalDegree with hD
  have hcomp : ∀ d : ℕ, q ∣ MvPolynomial.homogeneousComponent d q := by
    intro d
    have hmem : MvPolynomial.homogeneousComponent d q ∈ P :=
      MvPolynomial.homogeneousComponent_mem_of_mem hPhom hqmem d
    rw [← hP] at hmem
    exact Ideal.mem_span_singleton.mp hmem
  have hsum := MvPolynomial.sum_homogeneousComponent q
  rw [← hD] at hsum
  have hsingle : (∑ i ∈ Finset.range (D + 1),
      MvPolynomial.homogeneousComponent i q) =
      MvPolynomial.homogeneousComponent D q := by
    apply Finset.sum_eq_single D
    · intro b hb hbne
      have hbD : b < D := by
        have hble : b ≤ D := by
          have hmem : b ∈ Finset.range (D + 1) := hb
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
        omega
      have hzero : MvPolynomial.homogeneousComponent b q = 0 := by
        by_contra hnz
        have hhom : (MvPolynomial.homogeneousComponent b q).IsHomogeneous b :=
          MvPolynomial.homogeneousComponent_isHomogeneous b q
        have htd : (MvPolynomial.homogeneousComponent b q).totalDegree = b :=
          hhom.totalDegree hnz
        have hle : q.totalDegree ≤ (MvPolynomial.homogeneousComponent b q).totalDegree :=
          MvPolynomial.totalDegree_le_of_dvd_of_isDomain (hcomp b) hnz
        omega
      exact hzero
    · intro hmem
      have hlt : D < D + 1 := Nat.lt_succ_self _
      have hmem' : D ∈ Finset.range (D + 1) := Finset.mem_range.mpr hlt
      exact False.elim (hmem hmem')
  rw [hsingle] at hsum
  have hqeq : q = MvPolynomial.homogeneousComponent D q := hsum.symm
  rw [hqeq]
  exact MvPolynomial.homogeneousComponent_isHomogeneous D q
theorem mACone_mem_span_X_of_eval_zero {f : Poly 3}
    (hf : MvPolynomial.eval 0 f = 0) :
    f ∈ Ideal.span (Set.range (MvPolynomial.X : Fin 3 → Poly 3)) := by
  classical
  have hcoeff0 : f.coeff 0 = 0 := by
    have heval : MvPolynomial.eval (0 : Fin 3 → ℂ) f = f.coeff 0 := by
      simp [MvPolynomial.constantCoeff_eq]
    rw [heval] at hf
    exact hf
  have hsum : f = ∑ s ∈ f.support, MvPolynomial.monomial s (f.coeff s) :=
    MvPolynomial.as_sum f
  rw [hsum]
  apply Ideal.sum_mem
  intro s hs
  have hcoeffne : f.coeff s ≠ 0 := Finsupp.mem_support_iff.mp hs
  have hsne : s ≠ 0 := by
    intro hz
    subst hz
    exact hcoeffne hcoeff0
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, s i ≠ 0 := by
    have hsup_ne : s.support ≠ ∅ := by
      intro hempty
      apply hsne
      exact Finsupp.support_eq_empty.mp hempty
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hsup_ne
    exact ⟨i, Finsupp.mem_support_iff.mp hi⟩
  have hdvd : MvPolynomial.X i ∣ MvPolynomial.monomial s (f.coeff s) := by
    rw [MvPolynomial.X_dvd_monomial]
    exact Or.inr hi
  have hmem_single : MvPolynomial.monomial s (f.coeff s) ∈ Ideal.span ({MvPolynomial.X i} : Set (Poly 3)) :=
    Ideal.mem_span_singleton.mpr hdvd
  have hle : Ideal.span ({MvPolynomial.X i} : Set (Poly 3)) ≤
      Ideal.span (Set.range (MvPolynomial.X : Fin 3 → Poly 3)) := by
    apply Ideal.span_mono
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact Set.mem_range_self i
  exact hle hmem_single
theorem mACone_homogeneous_eval_zero {P : Ideal (Poly 3)} [P.IsPrime]
    (hPhom : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ))
    (f : Poly 3) (hf : f ∈ P) : MvPolynomial.eval 0 f = 0 := by
  classical
  have htop : P ≠ ⊤ := (inferInstance : P.IsPrime).ne_top
  have hmem0 : MvPolynomial.homogeneousComponent 0 f ∈ P :=
    MvPolynomial.homogeneousComponent_mem_of_mem hPhom hf 0
  have hcomp0 : MvPolynomial.homogeneousComponent 0 f = MvPolynomial.C (f.coeff 0) := by
    simp [MvPolynomial.homogeneousComponent_zero]
  have hcoeff0 : f.coeff 0 = 0 := by
    by_contra hne
    have hunitC : IsUnit (MvPolynomial.C (f.coeff 0) : Poly 3) := by
      have hunit : IsUnit (f.coeff 0 : ℂ) := isUnit_iff_ne_zero.mpr hne
      exact hunit.map (MvPolynomial.C : ℂ →+* Poly 3)
    have hunit : IsUnit (MvPolynomial.homogeneousComponent 0 f : Poly 3) := by
      rw [hcomp0]
      exact hunitC
    exact htop (Ideal.eq_top_of_isUnit_mem P hmem0 hunit)
  have heval : MvPolynomial.eval (0 : Fin 3 → ℂ) f = f.coeff 0 := by
    simp [MvPolynomial.constantCoeff_eq]
  rw [heval, hcoeff0]
theorem mACone_exists_minimal_with_nonzero {C : ProjectiveVariety 3}
    (hne : C.points.Nonempty) :
    ∃ P ∈ C.ideal.minimalPrimes, ∃ x : Point 3, x ≠ 0 ∧
      x ∈ MvPolynomial.zeroLocus ℂ P := by
  classical
  obtain ⟨p, hp⟩ := hne
  have hrep_ne : p.rep ≠ 0 := p.rep_nonzero
  have hrep_mk : Projectivization.mk ℂ p.rep hrep_ne = p := Projectivization.mk_rep p
  have hrep_cone : p.rep ∈ MvPolynomial.zeroLocus ℂ C.ideal := by
    have hmem : Projectivization.mk ℂ p.rep hrep_ne ∈ C.points := by
      rwa [hrep_mk]
    exact (ProjectiveVariety.mem_points_mk_iff C p.rep hrep_ne).mp hmem
  have hle : C.ideal ≤ DistinctDistances.pointIdeal p.rep := by
    intro f hf
    have hzero := (MvPolynomial.mem_zeroLocus_iff.mp hrep_cone) f hf
    change f ∈ MvPolynomial.vanishingIdeal ℂ ({p.rep} : Set (Point 3))
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simpa [MvPolynomial.aeval_eq_eval] using hzero
  have hmax := DistinctDistances.pointIdeal_isMaximal p.rep
  have hprime : (DistinctDistances.pointIdeal p.rep).IsPrime := hmax.isPrime
  haveI := hprime
  obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨P, hPmin, p.rep, hrep_ne, ?_⟩
  rw [MvPolynomial.mem_zeroLocus_iff]
  intro f hf
  have hmem : f ∈ DistinctDistances.pointIdeal p.rep := hPle hf
  change f ∈ MvPolynomial.vanishingIdeal ℂ ({p.rep} : Set (Point 3)) at hmem
  have heval := (MvPolynomial.mem_vanishingIdeal_singleton_iff p.rep f).mp hmem
  simpa [MvPolynomial.aeval_eq_eval] using heval
theorem mACone_no_minimal_contains_X {C : ProjectiveVariety 3}
    (hne : C.points.Nonempty) (P1 : Ideal (Poly 3)) (hP1 : P1 ∈ C.ideal.minimalPrimes) :
    ∃ i : Fin 3, MvPolynomial.X i ∉ P1 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hP1min : C.ideal.IsMinimalPrime P1 := hP1
  have hP1prime : P1.IsPrime := hP1min.isPrime
  obtain ⟨P0, hP0min, x0, hx0ne, hx0mem⟩ := mACone_exists_minimal_with_nonzero hne
  have hP0prime : P0.IsPrime := hP0min.isPrime
  have hP0le : C.ideal ≤ P0 := hP0min.le
  have hP0hom : P0.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ) :=
    mACone_minimalPrime_homogeneous C.ideal C.isHomogeneous P0 hP0min
  haveI := hP0prime
  have hP0leSpan : P0 ≤ Ideal.span (Set.range (MvPolynomial.X : Fin 3 → Poly 3)) := by
    intro f hf
    have heval : MvPolynomial.eval (0 : Fin 3 → ℂ) f = 0 :=
      mACone_homogeneous_eval_zero hP0hom f hf
    exact mACone_mem_span_X_of_eval_zero heval
  have hSpanleP1 : Ideal.span (Set.range (MvPolynomial.X : Fin 3 → Poly 3)) ≤ P1 := by
    apply Ideal.span_le.mpr
    intro y hy
    obtain ⟨i, rfl⟩ := Set.mem_range.mp hy
    exact hcon i
  have hP0leP1 : P0 ≤ P1 := hP0leSpan.trans hSpanleP1
  have hIP0 : C.ideal ≤ P0 := hP0min.le
  have heq : P0 = P1 := hP1min.eq_of_le ⟨hP0prime, hIP0⟩ hP0leP1
  have hx0P1 : x0 ∈ MvPolynomial.zeroLocus ℂ P1 := heq ▸ hx0mem
  have hx0zero : x0 = 0 := by
    funext i
    have hXi : MvPolynomial.X i ∈ P1 := hcon i
    have hzero := (MvPolynomial.mem_zeroLocus_iff.mp hx0P1) (MvPolynomial.X i) hXi
    simpa [MvPolynomial.aeval_eq_eval] using hzero
  exact hx0ne hx0zero
theorem mACone_prime_saturated {P : Ideal (Poly 3)} [P.IsPrime]
    (hX : ∃ i : Fin 3, MvPolynomial.X i ∉ P) : IrrelevantSaturated P := by
  classical
  obtain ⟨i0, hi0⟩ := hX
  intro f hf
  obtain ⟨r, hr⟩ := hf i0
  have aux : ∀ r : ℕ, MvPolynomial.X i0 ^ r * f ∈ P → f ∈ P := by
    intro r
    induction r with
    | zero =>
      intro h
      simpa using h
    | succ r ih =>
      intro h
      have hpow : MvPolynomial.X i0 ^ (r + 1) * f =
          MvPolynomial.X i0 * (MvPolynomial.X i0 ^ r * f) := by
        ring
      rw [hpow] at h
      have hprime : P.IsPrime := inferInstance
      rcases hprime.mem_or_mem h with hXi | hrest
      · exact False.elim (hi0 hXi)
      · exact ih hrest
  exact aux r hr
theorem mACone_plane_curve_equation (C : ProjectiveVariety 3) (hC : C.IsPure 1)
    (hne : C.points.Nonempty) :
    ∃ f : Poly 3, f ≠ 0 ∧ f.IsHomogeneous f.totalDegree ∧ C.ideal = Ideal.span {f} := by
  classical
  have hcomp : ∀ W : C.Component, ∃ q : Poly 3, Prime q ∧ q.IsHomogeneous q.totalDegree ∧
      Ideal.span {q} = W.val.ideal := by
    intro W
    have hWmin : C.ideal.IsMinimalPrime W.val.ideal := W.property
    have hWprime : W.val.ideal.IsPrime := hWmin.isPrime
    haveI := hWprime
    have hdim1 : W.val.dimension = 1 := hC W
    have hWne : W.val.points.Nonempty :=
      mACone_projective_nonempty W.val W.property.isPrime
    have hcone : W.val.affineCone.dimension = 2 := by
      rw [ProjectiveVariety.dimension_cone W.val hWne, hdim1]
    have hdim2 : OAI.QuarticPowerFree.affineDimension W.val.ideal = 2 := hcone
    obtain ⟨q, hqprime, hqspan⟩ := mACone_prime_dim2_principal hdim2
    have hqhom : q.IsHomogeneous q.totalDegree :=
      mACone_principal_homogeneous W.val.isHomogeneous q hqprime hqspan
    exact ⟨q, hqprime, hqhom, hqspan⟩
  choose q hqprime hqhom hqspan using hcomp
  let f : Poly 3 := ∏ W : C.Component, q W
  have hqne : ∀ W : C.Component, q W ≠ 0 := fun W => (hqprime W).ne_zero
  have hfne : f ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun W _ => hqne W)
  have hpair : ((Finset.univ : Finset C.Component) : Set C.Component).Pairwise (IsRelPrime.onFun q) := by
    intro W1 hW1 W2 hW2 hne12
    show IsRelPrime (q W1) (q W2)
    intro d hd1 hd2
    have hirr1 : Irreducible (q W1) := (hqprime W1).irreducible
    obtain ⟨k1, hk1⟩ := hd1
    rcases hirr1.isUnit_or_isUnit hk1 with hunit_d | hunit_k1
    · exact hunit_d
    ·
      obtain ⟨k2, hk2⟩ := hd2
      have hdiv12 : q W1 ∣ q W2 := by
        obtain ⟨u, hu⟩ := hunit_k1
        have hk1u : q W1 = d * (u : Poly 3) := hu.symm ▸ hk1
        have hq1d : q W1 ∣ d := by
          refine ⟨((u⁻¹ : (Poly 3)ˣ) : Poly 3), ?_⟩
          have hunit_inv : (u : Poly 3) * (((u⁻¹ : (Poly 3)ˣ)) : Poly 3) = 1 := by simp
          calc
            d = d * 1 := by rw [mul_one]
            _ = d * ((u : Poly 3) * (((u⁻¹ : (Poly 3)ˣ)) : Poly 3)) := by rw [hunit_inv]
            _ = (d * (u : Poly 3)) * (((u⁻¹ : (Poly 3)ˣ)) : Poly 3) := by rw [mul_assoc]
            _ = q W1 * (((u⁻¹ : (Poly 3)ˣ)) : Poly 3) := by rw [← hk1u]
        exact dvd_trans hq1d ⟨k2, hk2⟩
      have hspan_le : Ideal.span ({q W2} : Set (Poly 3)) ≤ Ideal.span ({q W1} : Set (Poly 3)) := by
        apply Ideal.span_le.mpr
        intro y hy
        obtain rfl := Set.mem_singleton_iff.mp hy
        exact Ideal.mem_span_singleton.mpr hdiv12
      have hideal_le : W2.val.ideal ≤ W1.val.ideal := by
        rw [← hqspan W2, ← hqspan W1]
        exact hspan_le
      have hW2min : C.ideal.IsMinimalPrime W2.val.ideal := W2.property
      have hW1min : C.ideal.IsMinimalPrime W1.val.ideal := W1.property
      have hW2prime : W2.val.ideal.IsPrime := hW2min.isPrime
      have hCle : C.ideal ≤ W2.val.ideal := hW2min.le
      have heq : W2.val.ideal = W1.val.ideal := hW1min.eq_of_le ⟨hW2prime, hCle⟩ hideal_le
      have hvaleq : W1.val = W2.val := ProjectiveVariety.ext heq.symm
      have hsubeq : W1 = W2 := Subtype.ext hvaleq
      exact False.elim (hne12 hsubeq)
  have hfhom_sum : f.IsHomogeneous (∑ W : C.Component, (q W).totalDegree) := by
    have hhom_each : ∀ W ∈ (Finset.univ : Finset C.Component), (q W).IsHomogeneous (q W).totalDegree :=
      fun W _ => hqhom W
    have hprod := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset C.Component) q
      (fun W => (q W).totalDegree) hhom_each
    simpa [f] using hprod
  have hftotal : f.totalDegree = ∑ W : C.Component, (q W).totalDegree :=
    hfhom_sum.totalDegree hfne
  have hfhom : f.IsHomogeneous f.totalDegree := by rw [hftotal]; exact hfhom_sum
  have hclass : ∀ P ∈ C.ideal.minimalPrimes, ∃ W : C.Component, W.val.ideal = P := by
    intro P hP
    have hPmin : C.ideal.IsMinimalPrime P := hP
    have hPprime : P.IsPrime := hPmin.isPrime
    haveI := hPprime
    have hPhom : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ) :=
      mACone_minimalPrime_homogeneous C.ideal C.isHomogeneous P hP
    obtain ⟨i, hi⟩ := mACone_no_minimal_contains_X hne P hP
    have hPsat : IrrelevantSaturated P := mACone_prime_saturated ⟨i, hi⟩
    have hPrad : P.IsRadical := hPprime.isRadical
    let Wp : ProjectiveVariety 3 := ⟨P, hPrad, hPhom, hPsat⟩
    have hWcomp : Wp.IsComponentOf C := hP
    exact ⟨⟨Wp, hWcomp⟩, rfl⟩
  have hCleSpan : C.ideal ≤ Ideal.span {f} := by
    intro g hg
    have hdiv_each : ∀ W ∈ (Finset.univ : Finset C.Component), q W ∣ g := by
      intro W _
      have hgle : g ∈ W.val.ideal := (W.property.le) hg
      rw [← hqspan W] at hgle
      exact Ideal.mem_span_singleton.mp hgle
    have hprod_dvd : f ∣ g := by
      have hpair' : ((Finset.univ : Finset C.Component) : Set C.Component).Pairwise (IsRelPrime.onFun q) := hpair
      have hprod : (∏ W ∈ (Finset.univ : Finset C.Component), q W) ∣ g :=
        Finset.prod_dvd_of_isRelPrime hpair' hdiv_each
      simpa [f] using hprod
    exact Ideal.mem_span_singleton.mpr hprod_dvd
  have hSpanleC : Ideal.span {f} ≤ C.ideal := by
    apply Ideal.span_le.mpr
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    have hrad : sInf C.ideal.minimalPrimes = C.ideal := by
      rw [Ideal.sInf_minimalPrimes, C.isRadical.radical]
    rw [← hrad]
    apply Ideal.mem_sInf.mpr
    intro P hP
    obtain ⟨W, hW⟩ := hclass P hP
    have hfW : f ∈ W.val.ideal := by
      have hmem : q W ∈ W.val.ideal := by rw [← hqspan W]; exact Ideal.mem_span_singleton_self _
      have hprod_mem : (∏ V : C.Component, q V) ∈ W.val.ideal := by
        have hfactor : q W ∣ (∏ V : C.Component, q V) := Finset.dvd_prod_of_mem _ (Finset.mem_univ W)
        obtain ⟨k, hk⟩ := hfactor
        rw [hk]
        exact W.val.ideal.mul_mem_right _ hmem
      simpa [f] using hprod_mem
    rw [← hW]
    exact hfW
  refine ⟨f, hfne, hfhom, ?_⟩
  exact le_antisymm hCleSpan hSpanleC
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.LocalGermSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical Topology
theorem localizedIdeal_membership_denominator {n : ℕ} (I : Ideal (Poly n))
    (x : Point n) (f : Poly n)
    (hf : algebraMap (Poly n) (PointLocalRing x) f ∈ localizedIdeal I x) :
    ∃ g : Poly n, MvPolynomial.eval x g ≠ 0 ∧ g*f ∈ I := by
  obtain ⟨g, hg, hgf⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (pointIdeal x).primeCompl
      (PointLocalRing x) I f).mp hf
  refine ⟨g, ?_, hgf⟩
  have hg' : g ∉ pointIdeal x := hg
  simpa only [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff,
    MvPolynomial.aeval_eq_eval] using hg'
theorem localizedIdeal_le_principal_open {n : ℕ} (I J : Ideal (Poly n))
    (x : Point n) (hIJ : localizedIdeal I x ≤ localizedIdeal J x) :
    ∃ g : Poly n, MvPolynomial.eval x g ≠ 0 ∧ ∀ y : Point n,
      MvPolynomial.eval y g ≠ 0 →
        y ∈ MvPolynomial.zeroLocus ℂ J → y ∈ MvPolynomial.zeroLocus ℂ I := by
  obtain ⟨s, hs⟩ := I.fg_of_isNoetherianRing
  have hgen (f : s) : ∃ g : Poly n, MvPolynomial.eval x g ≠ 0 ∧ g*f.val ∈ J := by
    apply localizedIdeal_membership_denominator J x f.val
    apply hIJ
    apply Ideal.mem_map_of_mem
    rw [← hs]
    exact Ideal.subset_span f.property
  choose denominators hden using hgen
  let g : Poly n := ∏ f : s, denominators f
  have hg (y : Point n) : MvPolynomial.eval y g =
      ∏ f : s, MvPolynomial.eval y (denominators f) := by simp only [g, map_prod]
  refine ⟨g, ?_, ?_⟩
  · rw [hg]
    exact Finset.prod_ne_zero_iff.mpr (fun f _ => (hden f).1)
  · intro y hgy hy
    rw [← hs, MvPolynomial.zeroLocus_span]
    intro f hf
    let i : s := ⟨f, hf⟩
    have hdi : MvPolynomial.eval y (denominators i) ≠ 0 := by
      rw [hg] at hgy
      exact Finset.prod_ne_zero_iff.mp hgy i (Finset.mem_univ i)
    have hzero : MvPolynomial.eval y (denominators i * f) = 0 := by
      simpa only [MvPolynomial.aeval_eq_eval] using hy _ (hden i).2
    rw [map_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hdi
theorem sameGermAt_of_localizedIdeal_eq {n : ℕ} (V W : AffineVariety n)
    (x : Point n) (h : localizedIdeal V.ideal x = localizedIdeal W.ideal x) :
    SameGermAt V W x := by
  obtain ⟨g, hg, hWV⟩ := localizedIdeal_le_principal_open V.ideal W.ideal x h.le
  obtain ⟨f, hf, hVW⟩ := localizedIdeal_le_principal_open W.ideal V.ideal x h.symm.le
  have hnear : ∀ᶠ y : Point n in nhds x, MvPolynomial.eval y (g*f) ≠ 0 := by
    exact (isOpen_ne.preimage (MvPolynomial.continuous_eval (g*f))).mem_nhds
      (by
        change MvPolynomial.eval x (g*f) ≠ 0
        rw [map_mul]
        exact mul_ne_zero hg hf)
  filter_upwards [hnear] with y hy
  have hy' := mul_ne_zero_iff.mp (show MvPolynomial.eval y g * MvPolynomial.eval y f ≠ 0
    by simpa only [map_mul] using hy)
  exact ⟨hVW y hy'.2, hWV y hy'.1⟩
theorem localizedPrime_contraction {n : ℕ} (P : Ideal (Poly n)) (hP : P.IsPrime)
    (x : Point n) (hx : x ∈ MvPolynomial.zeroLocus ℂ P) :
    (localizedIdeal P x).comap (algebraMap (Poly n) (PointLocalRing x)) = P := by
  ext f
  constructor
  · intro hf
    obtain ⟨g, hg, hgf⟩ := localizedIdeal_membership_denominator P x f hf
    have hnot : g ∉ P := by
      intro hgP
      exact hg (by simpa only [MvPolynomial.aeval_eq_eval] using hx g hgP)
    exact (hP.mem_or_mem hgf).resolve_left hnot
  · intro hf
    exact Ideal.mem_map_of_mem _ hf
theorem affineVariety_eq_of_localizedIdeal_eq {n : ℕ} (V W : AffineVariety n)
    (hV : V.IsIrreducible) (hW : W.IsIrreducible) (x : Point n)
    (hxV : x ∈ V.points) (hxW : x ∈ W.points)
    (h : localizedIdeal V.ideal x = localizedIdeal W.ideal x) : V = W := by
  apply AffineVariety.ext
  calc
    V.ideal = (localizedIdeal V.ideal x).comap (algebraMap (Poly n) (PointLocalRing x)) :=
      (localizedPrime_contraction V.ideal hV x hxV).symm
    _ = (localizedIdeal W.ideal x).comap (algebraMap (Poly n) (PointLocalRing x)) := by rw [h]
    _ = W.ideal := localizedPrime_contraction W.ideal hW x hxW
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RegularityRankSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem regularity_linear_monomial_lifting {n : ℕ} {Ω : Type*}
    [Field Ω] [Algebra ℂ Ω] (V : AffineVariety n) (k r q D : ℕ)
    (hqD : q ≤ D) (t : Fin k → Ω) (ht : AlgebraicIndependent ℂ t)
    (base : Fin k → Poly n) (hbase : ∀ j, (base j).totalDegree ≤ 1)
    (transverse : Fin r → Poly n)
    (htransverse : ∀ i, (transverse i).totalDegree ≤ q)
    (psi : Poly n →ₗ[ℂ] (Fin r → Ω))
    (hkernel : ∀ f : Poly n, f ∈ V.ideal → f.totalDegree ≤ D → psi f = 0)
    (hmult : ∀ (f : Poly n) (p : Poly k),
      psi (f * MvPolynomial.aeval base p) = MvPolynomial.aeval t p • psi f)
    (hindependent : LinearIndependent Ω (fun i => psi (transverse i))) :
    (r : ℚ) * ((D-q+k).choose k : ℚ) ≤ (V.hilbert D : ℚ) := by
  classical
  let A := OAI.QuarticPowerFree.simplexExponents k (D-q)
  let Alpha := {a : Fin k →₀ ℕ // a ∈ A}
  let Idx := Fin r × Alpha
  let baseEval : MvPolynomial (Fin k) ℂ →ₐ[ℂ] Poly n := MvPolynomial.aeval base
  let baseMono (a : Alpha) : Poly n :=
    baseEval (MvPolynomial.monomial a.val 1)
  let p (z : Idx) : Poly n := transverse z.1 * baseMono z.2
  have hbaseDegree (a : Alpha) : (baseMono a).totalDegree ≤ a.val.degree := by
    change (MvPolynomial.aeval base (MvPolynomial.monomial a.val 1)).totalDegree ≤ _
    rw [MvPolynomial.aeval_monomial]
    simp only [map_one, one_mul]
    calc
      (a.val.prod fun j e => base j ^ e).totalDegree ≤
          ∑ j : Fin k, (base j ^ a.val j).totalDegree := by
        rw [Finsupp.prod_fintype _ _ (by intro j; simp)]
        simpa using
          (MvPolynomial.totalDegree_finsetProd Finset.univ fun j => base j ^ a.val j)
      _ ≤ ∑ j : Fin k, a.val j := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          (base j ^ a.val j).totalDegree ≤ a.val j * (base j).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
          _ ≤ a.val j := by
            simpa using Nat.mul_le_mul_left (a.val j) (hbase j)
      _ = a.val.degree := (Finsupp.degree_eq_sum _).symm
  have hpDegree (z : Idx) : (p z).totalDegree ≤ D := by
    have ha := (OAI.QuarticPowerFree.mem_simplexExponents z.2.val).mp z.2.property
    calc
      (p z).totalDegree ≤ (transverse z.1).totalDegree + (baseMono z.2).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ q + (D-q) := Nat.add_le_add (htransverse z.1) (hbaseDegree z.2 |>.trans ha)
      _ ≤ D := by omega
  let monEval (a : Alpha) : Ω :=
    MvPolynomial.aeval t (MvPolynomial.monomial a.val (1 : ℂ))
  let w (i : Fin r) : Fin r → Ω := psi (transverse i)
  have hfacet (z : Idx) : psi (p z) = monEval z.2 • w z.1 := by
    exact hmult (transverse z.1) (MvPolynomial.monomial z.2.val 1)
  let v (z : Idx) : V.restrictionSpace D :=
    ⟨Ideal.Quotient.mk V.ideal (p z), by
      change Ideal.Quotient.mk V.ideal (p z) ∈
        (OAI.QuarticPowerFree.totalSpace D).map
          (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap
      apply Submodule.mem_map.mpr
      exact ⟨p z, OAI.QuarticPowerFree.mem_totalSpace.mpr (hpDegree z), rfl⟩⟩
  have hquotientLI : LinearIndependent ℂ
      (fun z : Idx => Ideal.Quotient.mk V.ideal (p z)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let P (i : Fin r) : MvPolynomial (Fin k) ℂ :=
      ∑ a : Alpha, MvPolynomial.C (c (i, a)) * MvPolynomial.monomial a.val 1
    have hPEval (i : Fin r) :
        MvPolynomial.aeval t (P i) =
          ∑ a : Alpha, algebraMap ℂ Ω (c (i, a)) * monEval a := by
      simp [P, monEval]
    have hsumIdeal : (∑ z : Idx, c z • p z) ∈ V.ideal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change (Ideal.Quotient.mkₐ ℂ V.ideal) (∑ z : Idx, c z • p z) = 0
      simpa only [map_sum, map_smul, Ideal.Quotient.mkₐ_eq_mk] using hc
    have hsumDegree : (∑ z : Idx, c z • p z).totalDegree ≤ D := by
      apply OAI.QuarticPowerFree.mem_totalSpace.mp
      apply Submodule.sum_mem
      intro z hz
      exact (OAI.QuarticPowerFree.totalSpace D).smul_mem (c z)
        (OAI.QuarticPowerFree.mem_totalSpace.mpr (hpDegree z))
    have hsumEval : ∑ z : Idx, c z • psi (p z) = 0 := by
      simpa only [map_sum, map_smul] using
        hkernel (∑ z : Idx, c z • p z) hsumIdeal hsumDegree
    rw [Fintype.sum_prod_type] at hsumEval
    simp_rw [hfacet] at hsumEval
    simp_rw [Algebra.smul_def] at hsumEval
    have hvector : ∑ i : Fin r, (MvPolynomial.aeval t (P i)) • w i = 0 := by
      ext j
      have hj := congrArg (fun f : Fin r → Ω => f j) hsumEval
      have hcoord :
          ∑ i : Fin r, ∑ a : Alpha,
            algebraMap ℂ Ω (c (i, a)) * (monEval a * w i j) = 0 := by
        simpa using hj
      have hcoord' :
          ∑ i : Fin r, MvPolynomial.aeval t (P i) * w i j = 0 := by
        calc
          _ = ∑ i : Fin r, (∑ a : Alpha,
              algebraMap ℂ Ω (c (i, a)) * monEval a) * w i j := by
            simp_rw [hPEval]
          _ = ∑ i : Fin r, ∑ a : Alpha,
              (algebraMap ℂ Ω (c (i, a)) * monEval a) * w i j := by
            simp_rw [Finset.sum_mul]
          _ = ∑ i : Fin r, ∑ a : Alpha,
              algebraMap ℂ Ω (c (i, a)) * (monEval a * w i j) := by
            simp_rw [mul_assoc]
          _ = 0 := hcoord
      simpa [Pi.smul_apply] using hcoord'
    have hcoeff : ∀ i : Fin r, MvPolynomial.aeval t (P i) = 0 :=
      (Fintype.linearIndependent_iff.mp hindependent) _ hvector
    have htinj : Function.Injective (MvPolynomial.aeval t) :=
      (algebraicIndependent_iff_injective_aeval.mp ht)
    have hPzero (i : Fin r) : P i = 0 := by
      apply htinj
      simpa using hcoeff i
    intro z
    have hc0 := congrArg (fun f : MvPolynomial (Fin k) ℂ => f.coeff z.2.val)
      (hPzero z.1)
    have hc0sum :
        (∑ a : Alpha, c (z.1, a) * if a.val = z.2.val then (1 : ℂ) else 0) = 0 := by
      simpa only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] using hc0
    have hsumid :
        (∑ a : Alpha, c (z.1, a) * if a.val = z.2.val then (1 : ℂ) else 0) =
          c (z.1, z.2) := by
      rw [Finset.sum_eq_single z.2]
      · simp
      · intro a ha hne
        have hval : a.val ≠ z.2.val := by
          intro he
          exact hne (Subtype.ext he)
        simp [hval]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    exact hsumid.symm.trans hc0sum
  have hli : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp (V.restrictionSpace D).subtype
    change LinearIndependent ℂ (fun z : Idx => (v z : Poly n ⧸ V.ideal))
    exact hquotientLI
  have hcard : Fintype.card Idx = r * (D-q+k).choose k := by
    simp [Idx, Alpha, A, OAI.QuarticPowerFree.card_simplexExponents]
  have hdim := hli.fintype_card_le_finrank
  rw [hcard] at hdim
  exact_mod_cast hdim
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RegularityJetSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
def fieldDirectionalDerivative {n : ℕ} {Ω : Type*} [Field Ω]
    (x v : FieldPoint n Ω) : FieldPoly n Ω →ₗ[Ω] Ω :=
  ∑ i : Fin n, v i • ((MvPolynomial.aeval x).toLinearMap.comp
    (MvPolynomial.pderiv i).toLinearMap)
theorem fieldDirectionalDerivative_apply {n : ℕ} {Ω : Type*} [Field Ω]
    (x v : FieldPoint n Ω) (f : FieldPoly n Ω) :
    fieldDirectionalDerivative x v f =
      ∑ i : Fin n, v i * MvPolynomial.eval x (MvPolynomial.pderiv i f) := by
  simp [fieldDirectionalDerivative, MvPolynomial.aeval_eq_eval]
theorem fieldDirectionalDerivative_mul {n : ℕ} {Ω : Type*} [Field Ω]
    (x v : FieldPoint n Ω) (f g : FieldPoly n Ω) :
    fieldDirectionalDerivative x v (f*g) =
      MvPolynomial.eval x f * fieldDirectionalDerivative x v g +
      MvPolynomial.eval x g * fieldDirectionalDerivative x v f := by
  simp only [fieldDirectionalDerivative_apply, Derivation.leibniz, smul_eq_mul,
    map_add, map_mul, mul_add, Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
def augmentedFieldEvaluation {n a b : ℕ} {Ω : Type*} [Field Ω]
    (points : Fin a → FieldPoint n Ω) (selected : Fin b → Fin a)
    (directions : Fin b → FieldPoint n Ω) :
    FieldPoly n Ω →ₗ[Ω] (Fin (a+b) → Ω) where
  toFun f := Fin.append (fun i => MvPolynomial.eval (points i) f)
    (fun i => fieldDirectionalDerivative (points (selected i)) (directions i) f)
  map_add' f g := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [Fin.append_left, Fin.append_right, map_add]
  map_smul' c f := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [Fin.append_left, Fin.append_right, map_smul]
theorem augmentedFieldEvaluation_surjective {n a b : ℕ} {Ω : Type}
    [Field Ω] [IsAlgClosed Ω] (points : Fin a → FieldPoint n Ω)
    (hpoints : Function.Injective points) (selected : Fin b → Fin a)
    (hselected : Function.Injective selected) (directions : Fin b → FieldPoint n Ω)
    (hdirections : ∀ i, directions i ≠ 0) (q : ℕ)
    (hjets : ∀ (values : FieldPoint n Ω → Ω)
      (derivatives : FieldPoint n Ω → Fin n → Ω),
      ∃ p : FieldPoly n Ω, p.totalDegree ≤ q ∧
        ∀ z ∈ Finset.univ.image points, MvPolynomial.eval z p = values z ∧
          ∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j p) = derivatives z j) :
    ∀ w : Fin (a+b) → Ω, ∃ p : FieldPoly n Ω,
      p.totalDegree ≤ q ∧ augmentedFieldEvaluation points selected directions p = w := by
  have hcoordinate : ∀ i : Fin b, ∃ j : Fin n, directions i j ≠ 0 := by
    intro i
    by_contra h
    push Not at h
    exact hdirections i (funext h)
  choose coordinate hcoordinate using hcoordinate
  intro w
  let values : FieldPoint n Ω → Ω :=
    Function.extend points (fun i => w (Fin.castAdd b i)) (fun _ => 0)
  let desired : Fin b → Fin n → Ω := fun i j =>
    if j = coordinate i then w (Fin.natAdd a i) / directions i (coordinate i) else 0
  let derivatives : FieldPoint n Ω → Fin n → Ω :=
    Function.extend (points ∘ selected) desired (fun _ _ => 0)
  obtain ⟨p, hp, hval⟩ := hjets values derivatives
  refine ⟨p, hp, ?_⟩
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [augmentedFieldEvaluation, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left]
    exact (hval (points i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).1.trans
      (hpoints.extend_apply _ _ i)
  · simp only [augmentedFieldEvaluation, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right]
    rw [fieldDirectionalDerivative_apply]
    have hd (j : Fin n) : MvPolynomial.eval (points (selected i))
        (MvPolynomial.pderiv j p) = desired i j := by
      exact ((hval _ (Finset.mem_image_of_mem _ (Finset.mem_univ (selected i)))).2 j).trans
        (congrFun ((hpoints.comp hselected).extend_apply desired (fun _ _ => 0) i) j)
    simp_rw [hd]
    simp [desired, mul_ite, mul_div_cancel₀, hcoordinate i]
theorem field_linear_map_in_monomial_span {n r : ℕ} {Ω : Type*} [Field Ω]
    (T : FieldPoly n Ω →ₗ[Ω] (Fin r → Ω)) (q : ℕ) (p : FieldPoly n Ω)
    (hp : p.totalDegree ≤ q) :
    T p ∈ Submodule.span Ω ((fun d : Fin n →₀ ℕ =>
      T (MvPolynomial.monomial d 1)) ''
        (OAI.QuarticPowerFree.simplexExponents n q : Set (Fin n →₀ ℕ))) := by
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro d hd
  have hmono : MvPolynomial.monomial d (p.coeff d) =
      (p.coeff d) • MvPolynomial.monomial d (1 : Ω) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmono, map_smul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨d, (OAI.QuarticPowerFree.mem_simplexExponents d).mpr
    ((MvPolynomial.le_totalDegree hd).trans hp), rfl⟩
theorem field_linear_monomial_columns {n r : ℕ} {Ω : Type*} [Field Ω]
    (T : FieldPoly n Ω →ₗ[Ω] (Fin r → Ω)) (q : ℕ)
    (hsurj : ∀ w, ∃ p : FieldPoly n Ω, p.totalDegree ≤ q ∧ T p = w) :
    ∃ d : Fin r → (Fin n →₀ ℕ), (∀ i, (d i).degree ≤ q) ∧
      LinearIndependent Ω (fun i => T (MvPolynomial.monomial (d i) 1)) := by
  let v := fun d : Fin n →₀ ℕ => T (MvPolynomial.monomial d 1)
  let S := OAI.QuarticPowerFree.simplexExponents n q
  have hspan : Submodule.span Ω (v '' (S : Set (Fin n →₀ ℕ))) = ⊤ := by
    apply top_unique
    intro w hw
    obtain ⟨p, hp, rfl⟩ := hsurj w
    exact field_linear_map_in_monomial_span T q p hp
  have hrank : r ≤ Module.finrank Ω (Submodule.span Ω (v '' (S : Set (Fin n →₀ ℕ)))) := by
    rw [hspan]
    simp
  obtain ⟨B, _, hBS, hBcard, hBLI⟩ := OAI.QuarticPowerFree.extend_independent_finset v S ∅
    (Finset.empty_subset _) (by simp) r (by simp) hrank
  let e := (Finset.equivFinOfCardEq hBcard).symm
  refine ⟨fun i => (e i).val, ?_, ?_⟩
  · intro i
    exact (OAI.QuarticPowerFree.mem_simplexExponents (e i).val).mp (hBS (e i).property)
  · exact hBLI.linearIndependent_restrict.comp e e.injective
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.LocalTangentSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem differential_mul_apply {n : ℕ} (f g : Poly n) (x v : Point n) :
    differential (f*g) x v = MvPolynomial.eval x f * differential g x v +
      MvPolynomial.eval x g * differential f x v := by
  have hd (p : Poly n) : differential p x v = fieldDirectionalDerivative x v p := by
    simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, fieldDirectionalDerivative_apply, MvPolynomial.aeval_eq_eval,
      smul_eq_mul, mul_comm]
  rw [hd, fieldDirectionalDerivative_mul, ← hd, ← hd]
theorem tangentSpace_le_of_localizedIdeal_le {n : ℕ} (V W : AffineVariety n)
    (x : Point n) (hxV : x ∈ V.points)
    (h : localizedIdeal V.ideal x ≤ localizedIdeal W.ideal x) :
    W.tangentSpace x ≤ V.tangentSpace x := by
  intro v hv
  change v ∈ ⨅ f : W.ideal, LinearMap.ker (differential f.val x) at hv
  rw [Submodule.mem_iInf] at hv
  change v ∈ ⨅ f : V.ideal, LinearMap.ker (differential f.val x)
  rw [Submodule.mem_iInf]
  intro f
  rw [LinearMap.mem_ker]
  obtain ⟨g, hg, hgf⟩ := localizedIdeal_membership_denominator W.ideal x f.val
    (h (Ideal.mem_map_of_mem _ f.property))
  have hfzero : MvPolynomial.eval x f.val = 0 := by
    simpa only [MvPolynomial.aeval_eq_eval] using hxV f.val f.property
  have hzero : differential (g*f.val) x v = 0 := LinearMap.mem_ker.mp (hv ⟨g*f.val, hgf⟩)
  rw [differential_mul_apply, hfzero, zero_mul, add_zero] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hg
theorem tangentSpace_eq_of_localizedIdeal_eq {n : ℕ} (V W : AffineVariety n)
    (x : Point n) (hxV : x ∈ V.points) (hxW : x ∈ W.points)
    (h : localizedIdeal V.ideal x = localizedIdeal W.ideal x) :
    V.tangentSpace x = W.tangentSpace x :=
  le_antisymm (tangentSpace_le_of_localizedIdeal_le W V x hxW h.symm.le)
    (tangentSpace_le_of_localizedIdeal_le V W x hxV h.le)
theorem localHilbert_eq_of_localizedIdeal_eq {n : ℕ} (V W : AffineVariety n)
    (x : Point n) (h : localizedIdeal V.ideal x = localizedIdeal W.ideal x) (t : ℕ) :
    V.localHilbert x t = W.localHilbert x t := by
  change V.ideal.map (algebraMap (Poly n) (PointLocalRing x)) =
    W.ideal.map (algebraMap (Poly n) (PointLocalRing x)) at h
  have hsum : localizedIdeal (V.ideal ⊔ pointIdeal x^(t+1)) x =
      localizedIdeal (W.ideal ⊔ pointIdeal x^(t+1)) x := by
    unfold localizedIdeal
    rw [Ideal.map_sup, Ideal.map_sup, h]
  exact congrArg (fun I : Ideal (PointLocalRing x) =>
    Module.length (PointLocalRing x) (PointLocalRing x ⧸ I)) hsum
theorem localDimension_eq_of_localizedIdeal_eq {n : ℕ} (V W : AffineVariety n)
    (x : Point n) (h : localizedIdeal V.ideal x = localizedIdeal W.ideal x) :
    V.localDimension x = W.localDimension x := by
  have hP := localHilbertPolynomial_eq_of_eventually V x W x
    (Filter.Eventually.of_forall (localHilbert_eq_of_localizedIdeal_eq V W x h))
  exact congrArg Polynomial.natDegree hP
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RegularityBaseSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem fieldDirectionalDerivative_map {n : ℕ} {Ω : Type*}
    [Field Ω] [Algebra ℂ Ω] (x v : FieldPoint n Ω) (f : Poly n) :
    fieldDirectionalDerivative x v (MvPolynomial.map (algebraMap ℂ Ω) f) =
      ∑ i : Fin n, v i * MvPolynomial.aeval x (MvPolynomial.pderiv i f) := by
  simp only [fieldDirectionalDerivative_apply, MvPolynomial.pderiv_map,
    ← MvPolynomial.eval₂_eq_eval_map]
  rfl
def augmentedComplexEvaluation {n a b : ℕ} {Ω : Type*}
    [Field Ω] [Algebra ℂ Ω] (points : Fin a → FieldPoint n Ω)
    (selected : Fin b → Fin a) (directions : Fin b → FieldPoint n Ω) :
    Poly n →ₗ[ℂ] (Fin (a+b) → Ω) :=
  ((augmentedFieldEvaluation points selected directions).restrictScalars ℂ).comp
    (MvPolynomial.mapAlgHom (Algebra.ofId ℂ Ω)).toLinearMap
theorem augmentedComplexEvaluation_apply {n a b : ℕ} {Ω : Type*}
    [Field Ω] [Algebra ℂ Ω] (points : Fin a → FieldPoint n Ω)
    (selected : Fin b → Fin a) (directions : Fin b → FieldPoint n Ω) (f : Poly n) :
    augmentedComplexEvaluation points selected directions f =
      augmentedFieldEvaluation points selected directions (MvPolynomial.map (algebraMap ℂ Ω) f) := rfl
theorem fieldDirectionalDerivative_base_zero {n k : ℕ} {Ω : Type*}
    [Field Ω] [Algebra ℂ Ω] (x v : FieldPoint n Ω) (base : Fin k → Poly n)
    (hbase : ∀ j, fieldDirectionalDerivative x v
      (MvPolynomial.map (algebraMap ℂ Ω) (base j)) = 0) (p : Poly k) :
    fieldDirectionalDerivative x v
      (MvPolynomial.map (algebraMap ℂ Ω) (MvPolynomial.aeval base p)) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [fieldDirectionalDerivative_apply]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, fieldDirectionalDerivative_mul, hp,
      hbase j, mul_zero, add_zero]
theorem regularity_base_evaluation {n k : ℕ} {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (x : FieldPoint n Ω) (base : Fin k → Poly n) (t : Fin k → Ω)
    (hbase : ∀ j, MvPolynomial.aeval x (base j) = t j) (p : Poly k) :
    MvPolynomial.eval x (MvPolynomial.map (algebraMap ℂ Ω) (MvPolynomial.aeval base p)) =
      MvPolynomial.aeval t p := by
  have he : (MvPolynomial.aeval (R := ℂ) x).comp (MvPolynomial.aeval base) =
      MvPolynomial.aeval t := by
    apply MvPolynomial.algHom_ext
    intro j
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X] using hbase j
  rw [← MvPolynomial.eval₂_eq_eval_map]
  exact AlgHom.congr_fun he p
theorem augmentedComplexEvaluation_base_mul {n k a b : ℕ} {Ω : Type*}
    [Field Ω] [Algebra ℂ Ω] (points : Fin a → FieldPoint n Ω)
    (selected : Fin b → Fin a) (directions : Fin b → FieldPoint n Ω)
    (base : Fin k → Poly n) (t : Fin k → Ω)
    (hbase : ∀ i j, MvPolynomial.aeval (points i) (base j) = t j)
    (hvertical : ∀ i j, fieldDirectionalDerivative (points (selected i)) (directions i)
      (MvPolynomial.map (algebraMap ℂ Ω) (base j)) = 0)
    (f : Poly n) (p : Poly k) :
    augmentedComplexEvaluation points selected directions (f * MvPolynomial.aeval base p) =
      MvPolynomial.aeval t p • augmentedComplexEvaluation points selected directions f := by
  simp only [augmentedComplexEvaluation_apply, map_mul]
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [augmentedFieldEvaluation, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.append_left, Pi.smul_apply, smul_eq_mul, map_mul,
      regularity_base_evaluation (points i) base t (hbase i) p]
    ring
  · simp only [augmentedFieldEvaluation, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.append_right, Pi.smul_apply, smul_eq_mul, fieldDirectionalDerivative_mul,
      fieldDirectionalDerivative_base_zero _ _ base (hvertical i) p,
      regularity_base_evaluation (points (selected i)) base t (hbase (selected i)) p,
      mul_zero, zero_add]
theorem augmentedComplexEvaluation_monomial_columns {n a b : ℕ} {Ω : Type*}
    [Field Ω] [Algebra ℂ Ω] (points : Fin a → FieldPoint n Ω)
    (selected : Fin b → Fin a) (directions : Fin b → FieldPoint n Ω) (q : ℕ)
    (hsurj : ∀ w, ∃ p : FieldPoly n Ω, p.totalDegree ≤ q ∧
      augmentedFieldEvaluation points selected directions p = w) :
    ∃ transverse : Fin (a+b) → Poly n,
      (∀ i, (transverse i).totalDegree ≤ q) ∧
      LinearIndependent Ω (fun i => augmentedComplexEvaluation points selected directions
        (transverse i)) := by
  obtain ⟨d, hd, hLI⟩ := field_linear_monomial_columns
    (augmentedFieldEvaluation points selected directions) q hsurj
  refine ⟨fun i => MvPolynomial.monomial (d i) 1, ?_, ?_⟩
  · intro i
    simpa only [MvPolynomial.totalDegree_monomial (d i) one_ne_zero,
      Finsupp.degree_apply, Finsupp.sum] using hd i
  · simpa only [augmentedComplexEvaluation_apply, MvPolynomial.map_monomial, map_one] using hLI
end
end DistinctDistances.TrackA
end
