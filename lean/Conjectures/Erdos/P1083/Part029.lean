import Mathlib
import Conjectures.Erdos.P1083.Part018
import Conjectures.Erdos.P1083.Part022
import Conjectures.Erdos.P1083.Part023
import Conjectures.Erdos.P1083.Part026

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.Foundations.Projective
noncomputable section
namespace DistinctDistances
local instance ddLocal48x2z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
noncomputable section
open scoped BigOperators
abbrev ProjectivePoint (n : ℕ) := Projectivization ℂ (Point n)
def IrrelevantSaturated {n : ℕ} (I : Ideal (Poly n)) : Prop :=
  ∀ f : Poly n, (∀ i : Fin n, ∃ r : ℕ, MvPolynomial.X i ^ r * f ∈ I) → f ∈ I
structure ProjectiveVariety (n : ℕ) where
  ideal : Ideal (Poly n)
  isRadical : ideal.IsRadical
  isHomogeneous : ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ)
  isSaturated : IrrelevantSaturated ideal
namespace ProjectiveVariety
variable {n : ℕ}
theorem ext {V W : ProjectiveVariety n} (h : V.ideal = W.ideal) : V = W := by
  cases V
  cases W
  cases h
  rfl
def points (V : ProjectiveVariety n) : Set (ProjectivePoint n) :=
  {p | ∀ (v : Point n) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p →
    v ∈ MvPolynomial.zeroLocus ℂ V.ideal}
instance : Membership (ProjectivePoint n) (ProjectiveVariety n) := ⟨fun V p => p ∈ V.points⟩
def IsIrreducible (V : ProjectiveVariety n) : Prop := V.ideal.IsPrime
def Subvariety (V W : ProjectiveVariety n) : Prop := W.ideal ≤ V.ideal
noncomputable abbrev restrictionSpace (V : ProjectiveVariety n) (D : ℕ) :
    Submodule ℂ (Poly n ⧸ V.ideal) := OAI.PiExponentJets.W64.quotientSection V.ideal D
instance restrictionSpace_finite (V : ProjectiveVariety n) (D : ℕ) :
    Module.Finite ℂ (V.restrictionSpace D) := inferInstance
noncomputable def hilbert (V : ProjectiveVariety n) (D : ℕ) : ℕ :=
  Module.finrank ℂ (V.restrictionSpace D)
noncomputable abbrev hilbertPolynomial (V : ProjectiveVariety n) : Polynomial ℚ :=
  OAI.PiExponentJets.W22.actualHP V.ideal V.isHomogeneous
noncomputable def dimension (V : ProjectiveVariety n) : ℕ := V.hilbertPolynomial.natDegree
noncomputable def degree (V : ProjectiveVariety n) : ℚ :=
  OAI.PiExponentJets.W22.actualMultiplicity V.ideal V.isHomogeneous V.dimension
def affineCone (V : ProjectiveVariety n) : AffineVariety n := ⟨V.ideal, V.isRadical⟩
def nonzeroRepresentatives (T : Set (ProjectivePoint n)) : Set (Point n) :=
  {v | ∃ hv : v ≠ 0, Projectivization.mk ℂ v hv ∈ T}
def vanishingIdeal (T : Set (ProjectivePoint n)) : Ideal (Poly n) :=
  MvPolynomial.vanishingIdeal ℂ (nonzeroRepresentatives T)
private theorem aeval_smul_of_isHomogeneous_root {n : ℕ} (c : ℂ) (v : Point n)
    (f : Poly n) (d : ℕ) (hf : f.IsHomogeneous d) :
    MvPolynomial.aeval (c • v) f = c ^ d * MvPolynomial.aeval v f := by
  simp only [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_eq, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hdegree : e.degree = d := by
    have h := hf (Finsupp.mem_support_iff.mp he)
    have h' : Finsupp.weight (fun _ : Fin n => (1 : ℕ)) e = d := by
      simpa only [Pi.one_def] using h
    rw [← Finsupp.degree_eq_weight_one] at h'
    exact h'
  have hprod :
      (∏ i ∈ e.support, (c * v i) ^ e i) =
        c ^ d * ∏ i ∈ e.support, v i ^ e i := by
    calc
      (∏ i ∈ e.support, (c * v i) ^ e i) =
          ∏ i ∈ e.support, c ^ e i * v i ^ e i := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [mul_pow]
      _ = (∏ i ∈ e.support, c ^ e i) * ∏ i ∈ e.support, v i ^ e i := by
        rw [Finset.prod_mul_distrib]
      _ = c ^ d * ∏ i ∈ e.support, v i ^ e i := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hdegree]
  rw [hprod]
  ring
theorem vanishingIdeal_homogeneous (T : Set (ProjectivePoint n)) :
    (vanishingIdeal T).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := by
  classical
  rw [Ideal.isHomogeneous_iff_forall_subset]
  intro d f hf
  change GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) d f ∈
    vanishingIdeal T
  rw [GradedRing.proj_apply]
  change (MvPolynomial.decomposition.decompose' f d : Poly n) ∈ vanishingIdeal T
  rw [MvPolynomial.decomposition.decompose'_apply]
  apply MvPolynomial.mem_vanishingIdeal_iff.mpr
  intro v hv
  obtain ⟨hv, hp⟩ := hv
  let P : Polynomial ℂ :=
    ∑ e ∈ Finset.range (f.totalDegree + 1),
      Polynomial.C (MvPolynomial.aeval v (MvPolynomial.homogeneousComponent e f)) *
        Polynomial.X ^ e
  have hEval (c : ℂ) : P.eval c = MvPolynomial.aeval (c • v) f := by
    calc
      P.eval c = ∑ e ∈ Finset.range (f.totalDegree + 1),
          MvPolynomial.aeval v (MvPolynomial.homogeneousComponent e f) * c ^ e := by
        simp [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
      _ = ∑ e ∈ Finset.range (f.totalDegree + 1),
          c ^ e * MvPolynomial.aeval v (MvPolynomial.homogeneousComponent e f) := by
        apply Finset.sum_congr rfl
        intro e he
        ring
      _ = ∑ e ∈ Finset.range (f.totalDegree + 1),
          MvPolynomial.aeval (c • v) (MvPolynomial.homogeneousComponent e f) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [aeval_smul_of_isHomogeneous_root c v
          (MvPolynomial.homogeneousComponent e f) e
          (MvPolynomial.homogeneousComponent_isHomogeneous e f)]
      _ = MvPolynomial.aeval (c • v) f := by
        conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent f]
        simp only [map_sum]
  have hroots : Set.Infinite {c : ℂ | P.eval c = 0} := by
    have hnonzero : ({(0 : ℂ)} : Set ℂ)ᶜ ⊆ {c : ℂ | P.eval c = 0} := by
      intro c hc
      have hc0 : c ≠ 0 := by simpa using hc
      have hcv : c • v ≠ 0 := smul_ne_zero hc0 hv
      have heq : Projectivization.mk ℂ (c • v) hcv = Projectivization.mk ℂ v hv :=
        (Projectivization.mk_eq_mk_iff' ℂ (c • v) v hcv hv).2 ⟨c, rfl⟩
      have hrep : c • v ∈ nonzeroRepresentatives T := ⟨hcv, heq.symm ▸ hp⟩
      change P.eval c = 0
      rw [hEval c]
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf) (c • v) hrep
    exact Set.Infinite.mono hnonzero (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    simpa only [Polynomial.IsRoot, Set.mem_setOf_eq] using hroots
  have hcoeff (d : ℕ) :
      P.coeff d = MvPolynomial.aeval v (MvPolynomial.homogeneousComponent d f) := by
    by_cases hd : d ≤ f.totalDegree
    · have hdmem : d ∈ Finset.range (f.totalDegree + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hd)
      simp only [P]
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single d]
      · simp [Polynomial.coeff_C_mul_X_pow]
      · intro e he hed
        rw [Polynomial.coeff_C_mul_X_pow]
        simp only [if_neg hed.symm]
      · intro hnot
        exact (hnot hdmem).elim
    · have hlt : f.totalDegree < d := Nat.lt_of_not_ge hd
      have hnot : d ∉ Finset.range (f.totalDegree + 1) := by
        simp only [Finset.mem_range]
        omega
      simp only [P]
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.homogeneousComponent_eq_zero d f hlt]
        simp
      · intro e he
        have he' : e ≤ f.totalDegree := Nat.le_of_lt_succ (Finset.mem_range.mp he)
        have hed : d ≠ e := ne_of_gt (lt_of_le_of_lt he' hlt)
        rw [Polynomial.coeff_C_mul_X_pow]
        simp only [if_neg hed]
  rw [← hcoeff d, hP]
  simp
theorem vanishingIdeal_saturated (T : Set (ProjectivePoint n)) :
    IrrelevantSaturated (vanishingIdeal T) := by
  intro f hf
  apply MvPolynomial.mem_vanishingIdeal_iff.mpr
  rintro v ⟨hv, hp⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h
    apply hv
    funext i
    exact not_not.mp (fun hi => h ⟨i, hi⟩)
  obtain ⟨r, hr⟩ := hf i
  have hzero : MvPolynomial.aeval v (MvPolynomial.X i ^ r * f) = 0 :=
    (MvPolynomial.mem_vanishingIdeal_iff.mp hr) v ⟨hv, hp⟩
  have hzero' : (v i) ^ r * MvPolynomial.aeval v f = 0 := by
    simpa only [map_mul, map_pow, MvPolynomial.aeval_X] using hzero
  exact (mul_eq_zero.mp hzero').resolve_left (pow_ne_zero _ hi)
def closure (T : Set (ProjectivePoint n)) : ProjectiveVariety n :=
  ⟨vanishingIdeal T, AffineVariety.vanishingIdeal_isRadical _,
    vanishingIdeal_homogeneous T, vanishingIdeal_saturated T⟩
def IsComponentOf (V W : ProjectiveVariety n) : Prop := V.ideal ∈ W.ideal.minimalPrimes
abbrev Component (V : ProjectiveVariety n) := {W : ProjectiveVariety n // W.IsComponentOf V}
theorem finite_components (V : ProjectiveVariety n) :
    {W : ProjectiveVariety n | W.IsComponentOf V}.Finite := by
  have himage :
      (ProjectiveVariety.ideal '' {W : ProjectiveVariety n | W.IsComponentOf V}).Finite := by
    refine (Ideal.finite_minimalPrimes_of_isNoetherianRing (Poly n) V.ideal).subset ?_
    rintro I ⟨W, hW, rfl⟩
    exact hW
  apply himage.of_finite_image
  intro W hW W' hW' h
  exact ProjectiveVariety.ext h
instance componentFinite (V : ProjectiveVariety n) : Fintype V.Component :=
  (finite_components V).fintype
def IsPure (V : ProjectiveVariety n) (k : ℕ) : Prop :=
  ∀ W : V.Component, W.val.dimension = k
private theorem aeval_smul_of_isHomogeneous {n : ℕ} (c : ℂ) (v : Point n)
    (f : Poly n) (d : ℕ) (hf : f.IsHomogeneous d) :
    MvPolynomial.aeval (c • v) f = c ^ d * MvPolynomial.aeval v f := by
  simp only [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_eq, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hdegree : e.degree = d := by
    have h := hf (Finsupp.mem_support_iff.mp he)
    have h' : Finsupp.weight (fun _ : Fin n => (1 : ℕ)) e = d := by
      simpa only [Pi.one_def] using h
    rw [← Finsupp.degree_eq_weight_one] at h'
    exact h'
  have hprod :
      (∏ i ∈ e.support, (c * v i) ^ e i) =
        c ^ d * ∏ i ∈ e.support, v i ^ e i := by
    calc
      (∏ i ∈ e.support, (c * v i) ^ e i) =
          ∏ i ∈ e.support, c ^ e i * v i ^ e i := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [mul_pow]
      _ = (∏ i ∈ e.support, c ^ e i) * ∏ i ∈ e.support, v i ^ e i := by
        rw [Finset.prod_mul_distrib]
      _ = c ^ d * ∏ i ∈ e.support, v i ^ e i := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hdegree]
  rw [hprod]
  ring
theorem mem_points_mk_iff (V : ProjectiveVariety n) (v : Point n) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ V.points ↔ v ∈ V.affineCone.points := by
  constructor
  · intro hp
    exact hp v hv rfl
  · intro hcone w hw h f hf
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ w v hw hv).mp h
    have hcomp (d : ℕ) :
        MvPolynomial.aeval w (MvPolynomial.homogeneousComponent d f) = 0 := by
      rw [← hc, aeval_smul_of_isHomogeneous c v (MvPolynomial.homogeneousComponent d f) d
        (MvPolynomial.homogeneousComponent_isHomogeneous d f)]
      exact mul_eq_zero_of_right _ (hcone _
        (MvPolynomial.homogeneousComponent_mem_of_mem V.isHomogeneous hf d))
    rw [← MvPolynomial.sum_homogeneousComponent f]
    simp only [map_sum]
    apply Finset.sum_eq_zero
    intro d hd
    exact hcomp d
theorem vanishingIdeal_points (V : ProjectiveVariety n) :
    vanishingIdeal V.points = V.ideal := by
  ext f
  constructor
  · intro hf
    apply V.isSaturated
    intro i
    refine ⟨1, ?_⟩
    rw [pow_one]
    change MvPolynomial.X i * f ∈ V.affineCone.ideal
    rw [← AffineVariety.vanishingIdeal_points V.affineCone]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hp : Projectivization.mk ℂ x hx0 ∈ V.points :=
        (ProjectiveVariety.mem_points_mk_iff V x hx0).2 hx
      have hfx : MvPolynomial.aeval x f = 0 :=
        (MvPolynomial.mem_vanishingIdeal_iff.mp hf) x ⟨hx0, hp⟩
      rw [map_mul, MvPolynomial.aeval_X, hfx, mul_zero]
  · intro hf
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    rintro v ⟨hv, hp⟩
    exact MvPolynomial.mem_zeroLocus_iff.mp (hp v hv rfl) f hf
theorem subset_closure (T : Set (ProjectivePoint n)) : T ⊆ (closure T).points := by
  intro p hp v hv he
  intro f hf
  exact hf v ⟨hv, he.symm ▸ hp⟩
theorem hilbert_eventually (V : ProjectiveVariety n) :
    ∃ N : ℕ, ∀ D : ℕ, N < D →
      (V.hilbert D : ℚ) = V.hilbertPolynomial.eval (D : ℚ) :=
  OAI.PiExponentJets.W22.actualHP_eventually V.ideal V.isHomogeneous
private theorem affineCone_hilbert_eq_cumulative (V : ProjectiveVariety n) (D : ℕ) :
    V.affineCone.hilbert D =
      ∑ j ∈ Finset.range (D + 1), V.hilbert j := by
  change Module.finrank ℂ
      ((OAI.QuarticPowerFree.totalSpace (K := ℂ) D).map
        (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap) = _
  have hspace : OAI.QuarticPowerFree.totalSpace (K := ℂ) D =
      MvPolynomial.restrictTotalDegree (Fin n) ℂ D := by
    ext f
    simp only [OAI.QuarticPowerFree.mem_totalSpace, MvPolynomial.mem_restrictTotalDegree]
  rw [hspace]
  change Module.finrank ℂ
    (OAI.PiExponentJets.W24.quotientDegreeFiltration V.ideal D) = _
  rw [OAI.PiExponentJets.W25.quotientDegreeFiltration_finrank_eq_sum
    V.ideal V.isHomogeneous D]
  rfl
theorem dimension_cone (V : ProjectiveVariety n) (hV : V.points.Nonempty) :
    V.affineCone.dimension = V.dimension + 1 := by
  classical
  obtain ⟨p, hp⟩ := hV
  have hcoord : ∃ i : Fin n, p.rep i ≠ 0 := by
    by_contra h
    apply p.rep_nonzero
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨i, hi⟩ := hcoord
  have hrep : p.rep ∈ MvPolynomial.zeroLocus ℂ V.ideal :=
    hp p.rep p.rep_nonzero (Projectivization.mk_rep p)
  have hsection_pos (D : ℕ) : 0 < V.hilbert D := by
    change 0 < Module.finrank ℂ (V.restrictionSpace D)
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    let x : V.restrictionSpace D :=
      ⟨Ideal.Quotient.mk V.ideal (MvPolynomial.X i ^ D),
        Submodule.mem_map.mpr ⟨MvPolynomial.X i ^ D,
          MvPolynomial.isHomogeneous_X_pow i D, rfl⟩⟩
    refine ⟨x, ?_⟩
    intro hx
    have hx0 : Ideal.Quotient.mk V.ideal (MvPolynomial.X i ^ D) = 0 :=
      congrArg Subtype.val hx
    have hmem : MvPolynomial.X i ^ D ∈ V.ideal :=
      Ideal.Quotient.eq_zero_iff_mem.mp hx0
    have heval := MvPolynomial.mem_zeroLocus_iff.mp hrep _ hmem
    have heval' : (p.rep i) ^ D = 0 := by simpa using heval
    exact (pow_ne_zero D hi) heval'
  have hpoly_ne : V.hilbertPolynomial ≠ 0 := by
    intro hzero
    obtain ⟨N, hN⟩ := V.hilbert_eventually
    have heq := hN (N + 1) (by omega)
    rw [hzero, Polynomial.eval_zero] at heq
    have hpos : 0 < (V.hilbert (N + 1) : ℚ) := by exact_mod_cast hsection_pos (N + 1)
    rw [heq] at hpos
    exact (lt_irrefl 0) hpos
  obtain ⟨N, hN⟩ := V.hilbert_eventually
  obtain ⟨q, hqdeg, hq⟩ :=
    OAI.PiExponentJets.W24.exists_eventual_cumulative_polynomial
      V.hilbert V.hilbertPolynomial hpoly_ne (N + 1) (by
        intro D hD
        exact (hN D (by omega)).symm)
  obtain ⟨NA, hA⟩ := Filter.eventually_atTop.mp V.affineCone.hilbert_eventually
  have hpoly := OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
    V.affineCone.hilbertPolynomial q
    (Filter.eventually_atTop.mpr ⟨max NA (N + 1), by
      intro D hD
      have hDA : NA ≤ D := le_trans (le_max_left _ _) hD
      have hDN : N + 1 ≤ D := le_trans (le_max_right _ _) hD
      calc
        V.affineCone.hilbertPolynomial.eval (D : ℚ) =
            (V.affineCone.hilbert D : ℚ) := (hA D hDA).symm
        _ = ((∑ j ∈ Finset.range (D + 1), V.hilbert j : ℕ) : ℚ) := by
          rw [affineCone_hilbert_eq_cumulative]
        _ = q.eval (D : ℚ) := (hq D hDN).symm⟩)
  change V.affineCone.hilbertPolynomial.natDegree =
    V.hilbertPolynomial.natDegree + 1
  rw [hpoly]
  exact hqdeg
theorem degree_cone (V : ProjectiveVariety n) : V.affineCone.degree = V.degree := by
  classical
  by_cases hV : V.points.Nonempty
  · obtain ⟨p, hp⟩ := hV
    have hcoord : ∃ i : Fin n, p.rep i ≠ 0 := by
      by_contra h
      apply p.rep_nonzero
      funext j
      by_contra hj
      exact h ⟨j, hj⟩
    obtain ⟨i, hi⟩ := hcoord
    have hrep : p.rep ∈ MvPolynomial.zeroLocus ℂ V.ideal :=
      hp p.rep p.rep_nonzero (Projectivization.mk_rep p)
    have hsection_pos (D : ℕ) : 0 < V.hilbert D := by
      change 0 < Module.finrank ℂ (V.restrictionSpace D)
      apply Module.finrank_pos_iff_exists_ne_zero.mpr
      let x : V.restrictionSpace D :=
        ⟨Ideal.Quotient.mk V.ideal (MvPolynomial.X i ^ D),
          Submodule.mem_map.mpr ⟨MvPolynomial.X i ^ D,
            MvPolynomial.isHomogeneous_X_pow i D, rfl⟩⟩
      refine ⟨x, ?_⟩
      intro hx
      have hx0 : Ideal.Quotient.mk V.ideal (MvPolynomial.X i ^ D) = 0 :=
        congrArg Subtype.val hx
      have hmem : MvPolynomial.X i ^ D ∈ V.ideal :=
        Ideal.Quotient.eq_zero_iff_mem.mp hx0
      have heval := MvPolynomial.mem_zeroLocus_iff.mp hrep _ hmem
      have heval' : (p.rep i) ^ D = 0 := by simpa using heval
      exact (pow_ne_zero D hi) heval'
    have hpoly_ne : V.hilbertPolynomial ≠ 0 := by
      intro hzero
      obtain ⟨N, hN⟩ := V.hilbert_eventually
      have heq := hN (N + 1) (by omega)
      rw [hzero, Polynomial.eval_zero] at heq
      have hpos : 0 < (V.hilbert (N + 1) : ℚ) := by
        exact_mod_cast hsection_pos (N + 1)
      rw [heq] at hpos
      exact (lt_irrefl 0) hpos
    obtain ⟨N, hN⟩ := V.hilbert_eventually
    let M := N + 1
    let pref : Polynomial ℚ :=
      OAI.PiExponentJets.W24.polynomialPrefix V.hilbertPolynomial
    let c : ℚ :=
      (∑ j ∈ Finset.range M, (V.hilbert j : ℚ)) - pref.eval (M : ℚ)
    let q : Polynomial ℚ :=
      pref.comp (Polynomial.X + Polynomial.C 1) + Polynomial.C c
    have hsum (m : ℕ) (hm : M ≤ m) :
        pref.eval (m : ℚ) + c =
          ∑ j ∈ Finset.range m, (V.hilbert j : ℚ) := by
      induction m, hm using Nat.le_induction with
      | base =>
          simp [c]
      | succ m hm ih =>
          rw [OAI.PiExponentJets.W24.polynomialPrefix_eval,
            Finset.sum_range_succ,
            ← OAI.PiExponentJets.W24.polynomialPrefix_eval,
            (hN m (by omega)).symm,
            Finset.sum_range_succ]
          linarith
    have hq_eval (D : ℕ) (hD : M ≤ D) :
        q.eval (D : ℚ) =
          ((∑ j ∈ Finset.range (D + 1), V.hilbert j : ℕ) : ℚ) := by
      calc
        q.eval (D : ℚ) = pref.eval ((D + 1 : ℕ) : ℚ) + c := by
          simp [q, pref, Polynomial.eval_add, Polynomial.eval_comp,
            Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add, Nat.cast_one]
        _ = ∑ j ∈ Finset.range (D + 1), (V.hilbert j : ℚ) :=
          hsum (D + 1) (by omega)
        _ = ((∑ j ∈ Finset.range (D + 1), V.hilbert j : ℕ) : ℚ) := by simp
    have hpref_deg : pref.natDegree = V.hilbertPolynomial.natDegree + 1 := by
      exact OAI.PiExponentJets.W24.polynomialPrefix_natDegree
        V.hilbertPolynomial hpoly_ne
    have hq_deg : q.natDegree = V.hilbertPolynomial.natDegree + 1 := by
      simp only [q, Polynomial.natDegree_add_C, Polynomial.natDegree_comp,
        Polynomial.natDegree_add_C, Polynomial.natDegree_X, mul_one]
      exact hpref_deg
    obtain ⟨NA, hA⟩ := Filter.eventually_atTop.mp V.affineCone.hilbert_eventually
    have hpoly : V.affineCone.hilbertPolynomial = q := by
      apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
      filter_upwards [Filter.eventually_atTop.mpr ⟨max NA M, by
        intro D hD
        have hDA : NA ≤ D := le_trans (le_max_left _ _) hD
        have hDM : M ≤ D := le_trans (le_max_right _ _) hD
        calc
          V.affineCone.hilbertPolynomial.eval (D : ℚ) =
              (V.affineCone.hilbert D : ℚ) := (hA D hDA).symm
          _ = ((∑ j ∈ Finset.range (D + 1), V.hilbert j : ℕ) : ℚ) := by
            exact_mod_cast affineCone_hilbert_eq_cumulative V D
          _ = q.eval (D : ℚ) := (hq_eval D hDM).symm⟩] with D hD
      exact hD
    have hpref0 : pref ≠ 0 := by
      intro hz
      have hnat := congrArg Polynomial.natDegree hz
      rw [hpref_deg, Polynomial.natDegree_zero] at hnat
      omega
    have hcomp0 : (pref.comp (Polynomial.X + Polynomial.C (1 : ℚ))) ≠ 0 := by
      apply (Polynomial.comp_X_add_C_ne_zero_iff).2
      exact hpref0
    have hcomp_degree :
        (pref.comp (Polynomial.X + Polynomial.C (1 : ℚ))).degree =
          ((V.hilbertPolynomial.natDegree + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hcomp0, Polynomial.natDegree_comp,
        hpref_deg, Polynomial.natDegree_X_add_C, mul_one]
    have hconst_degree : (Polynomial.C c).degree <
        (pref.comp (Polynomial.X + Polynomial.C (1 : ℚ))).degree := by
      calc
        (Polynomial.C c).degree ≤ 0 := Polynomial.degree_C_le
        _ < ((V.hilbertPolynomial.natDegree + 1 : ℕ) : WithBot ℕ) :=
          WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ _)
        _ = (pref.comp (Polynomial.X + Polynomial.C (1 : ℚ))).degree :=
          hcomp_degree.symm
    have hinner : (Polynomial.X + Polynomial.C (1 : ℚ)).natDegree ≠ 0 := by
      simp
    have hq_leading : q.leadingCoeff = pref.leadingCoeff := by
      dsimp [q]
      rw [Polynomial.leadingCoeff_add_of_degree_lt' hconst_degree,
        Polynomial.leadingCoeff_comp hinner,
        Polynomial.leadingCoeff_X_add_C]
      simp
    have hq_coeff : q.coeff (V.hilbertPolynomial.natDegree + 1) =
        V.hilbertPolynomial.leadingCoeff *
          ((V.hilbertPolynomial.natDegree + 1 : ℕ) : ℚ)⁻¹ := by
      have hpref_coeff : pref.leadingCoeff =
          V.hilbertPolynomial.leadingCoeff *
            ((V.hilbertPolynomial.natDegree + 1 : ℕ) : ℚ)⁻¹ := by
        calc
          pref.leadingCoeff = pref.coeff pref.natDegree := rfl
          _ = pref.coeff (V.hilbertPolynomial.natDegree + 1) := by
            rw [hpref_deg]
          _ = V.hilbertPolynomial.leadingCoeff *
              ((V.hilbertPolynomial.natDegree + 1 : ℕ) : ℚ)⁻¹ := by
            simpa only [pref, Nat.cast_add, Nat.cast_one] using
              OAI.PiExponentJets.W24.polynomialPrefix_top_coefficient
                V.hilbertPolynomial
      calc
        q.coeff (V.hilbertPolynomial.natDegree + 1) = q.coeff q.natDegree := by
          rw [hq_deg]
        _ = q.leadingCoeff := Polynomial.coeff_natDegree
        _ = pref.leadingCoeff := hq_leading
        _ = V.hilbertPolynomial.leadingCoeff *
            ((V.hilbertPolynomial.natDegree + 1 : ℕ) : ℚ)⁻¹ := hpref_coeff
    have hdim := ProjectiveVariety.dimension_cone V ⟨p, hp⟩
    have hleading : V.hilbertPolynomial.leadingCoeff =
        V.hilbertPolynomial.coeff V.dimension := by rfl
    change ((V.affineCone.dimension).factorial : ℚ) *
        V.affineCone.hilbertPolynomial.coeff V.affineCone.dimension =
      V.hilbertPolynomial.coeff V.dimension * (V.dimension.factorial : ℚ)
    rw [hdim, hpoly]
    have hq_coeff' : q.coeff (V.dimension + 1) =
        V.hilbertPolynomial.coeff V.dimension * ((V.dimension + 1 : ℕ) : ℚ)⁻¹ := by
      simpa only [ProjectiveVariety.dimension, hleading] using hq_coeff
    rw [hq_coeff', Nat.factorial_succ]
    push_cast
    field_simp
  · have hEmpty : V.points = ∅ := by
      ext p
      constructor
      · intro hp
        exact hV ⟨p, hp⟩
      · simp
    have hI : V.ideal = ⊤ := by
      rw [← V.vanishingIdeal_points]
      simp [ProjectiveVariety.vanishingIdeal,
        ProjectiveVariety.nonzeroRepresentatives, hEmpty,
        MvPolynomial.vanishingIdeal_empty]
    have hzeroRank (D : ℕ) : V.affineCone.hilbert D = 0 := by
      change Module.finrank ℂ
        ((OAI.QuarticPowerFree.totalSpace (K := ℂ) D).map
          (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap) = 0
      rw [hI]
      have hmk : (Ideal.Quotient.mkₐ ℂ (⊤ : Ideal (Poly n))).toLinearMap = 0 := by
        ext f
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simp)
      rw [hmk]
      simp
    have hpoly0 : V.affineCone.hilbertPolynomial = 0 := by
      apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
      filter_upwards [V.affineCone.hilbert_eventually] with D hD
      rw [hzeroRank D] at hD
      simpa using hD.symm
    have htopHom : (⊤ : Ideal (Poly n)).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := by
      rw [← hI]
      exact V.isHomogeneous
    have hAffineDegree : V.affineCone.degree = 0 := by
      change OAI.QuarticPowerFree.affineDegree V.ideal = 0
      have hcoord0 : OAI.QuarticPowerFree.coordinateHilbert V.ideal = 0 := hpoly0
      simp [OAI.QuarticPowerFree.affineDegree,
        OAI.QuarticPowerFree.affineDimension, hcoord0]
    have hProjectiveDegree : V.degree = 0 := by
      change OAI.PiExponentJets.W22.actualMultiplicity
        V.ideal V.isHomogeneous V.dimension = 0
      rw [OAI.PiExponentJets.W22.actualMultiplicity_congr
        V.isHomogeneous htopHom hI,
        OAI.PiExponentJets.W22.actualMultiplicity_top htopHom]
    rw [hAffineDegree, hProjectiveDegree]
end ProjectiveVariety
namespace ProjectiveFamily
variable {n : ℕ}
abbrev Family (n : ℕ) := Finset (ProjectiveVariety n)
def IsPure (F : Family n) (k : ℕ) : Prop :=
  ∀ V ∈ F, V.IsIrreducible ∧ V.dimension = k
def degree (F : Family n) : ℚ := ∑ V ∈ F, V.degree
def locus (F : Family n) : ProjectiveVariety n :=
  ProjectiveVariety.closure (⋃ V ∈ F, V.points)
def hilbert (F : Family n) (D : ℕ) : ℕ := (locus F).hilbert D
def ComponentsDefinedInDegree (F : Family n) (L : ℕ) : Prop :=
  ∃ E : Set (Poly n), (∀ f ∈ E, ∃ d ≤ L, f.IsHomogeneous d) ∧
    ∀ V ∈ F, V.ideal ∈ (Ideal.span E).minimalPrimes
theorem points_locus (F : Family n) :
    (locus F).points = ⋃ V ∈ F, V.points := by
  classical
  ext p
  constructor
  · intro hp
    by_contra hnot
    have hnot' : ¬ ∃ V : ProjectiveVariety n, ∃ (_ : V ∈ F), p ∈ V.points := by
      simpa only [Set.mem_iUnion] using hnot
    have hchoose : ∀ V ∈ F, ∃ f : Poly n, f ∈ V.ideal ∧
        MvPolynomial.aeval p.rep f ≠ 0 := by
      intro V hV
      have hVnot : p ∉ V := by
        intro hpV
        exact hnot' ⟨V, ⟨hV, hpV⟩⟩
      have hnotforall : ¬ ∀ f, f ∈ V.ideal → MvPolynomial.aeval p.rep f = 0 := by
        intro hzero
        have hcone : p.rep ∈ V.affineCone.points := by
          change p.rep ∈ MvPolynomial.zeroLocus ℂ V.ideal
          exact MvPolynomial.mem_zeroLocus_iff.mpr hzero
        have hpV : Projectivization.mk ℂ p.rep p.rep_nonzero ∈ V :=
          (ProjectiveVariety.mem_points_mk_iff V p.rep p.rep_nonzero).2 hcone
        exact hVnot (by simpa using hpV)
      push Not at hnotforall
      exact hnotforall
    let g : ProjectiveVariety n → Poly n := fun V =>
      if hV : V ∈ F then Classical.choose (hchoose V hV) else 1
    have hg : ∀ V, V ∈ F → g V ∈ V.ideal ∧ MvPolynomial.aeval p.rep (g V) ≠ 0 := by
      intro V hV
      simpa [g, hV] using Classical.choose_spec (hchoose V hV)
    let q : Poly n := ∏ V ∈ F, g V
    have hq : q ∈ ProjectiveVariety.vanishingIdeal (⋃ V ∈ F, V.points) := by
      apply MvPolynomial.mem_vanishingIdeal_iff.mpr
      rintro v ⟨hv, hpv⟩
      simp only [Set.mem_iUnion] at hpv
      obtain ⟨W, hW, hpW⟩ := hpv
      have hzero : MvPolynomial.aeval v (g W) = 0 :=
        MvPolynomial.mem_zeroLocus_iff.mp (hpW v hv rfl) (g W) (hg W hW).1
      dsimp [q]
      rw [map_prod]
      exact Finset.prod_eq_zero hW hzero
    have hqzero : MvPolynomial.aeval p.rep q = 0 := by
      change p ∈ (ProjectiveVariety.closure (⋃ V ∈ F, V.points)).points at hp
      have hzero : p.rep ∈ MvPolynomial.zeroLocus ℂ
          (ProjectiveVariety.vanishingIdeal (⋃ V ∈ F, V.points)) :=
        hp p.rep p.rep_nonzero (Projectivization.mk_rep p)
      exact MvPolynomial.mem_zeroLocus_iff.mp hzero q hq
    have hqne : MvPolynomial.aeval p.rep q ≠ 0 := by
      dsimp [q]
      rw [map_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro V hV
      exact (hg V hV).2
    exact hqne hqzero
  · intro hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨V, hV, hpV⟩ := hp
    have hpUnion : p ∈ ⋃ W ∈ F, W.points := by
      simp only [Set.mem_iUnion]
      exact ⟨V, hV, hpV⟩
    simpa [locus] using ProjectiveVariety.subset_closure
      (⋃ W ∈ F, W.points) hpUnion
private theorem points_nonempty_of_isIrreducible (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) : V.points.Nonempty := by
  by_contra h
  have hEmpty : V.points = ∅ := by
    ext p
    constructor
    · intro hp
      exact h ⟨p, hp⟩
    · simp
  have htop : V.ideal = ⊤ := by
    rw [← V.vanishingIdeal_points]
    simp [ProjectiveVariety.vanishingIdeal,
      ProjectiveVariety.nonzeroRepresentatives, hEmpty,
      MvPolynomial.vanishingIdeal_empty]
  exact hV.ne_top htop
private theorem vanishingIdeal_iUnion_eq_iInf (F : ProjectiveFamily.Family n) :
    ProjectiveVariety.vanishingIdeal (⋃ V ∈ F, V.points) = ⨅ V ∈ F, V.ideal := by
  classical
  ext f
  constructor
  · intro hf
    change f ∈ MvPolynomial.vanishingIdeal ℂ
      (ProjectiveVariety.nonzeroRepresentatives (⋃ V ∈ F, V.points)) at hf
    simp only [Ideal.mem_iInf]
    intro V hV
    have hfV : f ∈ ProjectiveVariety.vanishingIdeal V.points := by
      apply MvPolynomial.mem_vanishingIdeal_iff.mpr
      intro x hx
      rcases hx with ⟨hx0, hxV⟩
      have hxUnion : x ∈ ProjectiveVariety.nonzeroRepresentatives
          (⋃ W ∈ F, W.points) := by
        exact ⟨hx0, by
          simp only [Set.mem_iUnion]
          exact ⟨V, hV, hxV⟩⟩
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf) x hxUnion
    rw [ProjectiveVariety.vanishingIdeal_points] at hfV
    exact hfV
  · intro hf
    change f ∈ MvPolynomial.vanishingIdeal ℂ
      (ProjectiveVariety.nonzeroRepresentatives (⋃ V ∈ F, V.points))
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro x hx
    rcases hx with ⟨hx0, hxUnion⟩
    simp only [Set.mem_iUnion] at hxUnion
    obtain ⟨V, hV, hxV⟩ := hxUnion
    have hf' : ∀ V, V ∈ F → f ∈ V.ideal := by
      simpa only [Ideal.mem_iInf] using hf
    have hfV : f ∈ V.ideal := hf' V hV
    rw [← ProjectiveVariety.vanishingIdeal_points V] at hfV
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp hfV) x ⟨hx0, hxV⟩
theorem irreducible_points_nonempty (V : ProjectiveVariety n) (hV : V.IsIrreducible) :
    V.points.Nonempty := points_nonempty_of_isIrreducible V hV
theorem degree_locus (F : Family n) (k : ℕ) (hF : IsPure F k) :
    (locus F).degree = degree F := by
  classical
  let G : AffineFamily.Family n := F.image ProjectiveVariety.affineCone
  have hcone_inj : Function.Injective (ProjectiveVariety.affineCone (n := n)) := by
    intro V W hVW
    apply ProjectiveVariety.ext
    exact congrArg AffineVariety.ideal hVW
  have hGpure : AffineFamily.IsPure G (k + 1) := by
    intro W hW
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp (by simpa [G] using hW)
    refine ⟨(hF V hV).1, ?_⟩
    rw [ProjectiveVariety.dimension_cone V
      (points_nonempty_of_isIrreducible V (hF V hV).1), (hF V hV).2]
  have hinf : (⨅ W ∈ G, W.ideal) = ⨅ V ∈ F, V.ideal := by
    ext f
    simp only [Ideal.mem_iInf]
    constructor
    · intro h V hV
      exact h (V.affineCone) (Finset.mem_image.mpr ⟨V, hV, rfl⟩)
    · intro h W hW
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp (by simpa [G] using hW)
      exact h V hV
  have hrad : (⨅ V ∈ F, V.ideal).IsRadical := by
    apply Ideal.isRadical_iInf
    intro V
    apply Ideal.isRadical_iInf
    intro _
    exact V.isRadical
  have hcone : (ProjectiveFamily.locus F).affineCone = AffineFamily.locus G := by
    apply AffineVariety.ext
    change ProjectiveVariety.vanishingIdeal (⋃ V ∈ F, V.points) =
      (⨅ W ∈ G, W.ideal).radical
    rw [vanishingIdeal_iUnion_eq_iInf F, hinf, hrad.radical]
  have hdegree_sum : AffineFamily.degree G = ProjectiveFamily.degree F := by
    change (∑ W ∈ F.image ProjectiveVariety.affineCone, W.degree) =
      ∑ V ∈ F, V.degree
    calc
      (∑ W ∈ F.image ProjectiveVariety.affineCone, W.degree) =
          ∑ V ∈ F, (V.affineCone).degree :=
        Finset.sum_image (fun V _ W _ h => hcone_inj h)
      _ = ∑ V ∈ F, V.degree := by
        apply Finset.sum_congr rfl
        intro V hV
        exact ProjectiveVariety.degree_cone V
  calc
    (locus F).degree = (locus F).affineCone.degree :=
      (ProjectiveVariety.degree_cone (locus F)).symm
    _ = (AffineFamily.locus G).degree := congrArg AffineVariety.degree hcone
    _ = AffineFamily.degree G := AffineFamily.degree_locus G (k + 1) hGpure
    _ = ProjectiveFamily.degree F := hdegree_sum
end ProjectiveFamily
def affineEmbedding {n : ℕ} (x : Point n) : ProjectivePoint (n+1) :=
  Projectivization.mk ℂ (Fin.cons 1 x) (by
    intro hz
    have h := congrFun hz 0
    simpa using h)
def projectiveClosure {n : ℕ} (V : AffineVariety n) : ProjectiveVariety (n+1) :=
  ProjectiveVariety.closure (affineEmbedding '' V.points)
private def projectiveDehomogenize {n : ℕ} : Poly (n+1) →+* Poly n :=
  (Polynomial.evalRingHom (1 : Poly n)).comp (MvPolynomial.finSuccEquiv ℂ n).toRingHom
private theorem projectiveDehomogenize_eq_aeval {n : ℕ} (f : Poly (n+1)) :
    projectiveDehomogenize f =
      MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X) f := by
  have h : projectiveDehomogenize =
      (MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [projectiveDehomogenize, Polynomial.evalRingHom, MvPolynomial.finSuccEquiv]
    · intro i
      cases i using Fin.cases with
      | zero => simp [projectiveDehomogenize, Polynomial.evalRingHom,
          MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
      | succ j => simp [projectiveDehomogenize, Polynomial.evalRingHom,
          MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  exact congrArg (fun F : Poly (n+1) →+* Poly n => F f) h
private theorem projectiveDehomogenize_totalDegree_le {n : ℕ} {D : ℕ}
    {f : Poly (n+1)} (hf : f.IsHomogeneous D) :
    (projectiveDehomogenize f).totalDegree ≤ D := by
  let p := MvPolynomial.finSuccEquiv ℂ n f
  change (Polynomial.eval 1 p).totalDegree ≤ D
  have hnat : p.natDegree ≤ D := by
    dsimp [p]
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact (MvPolynomial.degreeOf_le_totalDegree f 0).trans hf.totalDegree_le
  have hcoeff : ∀ i ∈ p.support, (p.coeff i).totalDegree ≤ D := by
    intro i hi
    have hiD : i ≤ D := (Polynomial.le_natDegree_of_mem_supp _ hi).trans hnat
    have hh := MvPolynomial.IsHomogeneous.finSuccEquiv_coeff_isHomogeneous hf i (D-i) (by omega)
    exact hh.totalDegree_le.trans (Nat.sub_le D i)
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  exact MvPolynomial.totalDegree_finsetSum_le (fun i hi => hcoeff i hi)
private theorem aeval_projectiveDehomogenize {n : ℕ} (x : Point n) (f : Poly (n+1)) :
    MvPolynomial.aeval x (projectiveDehomogenize f) =
      MvPolynomial.aeval (Fin.cons (1 : ℂ) x) f := by
  have h : ((MvPolynomial.aeval x).toRingHom).comp projectiveDehomogenize =
      (MvPolynomial.aeval (Fin.cons (1 : ℂ) x)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [projectiveDehomogenize, Polynomial.evalRingHom, MvPolynomial.finSuccEquiv]
    · intro i
      cases i using Fin.cases with
      | zero => simp [projectiveDehomogenize, Polynomial.evalRingHom, MvPolynomial.finSuccEquiv]
      | succ j => simp [projectiveDehomogenize, Polynomial.evalRingHom, MvPolynomial.finSuccEquiv]
  exact congrArg (fun F : Poly (n+1) →+* ℂ => F f) h
private theorem projectiveClosure_dehom_mem {n : ℕ} (V : AffineVariety n)
    {f : Poly (n+1)} (h : f ∈ (projectiveClosure V).ideal) :
    projectiveDehomogenize f ∈ V.ideal := by
  change f ∈ ProjectiveVariety.vanishingIdeal (affineEmbedding '' V.points) at h
  rw [← AffineVariety.vanishingIdeal_points V]
  apply MvPolynomial.mem_vanishingIdeal_iff.mpr
  intro x hx
  let v : Point (n+1) := Fin.cons (1 : ℂ) x
  have hv : v ≠ 0 := by
    intro he
    have h0 := congrFun he 0
    norm_num [v] at h0
  have hzero : MvPolynomial.aeval v f = 0 := by
    apply (MvPolynomial.mem_vanishingIdeal_iff.mp h) v
    refine ⟨hv, ⟨x, hx, ?_⟩⟩
    simp [affineEmbedding, v]
  rw [aeval_projectiveDehomogenize x f]
  simpa [v] using hzero
private theorem projectiveClosure_dehom_mem_iff {n : ℕ} (V : AffineVariety n)
    {D : ℕ} {f : Poly (n+1)} (hf : f.IsHomogeneous D) :
    f ∈ (projectiveClosure V).ideal ↔ projectiveDehomogenize f ∈ V.ideal := by
  change f ∈ ProjectiveVariety.vanishingIdeal (affineEmbedding '' V.points) ↔
    projectiveDehomogenize f ∈ V.ideal
  constructor
  · intro h
    exact projectiveClosure_dehom_mem V h
  · intro h
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro v hv
    obtain ⟨hv0, hp⟩ := hv
    obtain ⟨x, hx, hpx⟩ := hp
    let w : Point (n+1) := Fin.cons (1 : ℂ) x
    have hw : w ≠ 0 := by
      intro he
      have h0 := congrFun he 0
      norm_num [w] at h0
    have hpEq : Projectivization.mk ℂ v hv0 = Projectivization.mk ℂ w hw := by
      simpa [affineEmbedding, w] using hpx.symm
    obtain ⟨c, hc⟩ :=
      (Projectivization.mk_eq_mk_iff' ℂ v w hv0 hw).mp hpEq
    have hxzero : MvPolynomial.aeval x (projectiveDehomogenize f) = 0 :=
      MvPolynomial.mem_zeroLocus_iff.mp hx (projectiveDehomogenize f) h
    rw [← hc, ProjectiveVariety.aeval_smul_of_isHomogeneous c w f D hf,
      ← aeval_projectiveDehomogenize x f, hxzero, mul_zero]
noncomputable def projectiveHomogenize {n : ℕ} (D : ℕ) (f : Poly n) : Poly (n+1) :=
  ∑ i ∈ Finset.range (D+1),
    MvPolynomial.X (0 : Fin (n+1)) ^ (D-i) * MvPolynomial.rename Fin.succ
      (MvPolynomial.homogeneousComponent i f)
private theorem projectiveHomogenize_isHomogeneous {n : ℕ} (D : ℕ) (f : Poly n) :
    (projectiveHomogenize D f).IsHomogeneous D := by
  unfold projectiveHomogenize
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hX :
      (MvPolynomial.X (0 : Fin (n+1)) ^ (D-i) : Poly (n+1)).IsHomogeneous (D-i) :=
    MvPolynomial.isHomogeneous_X_pow _ _
  have hf : (MvPolynomial.rename (Fin.succ : Fin n → Fin (n+1))
      (MvPolynomial.homogeneousComponent i f)).IsHomogeneous i :=
    (MvPolynomial.homogeneousComponent_isHomogeneous i f).rename_isHomogeneous
  convert hX.mul hf using 1 <;> omega
private theorem projectiveDehomogenize_projectiveHomogenize {n : ℕ} (D : ℕ)
    (f : Poly n) (hf : f.totalDegree ≤ D) :
    projectiveDehomogenize (projectiveHomogenize D f) = f := by
  rw [projectiveDehomogenize_eq_aeval]
  simp only [projectiveHomogenize, map_sum, map_mul, map_pow,
    MvPolynomial.aeval_X, MvPolynomial.aeval_rename, Function.comp_def,
    Fin.cons_zero, Fin.cons_succ]
  have hsum :
      (∑ i ∈ Finset.range (D+1), MvPolynomial.homogeneousComponent i f) = f := by
    calc
      _ = ∑ i ∈ Finset.range (f.totalDegree+1),
          MvPolynomial.homogeneousComponent i f := by
        symm
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hf))
        intro i hi hnot
        simp only [Finset.mem_range, not_lt] at hnot
        have hlt : f.totalDegree < i := by
          have hi' := Finset.mem_range.mp hi
          omega
        apply MvPolynomial.homogeneousComponent_eq_zero
        exact hlt
      _ = f := MvPolynomial.sum_homogeneousComponent f
  have hid : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.X i) =
      AlgHom.id ℂ (Poly n) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [hid]
  simpa only [one_pow, one_mul, AlgHom.id_apply] using hsum
theorem projectiveClosure_hilbert {n : ℕ} (V : AffineVariety n) (D : ℕ) :
    (projectiveClosure V).hilbert D = V.hilbert D := by
  classical
  let J := (projectiveClosure V).ideal
  let S : Submodule ℂ (Poly (n+1) ⧸ J) :=
    (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ D).map
      (Ideal.Quotient.mkₐ ℂ J).toLinearMap
  let T : Submodule ℂ (Poly n ⧸ V.ideal) := V.restrictionSpace D
  let ψ : Poly (n+1) →ₐ[ℂ] Poly n ⧸ V.ideal :=
    (Ideal.Quotient.mkₐ ℂ V.ideal).comp
      (MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X)
        : Poly (n+1) →ₐ[ℂ] Poly n)
  have hJ : ∀ f : Poly (n+1), f ∈ J → ψ f = 0 := by
    intro f hf
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hmem := projectiveClosure_dehom_mem V (by simpa [J] using hf)
    simpa [ψ, projectiveDehomogenize_eq_aeval] using hmem
  let Q : Poly (n+1) ⧸ J →ₐ[ℂ] Poly n ⧸ V.ideal :=
    Ideal.Quotient.liftₐ J ψ hJ
  let e : S →ₗ[ℂ] T :=
    { toFun := fun x => ⟨Q x.1, by
        have hxmem : x.1 ∈ (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ D).map
            (Ideal.Quotient.mkₐ ℂ J).toLinearMap := x.2
        obtain ⟨f, hf, hxf⟩ := Submodule.mem_map.mp hxmem
        apply Submodule.mem_map.mpr
        refine ⟨projectiveDehomogenize f, ?_, ?_⟩
        · exact OAI.QuarticPowerFree.mem_totalSpace.mpr
            (projectiveDehomogenize_totalDegree_le hf)
        · change Ideal.Quotient.mk V.ideal (projectiveDehomogenize f) = Q x.1
          change Ideal.Quotient.mk J f = x.1 at hxf
          rw [← hxf]
          rw [projectiveDehomogenize_eq_aeval]
          change (Ideal.Quotient.mkₐ ℂ V.ideal)
              (MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X) f) =
            (Ideal.Quotient.liftₐ J ψ hJ) (Ideal.Quotient.mk J f)
          rw [Ideal.Quotient.liftₐ_apply]
          rfl⟩
      map_add' x y := by
        apply Subtype.ext
        simp [Q]
      map_smul' c x := by
        apply Subtype.ext
        simp [Q] }
  have hzero : ∀ x : S, e x = 0 → x = 0 := by
    intro x hx
    have hxmem : x.1 ∈ (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ D).map
        (Ideal.Quotient.mkₐ ℂ J).toLinearMap := x.2
    obtain ⟨f, hf, hxf⟩ := Submodule.mem_map.mp hxmem
    change Ideal.Quotient.mk J f = x.1 at hxf
    have hq0 : Q x.1 = 0 := congrArg Subtype.val hx
    have hq : Q (Ideal.Quotient.mk J f) = 0 := by
      rw [hxf]
      exact hq0
    have hψzero : ψ f = 0 := by
      change (Ideal.Quotient.liftₐ J ψ hJ) (Ideal.Quotient.mk J f) = 0 at hq
      rw [Ideal.Quotient.liftₐ_apply] at hq
      change ψ f = 0 at hq
      exact hq
    change (Ideal.Quotient.mk V.ideal)
      (MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X) f) = 0 at hψzero
    have hdehom : projectiveDehomogenize f ∈ V.ideal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [projectiveDehomogenize_eq_aeval]
      exact hψzero
    have hfJ : f ∈ J := (projectiveClosure_dehom_mem_iff V hf).2 hdehom
    apply Subtype.ext
    rw [← hxf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hfJ
  have hinj : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    have hsub : e (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    have hz := hzero (x-y) hsub
    exact sub_eq_zero.mp (congrArg Subtype.val hz)
  have hsurj : Function.Surjective e := by
    intro y
    obtain ⟨f, hf, hfy⟩ := Submodule.mem_map.mp y.2
    let g := projectiveHomogenize D f
    have hg : g.IsHomogeneous D := projectiveHomogenize_isHomogeneous D f
    let x : S := ⟨Ideal.Quotient.mk J g,
      Submodule.mem_map.mpr ⟨g, hg, rfl⟩⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change Q (Ideal.Quotient.mk J g) = y.1
    calc
      Q (Ideal.Quotient.mk J g) = Ideal.Quotient.mk V.ideal
          (projectiveDehomogenize g) := by
        simp only [Q, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk,
          ψ, projectiveDehomogenize_eq_aeval]
        rfl
      _ = Ideal.Quotient.mk V.ideal f := by
        rw [projectiveDehomogenize_projectiveHomogenize D f
          (OAI.QuarticPowerFree.mem_totalSpace.mp hf)]
      _ = y.1 := hfy
  change Module.finrank ℂ S = Module.finrank ℂ T
  exact (LinearEquiv.ofBijective e ⟨hinj, hsurj⟩).finrank_eq
private theorem projectiveClosure_hilbertPolynomial_eq {n : ℕ} (V : AffineVariety n) :
    (projectiveClosure V).hilbertPolynomial = V.hilbertPolynomial := by
  apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
  obtain ⟨NA, hA⟩ := Filter.eventually_atTop.mp V.hilbert_eventually
  obtain ⟨NP, hP⟩ := (projectiveClosure V).hilbert_eventually
  filter_upwards [Filter.eventually_atTop.mpr ⟨max NA NP + 1, by
    intro D hD
    have hDA : NA ≤ D := by omega
    have hDP : NP < D := by omega
    calc
      ((projectiveClosure V).hilbertPolynomial).eval (D : ℚ) =
          ((projectiveClosure V).hilbert D : ℚ) := (hP D hDP).symm
      _ = (V.hilbert D : ℚ) := by exact_mod_cast projectiveClosure_hilbert V D
      _ = V.hilbertPolynomial.eval (D : ℚ) := hA D hDA⟩] with D hD
  exact hD
theorem projectiveClosure_degree {n : ℕ} (V : AffineVariety n) :
    (projectiveClosure V).degree = V.degree := by
  have hpoly := projectiveClosure_hilbertPolynomial_eq V
  have hdim : (projectiveClosure V).dimension = V.dimension := by
    change (projectiveClosure V).hilbertPolynomial.natDegree =
      V.hilbertPolynomial.natDegree
    rw [hpoly]
  change
    ((projectiveClosure V).hilbertPolynomial).coeff ((projectiveClosure V).dimension) *
      (((projectiveClosure V).dimension).factorial : ℚ) =
    (((V.dimension).factorial : ℚ) * V.hilbertPolynomial.coeff V.dimension)
  rw [hdim, hpoly]
  ring
theorem projectiveClosure_dimension {n : ℕ} (V : AffineVariety n)
    (hV : V.points.Nonempty) : (projectiveClosure V).dimension = V.dimension := by
  have hpoly := projectiveClosure_hilbertPolynomial_eq V
  change (projectiveClosure V).hilbertPolynomial.natDegree =
    V.hilbertPolynomial.natDegree
  rw [hpoly]
theorem projectiveClosure_isIrreducible {n : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) : (projectiveClosure V).IsIrreducible := by
  apply (projectiveClosure V).isHomogeneous.isPrime_of_homogeneous_mem_or_mem
  · intro htop
    have hone : (1 : Poly (n+1)) ∈ (projectiveClosure V).ideal := by
      rw [htop]
      trivial
    have honeV := projectiveClosure_dehom_mem V hone
    exact hV.one_notMem (by simpa using honeV)
  · intro f g hf hg hfg
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    have hprod : projectiveDehomogenize f * projectiveDehomogenize g ∈ V.ideal := by
      simpa only [map_mul] using projectiveClosure_dehom_mem V hfg
    rcases hV.mem_or_mem hprod with h | h
    · exact Or.inl ((projectiveClosure_dehom_mem_iff V ha).2 h)
    · exact Or.inr ((projectiveClosure_dehom_mem_iff V hb).2 h)
@[simp] theorem ProjectiveFamily.locus_singleton {n : ℕ} (V : ProjectiveVariety n) :
    ProjectiveFamily.locus {V} = V := by
  apply ProjectiveVariety.ext
  change ProjectiveVariety.vanishingIdeal (⋃ W ∈ ({V} : Finset _), W.points) = V.ideal
  simpa using V.vanishingIdeal_points
theorem projectiveClosure_homogenize_mem {n : ℕ} (V : AffineVariety n)
    (g : Poly n) (hg : g ∈ V.ideal) :
    projectiveHomogenize g.totalDegree g ∈ (projectiveClosure V).ideal := by
  apply (projectiveClosure_dehom_mem_iff V
    (projectiveHomogenize_isHomogeneous g.totalDegree g)).mpr
  rwa [projectiveDehomogenize_projectiveHomogenize _ _ le_rfl]
theorem projectiveHomogenize_aeval {n : ℕ} (g : Poly n) :
    MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X)
      (projectiveHomogenize g.totalDegree g) = g := by
  rw [← projectiveDehomogenize_eq_aeval]
  exact projectiveDehomogenize_projectiveHomogenize _ _ le_rfl
theorem projectiveHomogenize_homogeneous {n : ℕ} (D : ℕ) (g : Poly n) :
    (projectiveHomogenize D g).IsHomogeneous D := projectiveHomogenize_isHomogeneous D g
theorem projectiveClosure_aeval_mem {n : ℕ} (V : AffineVariety n)
    (F : Poly (n+1)) (hF : F ∈ (projectiveClosure V).ideal) :
    MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X) F ∈ V.ideal := by
  rw [← projectiveDehomogenize_eq_aeval]
  exact projectiveClosure_dehom_mem V hF
theorem projectiveClosure_homogeneous_mem {n D : ℕ} (V : AffineVariety n)
    (F : Poly (n+1)) (hF : F.IsHomogeneous D) :
    F ∈ (projectiveClosure V).ideal ↔
      MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X) F ∈ V.ideal := by
  rw [← projectiveDehomogenize_eq_aeval]
  exact projectiveClosure_dehom_mem_iff V hF
end
end DistinctDistances
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.ComponentMultiplicityBound
noncomputable section
namespace OAI
namespace PiExponentJets.W22
open PiExponentJets.W64
open scoped BigOperators Classical
local instance ddLocal83x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Fintype σ]
theorem component_multiplicity_bound
    (I Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQhom : Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : Q ∈ I.minimalPrimes) (v : σ) (hv : MvPolynomial.X v ∉ Q)
    (hdegree : (actualHP Q hQhom).natDegree = (actualHP I hI).natDegree) :
    ∃ m : ℕ,
      Module.length (Localization.AtPrime Q)
        (Localization.AtPrime Q ⧸ I.map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = m ∧
      1 ≤ actualMultiplicity Q hQhom (actualHP I hI).natDegree ∧
      (m : ℚ) * actualMultiplicity Q hQhom (actualHP I hI).natDegree ≤
        actualMultiplicity I hI (actualHP I hI).natDegree := by
  classical
  obtain ⟨n, J, f, degrees, hmono, hstart, hend, hdata, hlength⟩ :=
    exists_homogeneous_component_length_count I Q hI hQ
  let D := (actualHP I hI).natDegree
  have hJ : ∀ i, (J i).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
    intro i
    by_cases hi : i < n
    · exact (hdata i hi).1
    · have heq : J i = ⊤ := by
        apply top_unique
        rw [← hend]
        exact (monotone_nat_of_le_succ hmono) (Nat.le_of_not_gt hi)
      rw [heq]
      exact Ideal.IsHomogeneous.top (MvPolynomial.homogeneousSubmodule σ k)
  have hIle : ∀ i, I ≤ J i := fun i =>
    hstart.symm.le.trans ((monotone_nat_of_le_succ hmono) (Nat.zero_le i))
  let P : Fin n → Ideal (MvPolynomial σ k) := fun i => (J i).colon {f i}
  have hP : ∀ i : Fin n, (P i).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) :=
    fun i => homogeneous_colon_singleton (J i) (hJ i) (hdata i i.isLt).2.1
  have hIP : ∀ i : Fin n, I ≤ P i := fun i =>
    (hIle i).trans (ideal_le_colon_singleton (J i) (f i))
  have hPdeg : ∀ i : Fin n, (actualHP (P i) (hP i)).natDegree ≤ D :=
    fun i => actualHP_natDegree_antitone hI (hP i) (hIP i)
  let U : ℕ → ℚ := fun i => actualMultiplicity (J i) (hJ i) D
  let V : ℕ → ℚ := fun i =>
    if hi : i < n then actualMultiplicity (P ⟨i, hi⟩) (hP ⟨i, hi⟩) D else 0
  have hUstep : ∀ i < n, U i = U (i+1) + V i := by
    intro i hi
    simp only [U, V, dite_eq_left hi]
    exact actualMultiplicity_cyclic_step (J i) (J (i+1)) (hJ i) (hJ (i+1))
      (f i) (hdata i hi).2.1 (hdata i hi).2.2.2.2 (hP ⟨i, hi⟩) D (hPdeg ⟨i, hi⟩)
  have hUzero : U 0 = actualMultiplicity I hI D :=
    actualMultiplicity_congr (hJ 0) hI hstart D
  have hUend : U n = 0 := by
    have htop := Ideal.IsHomogeneous.top (MvPolynomial.homogeneousSubmodule σ k)
    exact (actualMultiplicity_congr (hJ n) htop hend D).trans (actualMultiplicity_top htop D)
  have hsum : actualMultiplicity I hI D = ∑ i ∈ Finset.range n, V i := by
    have ht := rational_filtration_telescope U V n hUstep
    rw [hUzero, hUend, add_zero] at ht
    exact ht
  let m : ℕ := ∑ i ∈ Finset.range n, if (J i).colon {f i} = Q then 1 else 0
  have hm : Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = m := by
    rw [hlength]
    simp only [m, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hpositive : 1 ≤ actualMultiplicity Q hQhom D := by
    obtain ⟨N, hN⟩ := actualHP_eventually Q hQhom
    exact W27.prime_eventual_hilbert_coefficient_ge_one Q v hv (actualHP Q hQhom)
      (N+1) D (fun t ht => (hN t (by omega)).symm) hdegree
  refine ⟨m, hm, hpositive, ?_⟩
  rw [hsum]
  have hmcast : (m : ℚ) =
      ∑ i ∈ Finset.range n, if (J i).colon {f i} = Q then (1 : ℚ) else 0 := by
    simp only [m, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hmcast, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i < n := Finset.mem_range.mp hi
  simp only [V, dite_eq_left hin]
  by_cases heq : (J i).colon {f i} = Q
  · rw [ite_eq_left heq, one_mul]
    exact le_of_eq (actualMultiplicity_congr (hP ⟨i, hin⟩) hQhom heq D).symm
  · rw [ite_eq_right heq, zero_mul]
    exact actualMultiplicity_nonneg (P ⟨i, hin⟩) (hP ⟨i, hin⟩) D (hPdeg ⟨i, hin⟩)
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHilbertComparison
noncomputable section
namespace OAI
namespace PiExponentJets.W24
open MvPolynomial Polynomial Finset
open PiExponentJets.W64
local instance ddLocal86x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Fintype σ]
theorem normalization_binomial_lower_bound (s : ℕ)
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial (Fin s) k →ₐ[k] (MvPolynomial σ k ⧸ I))
    (hg : Function.Injective g) (F : Fin s → MvPolynomial σ k)
    (hF : ∀ i, Ideal.Quotient.mk I (F i) = g (MvPolynomial.X i))
    (D : ℕ) (hD : ∀ i, (F i).totalDegree ≤ D) (m : ℕ) :
    (m + s).choose s ≤ Module.finrank k (quotientDegreeFiltration I (D * m)) := by
  let L : restrictTotalDegree (Fin s) k m →ₗ[k]
      quotientDegreeFiltration I (D * m) :=
    { toFun := fun p => ⟨g p, by
        simpa only [Nat.mul_comm D m] using
          normalization_mem_quotientDegreeFiltration I g F hF D hD m p
            ((mem_restrictTotalDegree _ _ _).mp p.property)⟩
      map_add' := fun p q => Subtype.ext (g.map_add p q)
      map_smul' := fun c p => Subtype.ext (g.toLinearMap.map_smul c p) }
  rw [← W32.finrank_restrictTotalDegree k s m]
  exact LinearMap.finrank_le_finrank_of_injective (f := L)
    (fun p q h => Subtype.ext (hg (congrArg Subtype.val h)))
theorem normalization_binomial_lower_growth (s : ℕ)
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial (Fin s) k →ₐ[k] (MvPolynomial σ k ⧸ I))
    (hg : Function.Injective g) :
    ∃ D : ℕ, 0 < D ∧ ∀ m : ℕ,
      (m + s).choose s ≤ Module.finrank k (quotientDegreeFiltration I (D * m)) := by
  classical
  choose F hF using fun i : Fin s => Ideal.Quotient.mk_surjective (g (MvPolynomial.X i))
  let D := max (Finset.univ.sup fun i => (F i).totalDegree) 1
  have hD : ∀ i, (F i).totalDegree ≤ D := fun i =>
    (Finset.le_sup (f := fun j : Fin s => (F j).totalDegree)
      (Finset.mem_univ i)).trans (le_max_left _ _)
  exact ⟨D, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
    normalization_binomial_lower_bound s I g hg F hF D hD⟩
theorem prime_quotientDegreeFiltration_finrank_pos
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P) (n : ℕ) :
    0 < Module.finrank k (quotientDegreeFiltration P n) := by
  rw [W25.quotientDegreeFiltration_finrank_eq_sum P hP n]
  exact (W27.prime_quotientSection_finrank_pos P i hi 0).trans_le
    (Finset.single_le_sum (s := Finset.range (n + 1)) (a := 0)
      (f := fun j => Module.finrank k (quotientSection P j))
      (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
theorem prime_hilbert_natDegree_add_one_eq_krullDim
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P)
    (p : Polynomial ℚ) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
      (Module.finrank k (quotientSection P n) : ℚ)) :
    (p.natDegree + 1 : WithBot ℕ∞) = ringKrullDim (MvPolynomial σ k ⧸ P) := by
  have hpl : 0 < p.leadingCoeff :=
    W27.polynomial_leadingCoeff_pos_of_eventually_pos p N (by
      intro n hn
      rw [hp n hn]
      exact_mod_cast W27.prime_quotientSection_finrank_pos P i hi n)
  have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp (ne_of_gt hpl)
  obtain ⟨q, hqd, hq⟩ := exists_eventual_cumulative_polynomial
    (fun n => Module.finrank k (quotientSection P n)) p hp0 N hp
  have hqv (n : ℕ) (hn : N ≤ n) :
      q.eval (n : ℚ) = (Module.finrank k (quotientDegreeFiltration P n) : ℚ) := by
    rw [hq n hn, W25.quotientDegreeFiltration_finrank_eq_sum P hP n]
  have hql : 0 < q.leadingCoeff :=
    W27.polynomial_leadingCoeff_pos_of_eventually_pos q N (by
      intro n hn
      rw [hqv n hn]
      exact_mod_cast prime_quotientDegreeFiltration_finrank_pos P hP i hi n)
  obtain ⟨s, g, hg, hfin, hdim⟩ :=
    exists_finite_normalization_with_dimension k (MvPolynomial σ k ⧸ P)
  obtain ⟨D, hD, hlo⟩ := normalization_binomial_lower_growth s P g hg
  obtain ⟨C, E, hC, hup⟩ := W29.finite_normalization_upper_growth P g hfin
  have hdeg : q.natDegree = s := natDegree_eq_of_polynomial_growth_bounds
      q (W32.polynomialGrowth s) (W32.scaledPolynomialGrowth C s) s
      hql (W32.polynomialGrowth_leadingCoeff_pos s)
      (W32.polynomialGrowth_natDegree s) (W32.scaledPolynomialGrowth_natDegree_le C s)
      (D : ℚ) 0 (C : ℚ) (E : ℚ) N (by
        intro n hn
        have hDn : N ≤ D * n := hn.trans (by nlinarith)
        rw [add_zero, ← Nat.cast_mul, hqv (D * n) hDn, W32.polynomialGrowth_eval]
        exact_mod_cast hlo n) (by
        intro n hn
        rw [hqv n hn, ← Nat.cast_mul, ← Nat.cast_add,
          W32.scaledPolynomialGrowth_eval_finrank k C s (C * n + E)]
        exact_mod_cast hup n)
  rw [hdim, ← hdeg, hqd]
  norm_cast
theorem exists_prime_hilbert_polynomial_with_dimension
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P) :
    ∃ p : Polynomial ℚ,
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
        (Module.finrank k (quotientSection P n) : ℚ)) ∧
      (p.natDegree + 1 : WithBot ℕ∞) = ringKrullDim (MvPolynomial σ k ⧸ P) := by
  obtain ⟨p, N, hp⟩ := exists_homogeneous_hilbert_polynomial σ P hP
  have hp' (n : ℕ) (hn : N + 1 ≤ n) := (hp n (by omega)).symm
  exact ⟨p, ⟨N + 1, hp'⟩,
    prime_hilbert_natDegree_add_one_eq_krullDim P hP i hi p (N + 1) hp'⟩
end PiExponentJets.W24
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.CompleteIntersectionComponentBound
noncomputable section
namespace OAI
namespace PiExponentJets.W22
open PiExponentJets.W64
open scoped BigOperators
local instance ddLocal87x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Fintype σ]
theorem actualHP_regular_sequence
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length < Fintype.card σ)
    (hI : (Ideal.ofList rs).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    actualHP (Ideal.ofList rs) hI = regularSequenceHilbertPolynomial rs degrees := by
  apply actualHP_unique _ hI _
    (rationalDegreePolynomial (degreeAt degrees) rs.length).natDegree
  intro n hn
  exact regularSequenceHilbertPolynomial_eventually_exact
    (lt_of_le_of_lt (Nat.zero_le _) hlen) rs degrees hhom hreg hlen.le n hn
omit [Fintype σ] in
theorem regular_degreeAt_product_ne_zero
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs) :
    (∏ i ∈ Finset.range rs.length, degreeAt degrees i : ℕ) ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [degreeAt, dite_eq_left hi']
  exact Nat.ne_of_gt (PiExponentSiegel.W20.regular_homogeneous_degrees_pos
    rs degrees hhom hreg ⟨i, hi'⟩)
theorem actualHP_regular_sequence_natDegree
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length < Fintype.card σ)
    (hI : (Ideal.ofList rs).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    (actualHP (Ideal.ofList rs) hI).natDegree = Fintype.card σ - rs.length - 1 := by
  rw [actualHP_regular_sequence rs degrees hhom hreg hlen hI]
  have hp : (rationalDegreePolynomial (degreeAt degrees) rs.length).eval 1 ≠ 0 := by
    rw [rationalDegreePolynomial_eval_one]
    exact_mod_cast regular_degreeAt_product_ne_zero rs degrees hhom hreg
  exact (hilbertPolynomial_degree_and_leading _ _ (Nat.sub_pos_of_lt hlen) hp).1
theorem actualMultiplicity_regular_sequence
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length < Fintype.card σ)
    (hI : (Ideal.ofList rs).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    actualMultiplicity (Ideal.ofList rs) hI (actualHP (Ideal.ofList rs) hI).natDegree =
      (∏ i ∈ Finset.range rs.length, degreeAt degrees i : ℕ) := by
  rw [actualHP_regular_sequence_natDegree rs degrees hhom hreg hlen hI]
  unfold actualMultiplicity
  rw [actualHP_regular_sequence rs degrees hhom hreg hlen hI]
  exact regularSequenceHilbertPolynomial_multiplicity rs degrees hlen
theorem regular_sequence_component_length_le_degree_product
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length < Fintype.card σ)
    (Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hQhom : Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : Q ∈ (Ideal.ofList rs).minimalPrimes)
    (v : σ) (hv : MvPolynomial.X v ∉ Q)
    (hdim : ringKrullDim (MvPolynomial σ k ⧸ Q) =
      (Fintype.card σ - rs.length : ℕ)) :
    ∃ m : ℕ,
      Module.length (Localization.AtPrime Q)
        (Localization.AtPrime Q ⧸ (Ideal.ofList rs).map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = m ∧
      m ≤ ∏ i ∈ Finset.range rs.length, degreeAt degrees i := by
  have hI : (Ideal.ofList rs).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) := by
    simpa only [List.take_length] using
      PiExponentSiegel.W20.prefixIdeal_homogeneous rs degrees hhom rs.length
  obtain ⟨N, hN⟩ := actualHP_eventually Q hQhom
  have hQdim := W24.prime_hilbert_natDegree_add_one_eq_krullDim
    Q hQhom v hv (actualHP Q hQhom) (N+1) (fun n hn => (hN n (by omega)).symm)
  have hQdeg : (actualHP Q hQhom).natDegree + 1 = Fintype.card σ - rs.length := by
    exact_mod_cast hQdim.trans hdim
  have hdegree : (actualHP Q hQhom).natDegree =
      (actualHP (Ideal.ofList rs) hI).natDegree := by
    rw [actualHP_regular_sequence_natDegree rs degrees hhom hreg hlen hI]
    omega
  obtain ⟨m, hm, hpositive, hbound⟩ :=
    component_multiplicity_bound (Ideal.ofList rs) Q hI hQhom hQ v hv hdegree
  refine ⟨m, hm, ?_⟩
  have hprod := actualMultiplicity_regular_sequence rs degrees hhom hreg hlen hI
  rw [hprod] at hbound
  have hsmall : (m : ℚ) ≤ (∏ i ∈ Finset.range rs.length, degreeAt degrees i : ℕ) := by
    have hmpos : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    nlinarith
  exact_mod_cast hsmall
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.ComponentMultiplicitySum
noncomputable section
namespace OAI
namespace PiExponentJets.W22
open PiExponentJets.W64
open scoped BigOperators Classical
local instance ddLocal112x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem distinct_selected_factor_weight_le
    {τ β : Type*} [Fintype τ] (Q : τ → β) (hQinj : Function.Injective Q)
    (P : β) (W : τ → ℚ) (V : ℚ) (hV : 0 ≤ V)
    (hmatch : ∀ a, P = Q a → W a = V) :
    (∑ a, if P = Q a then W a else 0) ≤ V := by
  classical
  by_cases hex : ∃ a, P = Q a
  · obtain ⟨a, ha⟩ := hex
    have hsum : (∑ b, if P = Q b then W b else 0) = W a := by
      rw [Finset.sum_eq_single a]
      · simp only [ite_eq_left ha]
      · intro b _ hba
        have hb : P ≠ Q b := by
          intro hb
          exact hba (hQinj (hb.symm.trans ha))
        exact ite_eq_right hb
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ a))
    rw [hsum, hmatch a ha]
  · have hzero : (∑ a, if P = Q a then W a else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact ite_eq_right (fun ha => hex ⟨a, ha⟩)
    rw [hzero]
    exact hV
theorem grouped_count_weighted_sum_eq
    {τ β : Type*} [Fintype τ] (n : ℕ) (P : ℕ → β) (Q : τ → β) (W : τ → ℚ) :
    (∑ a, ((∑ i ∈ Finset.range n, if P i = Q a then 1 else 0 : ℕ) : ℚ) * W a) =
      ∑ i ∈ Finset.range n, ∑ a, if P i = Q a then W a else 0 := by
  classical
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  exact Finset.sum_comm
variable {k σ τ : Type*} [Field k] [Fintype σ] [Fintype τ]
theorem component_multiplicity_sum_bound
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (Q : τ → Ideal (MvPolynomial σ k)) [∀ a, (Q a).IsPrime]
    (hQinj : Function.Injective Q)
    (hQhom : ∀ a, (Q a).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : ∀ a, Q a ∈ I.minimalPrimes)
    (v : τ → σ) (hv : ∀ a, MvPolynomial.X (v a) ∉ Q a)
    (hdegree : ∀ a, (actualHP (Q a) (hQhom a)).natDegree = (actualHP I hI).natDegree) :
    ∃ m : τ → ℕ,
      (∀ a, Module.length (Localization.AtPrime (Q a))
        (Localization.AtPrime (Q a) ⧸ I.map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime (Q a)))) = m a) ∧
      (∀ a, 1 ≤ actualMultiplicity (Q a) (hQhom a) (actualHP I hI).natDegree) ∧
      (∑ a, (m a : ℚ) * actualMultiplicity (Q a) (hQhom a)
        (actualHP I hI).natDegree) ≤ actualMultiplicity I hI (actualHP I hI).natDegree := by
  classical
  obtain ⟨n, J, f, degrees, hmono, hstart, hend, hdata⟩ :=
    exists_homogeneous_cyclic_filtration_nat I hI
  let D := (actualHP I hI).natDegree
  have hJ : ∀ i, (J i).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
    intro i
    by_cases hi : i < n
    · exact (hdata i hi).1
    · have heq : J i = ⊤ := by
        apply top_unique
        rw [← hend]
        exact (monotone_nat_of_le_succ hmono) (Nat.le_of_not_gt hi)
      rw [heq]
      exact Ideal.IsHomogeneous.top (MvPolynomial.homogeneousSubmodule σ k)
  have hIle : ∀ i, I ≤ J i := fun i =>
    hstart.symm.le.trans ((monotone_nat_of_le_succ hmono) (Nat.zero_le i))
  let P : Fin n → Ideal (MvPolynomial σ k) := fun i => (J i).colon {f i}
  have hP : ∀ i : Fin n, (P i).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) :=
    fun i => homogeneous_colon_singleton (J i) (hJ i) (hdata i i.isLt).2.1
  have hIP : ∀ i : Fin n, I ≤ P i := fun i =>
    (hIle i).trans (ideal_le_colon_singleton (J i) (f i))
  have hPdeg : ∀ i : Fin n, (actualHP (P i) (hP i)).natDegree ≤ D :=
    fun i => actualHP_natDegree_antitone hI (hP i) (hIP i)
  let U : ℕ → ℚ := fun i => actualMultiplicity (J i) (hJ i) D
  let V : ℕ → ℚ := fun i =>
    if hi : i < n then actualMultiplicity (P ⟨i, hi⟩) (hP ⟨i, hi⟩) D else 0
  have hUstep : ∀ i < n, U i = U (i+1) + V i := by
    intro i hi
    simp only [U, V, dite_eq_left hi]
    exact actualMultiplicity_cyclic_step (J i) (J (i+1)) (hJ i) (hJ (i+1))
      (f i) (hdata i hi).2.1 (hdata i hi).2.2.2.2 (hP ⟨i, hi⟩) D (hPdeg ⟨i, hi⟩)
  have hUzero : U 0 = actualMultiplicity I hI D :=
    actualMultiplicity_congr (hJ 0) hI hstart D
  have hUend : U n = 0 := by
    have htop := Ideal.IsHomogeneous.top (MvPolynomial.homogeneousSubmodule σ k)
    exact (actualMultiplicity_congr (hJ n) htop hend D).trans (actualMultiplicity_top htop D)
  have hsum : actualMultiplicity I hI D = ∑ i ∈ Finset.range n, V i := by
    have ht := rational_filtration_telescope U V n hUstep
    rw [hUzero, hUend, add_zero] at ht
    exact ht
  let m : τ → ℕ := fun a =>
    ∑ i ∈ Finset.range n, if (J i).colon {f i} = Q a then 1 else 0
  have hm : ∀ a, Module.length (Localization.AtPrime (Q a))
      (Localization.AtPrime (Q a) ⧸ I.map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime (Q a)))) = m a := by
    intro a
    have hlength := localized_cyclic_filtration_length I (Q a) (hQ a)
      J hmono hstart n hend f
      (fun i hi => (hdata i hi).2.2.2.2) (fun i hi => (hdata i hi).2.2.2.1)
    rw [hlength]
    simp only [m, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hpositive : ∀ a, 1 ≤ actualMultiplicity (Q a) (hQhom a) D := by
    intro a
    obtain ⟨N, hN⟩ := actualHP_eventually (Q a) (hQhom a)
    exact W27.prime_eventual_hilbert_coefficient_ge_one (Q a) (v a) (hv a)
      (actualHP (Q a) (hQhom a)) (N+1) D
      (fun t ht => (hN t (by omega)).symm) (hdegree a)
  refine ⟨m, hm, hpositive, ?_⟩
  change (∑ a, (m a : ℚ) * actualMultiplicity (Q a) (hQhom a) D) ≤
    actualMultiplicity I hI D
  rw [hsum]
  have hgroup := grouped_count_weighted_sum_eq n
    (fun i => (J i).colon {f i}) Q (fun a => actualMultiplicity (Q a) (hQhom a) D)
  change (∑ a, (m a : ℚ) * actualMultiplicity (Q a) (hQhom a) D) = _ at hgroup
  rw [hgroup]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i < n := Finset.mem_range.mp hi
  have hnonneg : 0 ≤ V i := by
    simp only [V, dite_eq_left hin]
    exact actualMultiplicity_nonneg (P ⟨i, hin⟩) (hP ⟨i, hin⟩) D (hPdeg ⟨i, hin⟩)
  apply distinct_selected_factor_weight_le Q hQinj ((J i).colon {f i})
    (fun a => actualMultiplicity (Q a) (hQhom a) D) (V i) hnonneg
  intro a heq
  simp only [V, dite_eq_left hin]
  exact (actualMultiplicity_congr (hP ⟨i, hin⟩) (hQhom a) heq D).symm
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeCutBudget
noncomputable section
namespace OAI
namespace PiExponentJets.W22
open PiExponentJets.W64
open scoped BigOperators Classical
local instance ddLocal113x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ τ : Type*} [Field k] [Fintype σ] [Fintype τ]
noncomputable def actualLocalLength (I Q : Ideal (MvPolynomial σ k)) [Q.IsPrime] : ℕ :=
  (Module.length (Localization.AtPrime Q)
    (Localization.AtPrime Q ⧸ I.map
      (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q)))).toNat
theorem actualLocalLength_spec
    (I Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : Q ∈ I.minimalPrimes) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = actualLocalLength I Q := by
  obtain ⟨n, J, f, d, hmono, hstart, hend, hdata, hlength⟩ :=
    exists_homogeneous_component_length_count I Q hI hQ
  let m : ℕ := ∑ i ∈ Finset.range n, if (J i).colon {f i} = Q then 1 else 0
  have hm : Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = m := by
    rw [hlength]
    simp only [m, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [actualLocalLength, hm, ENat.toNat_natCast]
omit [Fintype σ] in
theorem primeCut_isHomogeneous
    (P : Ideal (MvPolynomial σ k))
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) :
    (Ideal.span {f} ⊔ P).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  have hsingle : (Ideal.span {f}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
    apply Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule σ k)
    intro x hx
    have hxf : x = f := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨d, hf⟩
  exact hsingle.sup hP
theorem actualHP_prime_cut_degree_multiplicity
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hfP : f ∉ P) (hd : 0 < d) (s : ℕ)
    (hdegree : (actualHP P hP).natDegree = s+1) :
    (actualHP (Ideal.span {f} ⊔ P) (primeCut_isHomogeneous P hP f hf)).natDegree = s ∧
      actualMultiplicity (Ideal.span {f} ⊔ P) (primeCut_isHomogeneous P hP f hf) s =
        (d : ℚ) * actualMultiplicity P hP (s+1) := by
  obtain ⟨N, hN⟩ := actualHP_eventually P hP
  obtain ⟨q, ⟨M, hM⟩, hqdegree, hqmult⟩ :=
    prime_hypersurface_actual_hilbert_degree P hP f hf hfP hd
      (actualHP P hP) N s hN hdegree
  have hq : actualHP (Ideal.span {f} ⊔ P) (primeCut_isHomogeneous P hP f hf) = q :=
    actualHP_unique _ _ q M hM
  refine ⟨by rw [hq]; exact hqdegree, ?_⟩
  unfold actualMultiplicity
  rw [hq]
  simpa only [Polynomial.leadingCoeff, hqdegree, hdegree] using hqmult
theorem prime_cut_component_budget
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hfP : f ∉ P) (hd : 0 < d) (s : ℕ)
    (hdegree : (actualHP P hP).natDegree = s+1)
    (Q : τ → Ideal (MvPolynomial σ k)) [∀ a, (Q a).IsPrime]
    (hQinj : Function.Injective Q)
    (hQhom : ∀ a, (Q a).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : ∀ a, Q a ∈ (Ideal.span {f} ⊔ P).minimalPrimes)
    (v : τ → σ) (hv : ∀ a, MvPolynomial.X (v a) ∉ Q a)
    (hchildDegree : ∀ a, (actualHP (Q a) (hQhom a)).natDegree = s) :
    (∑ a, (actualLocalLength (Ideal.span {f} ⊔ P) (Q a) : ℚ) *
      actualMultiplicity (Q a) (hQhom a) s) ≤
      (d : ℚ) * actualMultiplicity P hP (s+1) := by
  have hI := primeCut_isHomogeneous P hP f hf
  obtain ⟨hIdegree, hImult⟩ := actualHP_prime_cut_degree_multiplicity
    P hP f hf hfP hd s hdegree
  obtain ⟨m, hm, hpositive, hbudget⟩ := component_multiplicity_sum_bound
    (Ideal.span {f} ⊔ P) hI Q hQinj hQhom hQ v hv
      (fun a => (hchildDegree a).trans hIdegree.symm)
  have hmactual : ∀ a, actualLocalLength (Ideal.span {f} ⊔ P) (Q a) = m a := by
    intro a
    unfold actualLocalLength
    rw [hm a, ENat.toNat_natCast]
  simpa only [hIdegree, hmactual, hImult] using hbudget
theorem actualHP_natDegree_of_prime_dimension
    (Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hQ : Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ Q) (s : ℕ)
    (hdim : ringKrullDim (MvPolynomial σ k ⧸ Q) = (s+1 : ℕ)) :
    (actualHP Q hQ).natDegree = s := by
  obtain ⟨N, hN⟩ := actualHP_eventually Q hQ
  have h := W24.prime_hilbert_natDegree_add_one_eq_krullDim Q hQ v hv
    (actualHP Q hQ) (N+1) (fun n hn => (hN n (by omega)).symm)
  have heq : (actualHP Q hQ).natDegree + 1 = s+1 := by exact_mod_cast h.trans hdim
  omega
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.RetainedIntersectionCycles
noncomputable section
namespace OAI
namespace PiExponentJets.W22
open scoped BigOperators Classical
local instance ddLocal114x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u v w
def ProjectiveComponent (k : Type u) (σ : Type v) [Field k] :=
  {P : Ideal (MvPolynomial σ k) // P.IsPrime ∧
    P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) ∧
    ∃ i : σ, MvPolynomial.X i ∉ P}
namespace ProjectiveComponent
variable {k : Type u} {σ : Type v} [Field k]
instance (P : ProjectiveComponent k σ) : P.val.IsPrime := P.property.1
theorem homogeneous (P : ProjectiveComponent k σ) :
    P.val.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := P.property.2.1
noncomputable def coordinate (P : ProjectiveComponent k σ) : σ :=
  P.property.2.2.choose
theorem coordinate_not_mem (P : ProjectiveComponent k σ) :
    MvPolynomial.X P.coordinate ∉ P.val := P.property.2.2.choose_spec
variable [Fintype σ]
noncomputable def hilbertDegree (P : ProjectiveComponent k σ) : ℚ :=
  actualMultiplicity P.val P.homogeneous (actualHP P.val P.homogeneous).natDegree
theorem hilbertDegree_ge_one (P : ProjectiveComponent k σ) : 1 ≤ P.hilbertDegree := by
  obtain ⟨N, hN⟩ := actualHP_eventually P.val P.homogeneous
  exact W27.prime_eventual_hilbert_coefficient_ge_one P.val P.coordinate P.coordinate_not_mem
    (actualHP P.val P.homogeneous) (N+1) (actualHP P.val P.homogeneous).natDegree
    (fun n hn => (hN n (by omega)).symm) rfl
end ProjectiveComponent
structure RetainedPrimeCycle (k : Type u) (σ : Type v) [Field k] where
  Index : Type w
  finiteIndex : Fintype Index
  component : Index → ProjectiveComponent k σ
  coefficient : Index → ℕ
namespace RetainedPrimeCycle
variable {k : Type u} {σ : Type v} [Field k] [Fintype σ]
instance (C : RetainedPrimeCycle.{u,v,w} k σ) : Fintype C.Index := C.finiteIndex
noncomputable def degree (C : RetainedPrimeCycle.{u,v,w} k σ) : ℚ :=
  ∑ a, (C.coefficient a : ℚ) * (C.component a).hilbertDegree
noncomputable def coefficientAt (C : RetainedPrimeCycle.{u,v,w} k σ)
    (P : ProjectiveComponent k σ) : ℕ :=
  ∑ a, if C.component a = P then C.coefficient a else 0
theorem degree_nonneg (C : RetainedPrimeCycle.{u,v,w} k σ) : 0 ≤ C.degree := by
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (Nat.cast_nonneg _) (le_trans (by norm_num)
    (ProjectiveComponent.hilbertDegree_ge_one (C.component a)))
theorem coefficientAt_le_degree (C : RetainedPrimeCycle.{u,v,w} k σ)
    (P : ProjectiveComponent k σ) : (C.coefficientAt P : ℚ) ≤ C.degree := by
  unfold coefficientAt degree
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases h : C.component a = P
  · simp only [ite_eq_left h]
    have hc : (0 : ℚ) ≤ C.coefficient a := Nat.cast_nonneg _
    have hd := (C.component a).hilbertDegree_ge_one
    nlinarith
  · simp only [ite_eq_right h, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (le_trans (by norm_num)
      (C.component a).hilbertDegree_ge_one)
structure ProperCut (C : RetainedPrimeCycle.{u,v,w} k σ) where
  polynomial : MvPolynomial σ k
  polynomialDegree : ℕ
  positiveDegree : 0 < polynomialDegree
  homogeneous : polynomial.IsHomogeneous polynomialDegree
  avoidsParent : ∀ a, polynomial ∉ (C.component a).val
  dimensionIndex : ℕ
  parentDegree : ∀ a,
    (actualHP (C.component a).val (C.component a).homogeneous).natDegree = dimensionIndex+1
  Child : C.Index → Type w
  finiteChild : ∀ a, Fintype (Child a)
  child : ∀ a, Child a → ProjectiveComponent k σ
  distinctChild : ∀ a, Function.Injective (child a)
  minimalChild : ∀ a b,
    (child a b).val ∈ (Ideal.span {polynomial} ⊔ (C.component a).val).minimalPrimes
  childDegree : ∀ a b,
    (actualHP (child a b).val (child a b).homogeneous).natDegree = dimensionIndex
namespace ProperCut
variable {C : RetainedPrimeCycle.{u,v,w} k σ}
instance (F : ProperCut C) (a : C.Index) : Fintype (F.Child a) := F.finiteChild a
noncomputable def cutLength (F : ProperCut C) (a : C.Index) (b : F.Child a) : ℕ :=
  actualLocalLength (Ideal.span {F.polynomial} ⊔ (C.component a).val) (F.child a b).val
theorem cutLength_spec (F : ProperCut C) (a : C.Index) (b : F.Child a) :
    Module.length (Localization.AtPrime (F.child a b).val)
      (Localization.AtPrime (F.child a b).val ⧸
        (Ideal.span {F.polynomial} ⊔ (C.component a).val).map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime (F.child a b).val))) =
      F.cutLength a b :=
  actualLocalLength_spec _ _
    (primeCut_isHomogeneous _ (C.component a).homogeneous F.polynomial F.homogeneous)
    (F.minimalChild a b)
noncomputable def next (F : ProperCut C) : RetainedPrimeCycle.{u,v,w} k σ where
  Index := Σ a : C.Index, F.Child a
  finiteIndex := inferInstance
  component := fun x => F.child x.1 x.2
  coefficient := fun x => C.coefficient x.1 * F.cutLength x.1 x.2
@[simp] theorem next_component (F : ProperCut C) (a : C.Index) (b : F.Child a) :
    F.next.component ⟨a,b⟩ = F.child a b := rfl
@[simp] theorem next_coefficient (F : ProperCut C) (a : C.Index) (b : F.Child a) :
    F.next.coefficient ⟨a,b⟩ = C.coefficient a * F.cutLength a b := rfl
def CoversBelow (F : ProperCut C) (T : Ideal (MvPolynomial σ k)) : Prop :=
  ∀ a Q, Q ∈ (Ideal.span {F.polynomial} ⊔ (C.component a).val).minimalPrimes →
    Q ≤ T → ∃ b, (F.child a b).val = Q
theorem parent_budget (F : ProperCut C) (a : C.Index) :
    (∑ b, (F.cutLength a b : ℚ) * (F.child a b).hilbertDegree) ≤
      (F.polynomialDegree : ℚ) * (C.component a).hilbertDegree := by
  have hinj : Function.Injective (fun b : F.Child a => (F.child a b).val) := by
    intro b c h
    exact F.distinctChild a (Subtype.ext h)
  have h := prime_cut_component_budget (C.component a).val (C.component a).homogeneous
    F.polynomial F.homogeneous (F.avoidsParent a) F.positiveDegree F.dimensionIndex
    (F.parentDegree a) (fun b : F.Child a => (F.child a b).val) hinj
    (fun b => (F.child a b).homogeneous) (F.minimalChild a)
    (fun b => (F.child a b).coordinate) (fun b => (F.child a b).coordinate_not_mem)
    (F.childDegree a)
  simpa only [cutLength, ProjectiveComponent.hilbertDegree, F.childDegree, F.parentDegree] using h
theorem degree_next_le (F : ProperCut C) :
    F.next.degree ≤ (F.polynomialDegree : ℚ) * C.degree := by
  change (∑ x : Σ a : C.Index, F.Child a,
    ((C.coefficient x.1 * F.cutLength x.1 x.2 : ℕ) : ℚ) *
      (F.child x.1 x.2).hilbertDegree) ≤ _
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ a, (C.coefficient a : ℚ) *
        ((F.polynomialDegree : ℚ) * (C.component a).hilbertDegree) := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [Nat.cast_mul, mul_assoc, Finset.mul_sum] using
        mul_le_mul_of_nonneg_left (F.parent_budget a) (Nat.cast_nonneg (C.coefficient a))
    _ = (F.polynomialDegree : ℚ) * C.degree := by
      rw [degree, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
end ProperCut
inductive ProperCutHistory (C₀ : RetainedPrimeCycle.{u,v,w} k σ) :
    RetainedPrimeCycle.{u,v,w} k σ → ℕ → Prop
  | nil : ProperCutHistory C₀ C₀ 1
  | step {C : RetainedPrimeCycle.{u,v,w} k σ} {e : ℕ}
      (previous : ProperCutHistory C₀ C e) (F : ProperCut C) :
      ProperCutHistory C₀ F.next (e * F.polynomialDegree)
theorem ProperCutHistory.degree_bound
    {C₀ C : RetainedPrimeCycle.{u,v,w} k σ} {e : ℕ}
    (h : ProperCutHistory C₀ C e) : C.degree ≤ (e : ℚ) * C₀.degree := by
  induction h with
  | nil => simp
  | @step C e previous F ih =>
    calc
      F.next.degree ≤ (F.polynomialDegree : ℚ) * C.degree := F.degree_next_le
      _ ≤ (F.polynomialDegree : ℚ) * ((e : ℚ) * C₀.degree) :=
        mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg F.polynomialDegree)
      _ = ((e * F.polynomialDegree : ℕ) : ℚ) * C₀.degree := by
        rw [Nat.cast_mul]
        ring
theorem ProperCutHistory.coefficient_bound
    {C₀ C : RetainedPrimeCycle.{u,v,w} k σ} {e : ℕ}
    (h : ProperCutHistory C₀ C e) (P : ProjectiveComponent k σ) :
    (C.coefficientAt P : ℚ) ≤ (e : ℚ) * C₀.degree :=
  (C.coefficientAt_le_degree P).trans h.degree_bound
end RetainedPrimeCycle
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.RetainedMinimalPrimeFamily
noncomputable section
namespace OAI
namespace PiExponentJets.W22
open scoped Classical
local instance ddLocal115x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k] [Fintype σ]
def RetainedMinimalPrime (I T : Ideal (MvPolynomial σ k)) :=
  {Q : Ideal (MvPolynomial σ k) // Q ∈ I.minimalPrimes ∧ Q ≤ T}
namespace RetainedMinimalPrime
variable {I T : Ideal (MvPolynomial σ k)}
noncomputable instance finiteFamily (I T : Ideal (MvPolynomial σ k)) :
    Fintype (RetainedMinimalPrime I T) := by
  have hfinite : {Q : Ideal (MvPolynomial σ k) | Q ∈ I.minimalPrimes ∧ Q ≤ T}.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ k) I).subset
      (fun _ h => h.1)
  exact hfinite.fintype
instance (Q : RetainedMinimalPrime I T) : Q.val.IsPrime := Q.property.1.1.1
noncomputable def toComponent
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ T) (Q : RetainedMinimalPrime I T) :
    ProjectiveComponent k σ :=
  ⟨Q.val, Q.property.1.1.1,
    PiExponentSiegel.W17.ConeLocalLength.minimalPrime_isHomogeneous I Q.val hI Q.property.1,
    v, fun h => hv (Q.property.2 h)⟩
omit [Fintype σ] in
@[simp] theorem toComponent_val
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ T) (Q : RetainedMinimalPrime I T) :
    (toComponent hI v hv Q).val = Q.val := rfl
omit [Fintype σ] in
theorem toComponent_injective
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ T) :
    Function.Injective (toComponent hI v hv : RetainedMinimalPrime I T → ProjectiveComponent k σ) := by
  intro Q R h
  exact Subtype.ext (congrArg (fun P : ProjectiveComponent k σ => P.val) h)
end RetainedMinimalPrime
namespace RetainedPrimeCycle
noncomputable def canonicalRetainedCut
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hchildDim : ∀ a
      (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T),
      ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ)) : ProperCut C where
  polynomial := f
  polynomialDegree := d
  positiveDegree := hd
  homogeneous := hf
  avoidsParent := havoid
  dimensionIndex := s
  parentDegree := hparent
  Child := fun a => RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T
  finiteChild := fun _ => inferInstance
  child := fun a => RetainedMinimalPrime.toComponent
    (primeCut_isHomogeneous _ (C.component a).homogeneous f hf) v hv
  distinctChild := fun a => RetainedMinimalPrime.toComponent_injective
    (primeCut_isHomogeneous _ (C.component a).homogeneous f hf) v hv
  minimalChild := fun _ Q => Q.property.1
  childDegree := fun a Q => actualHP_natDegree_of_prime_dimension Q.val
    (RetainedMinimalPrime.toComponent
      (primeCut_isHomogeneous _ (C.component a).homogeneous f hf) v hv Q).homogeneous
    v (fun h => hv (Q.property.2 h)) s (hchildDim a Q)
theorem canonicalRetainedCut_covers
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hchildDim : ∀ a
      (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T),
      ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ)) :
    (canonicalRetainedCut C f d hd hf havoid s hparent T v hv hchildDim).CoversBelow T := by
  intro a Q hQ hQT
  exact ⟨⟨Q, hQ, hQT⟩, rfl⟩
theorem canonicalRetainedCut_next_le_target
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hchildDim : ∀ a
      (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T),
      ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ)) :
    ∀ x, ((canonicalRetainedCut C f d hd hf havoid s hparent T v hv hchildDim).next.component x).val ≤ T := by
  intro x
  exact x.2.property.2
end RetainedPrimeCycle
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.EquidimensionalRetainedCut
noncomputable section
namespace OAI
namespace PiExponentJets.W22.RetainedPrimeCycle
local instance ddLocal116x3z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k] [Fintype σ]
theorem retainedChild_dimension
    (C : RetainedPrimeCycle.{u,u,u} k σ) (f : MvPolynomial σ k)
    (havoid : ∀ a, f ∉ (C.component a).val) (s : ℕ)
    (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (a : C.Index)
    (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T) :
    ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ) := by
  obtain ⟨N, hN⟩ := actualHP_eventually (C.component a).val (C.component a).homogeneous
  have hPdim := W24.prime_hilbert_natDegree_add_one_eq_krullDim (C.component a).val
    (C.component a).homogeneous (C.component a).coordinate (C.component a).coordinate_not_mem
    (actualHP (C.component a).val (C.component a).homogeneous) (N+1)
    (fun n hn => (hN n (by omega)).symm)
  have hdim : ringKrullDim (MvPolynomial σ k ⧸ (C.component a).val) = (s+2 : ℕ) := by
    calc
      _ = ((actualHP (C.component a).val (C.component a).homogeneous).natDegree + 1 :
          WithBot ℕ∞) := hPdim.symm
      _ = ((s+2 : ℕ) : WithBot ℕ∞) := by
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact congrArg (fun n : ℕ => (n : WithBot ℕ∞)) (by rw [hparent a])
  exact W24.minimal_prime_hypersurface_dimension k σ (C.component a).val Q.val f
    (havoid a) (by simpa only [sup_comm] using Q.property.1) s hdim
noncomputable def equidimensionalRetainedCut
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T) : ProperCut C :=
  canonicalRetainedCut C f d hd hf havoid s hparent T v hv
    (retainedChild_dimension C f havoid s hparent T)
theorem equidimensionalRetainedCut_covers
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T) :
    (equidimensionalRetainedCut C f d hd hf havoid s hparent T v hv).CoversBelow T :=
  canonicalRetainedCut_covers C f d hd hf havoid s hparent T v hv
    (retainedChild_dimension C f havoid s hparent T)
end PiExponentJets.W22.RetainedPrimeCycle
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.NaturalMultiplicityPropagation
noncomputable section
namespace OAI
namespace PiExponentJets.W22
open scoped BigOperators Classical
local instance ddLocal132x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem minimal_cut_of_intermediate_parent
    {A : Type*} [CommRing A] (I P Q : Ideal A) (x : A)
    (hQ : Q ∈ (I ⊔ Ideal.span {x}).minimalPrimes) (hIP : I ≤ P) (hPQ : P ≤ Q) :
    Q ∈ (P ⊔ Ideal.span {x}).minimalPrimes := by
  refine ⟨⟨hQ.1.1, sup_le hPQ (le_sup_right.trans hQ.1.2)⟩, ?_⟩
  intro K hK hKQ
  exact hQ.2 ⟨hK.1, (sup_le_sup hIP le_rfl).trans hK.2⟩ hKQ
universe u
variable {k σ : Type u} [Field k] [Fintype σ]
omit [Fintype σ] in
theorem cut_ideal_homogeneous
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (x : MvPolynomial σ k) (hx : x.IsHomogeneous d) :
    (I ⊔ Ideal.span {x}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  simpa only [sup_comm] using primeCut_isHomogeneous I hI x hx
theorem natural_local_onecut_recurrence
    (I Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (x : MvPolynomial σ k) (hx : x.IsHomogeneous d)
    (hQ : Q ∈ (I ⊔ Ideal.span {x}).minimalPrimes)
    (hdim : ringKrullDim (Localization.AtPrime Q ⧸
      I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = 1)
    (hregular : Function.Injective
      (W28.LocalIntersection.quotientMul
        (I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q)))
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q) x))) :
    actualLocalLength (I ⊔ Ideal.span {x}) Q =
      ∑ P : MinimalParentsBelow I Q, actualLocalLength I P.val *
        actualLocalLength (P.val ⊔ Ideal.span {x}) Q := by
  have hrec := localized_onecut_parent_recurrence I Q x hdim hregular
  have hsum : globalParentCutSum I Q x =
      ((∑ P : MinimalParentsBelow I Q, actualLocalLength I P.val *
        actualLocalLength (P.val ⊔ Ideal.span {x}) Q : ℕ) : ℕ∞) := by
    unfold globalParentCutSum
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro P _
    have hP := PiExponentSiegel.W17.ConeLocalLength.minimalPrime_isHomogeneous
      I P.val hI P.property.1
    have hQP := minimal_cut_of_intermediate_parent I P.val Q x hQ
      P.property.1.1.2 P.property.2
    rw [actualLocalLength_spec I P.val hI P.property.1,
      actualLocalLength_spec (P.val ⊔ Ideal.span {x}) Q
        (cut_ideal_homogeneous P.val hP x hx) hQP, Nat.cast_mul]
  rw [actualLocalLength_spec (I ⊔ Ideal.span {x}) Q
    (cut_ideal_homogeneous I hI x hx) hQ, hsum] at hrec
  exact_mod_cast hrec
noncomputable def parentChildIncidenceEquiv
    (I T : Ideal (MvPolynomial σ k)) (x : MvPolynomial σ k) :
    (Σ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T, MinimalParentsBelow I Q.val) ≃
      (Σ P : RetainedMinimalPrime I T,
        {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val}) where
  toFun z := ⟨⟨z.2.val, z.2.property.1, z.2.property.2.trans z.1.property.2⟩,
    z.1, z.2.property.2⟩
  invFun z := ⟨z.2.val, z.1.val, z.1.property.1, z.2.property⟩
  left_inv := by rintro ⟨Q,P⟩; rfl
  right_inv := by rintro ⟨P,Q⟩; rfl
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.MultiplicityCycles
noncomputable section
namespace OAI
namespace PiExponentJets.W22
open scoped BigOperators Classical
local instance ddLocal133x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k] [Fintype σ]
noncomputable def actualMultiplicityCycle
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T) :
    RetainedPrimeCycle.{u,u,u} k σ where
  Index := RetainedMinimalPrime I T
  finiteIndex := inferInstance
  component := RetainedMinimalPrime.toComponent hI v hv
  coefficient := fun P => actualLocalLength I P.val
theorem actualMultiplicityCycle_coefficient
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (P : RetainedMinimalPrime I T) :
    (actualMultiplicityCycle I hI T v hv).coefficientAt
      (RetainedMinimalPrime.toComponent hI v hv P) = actualLocalLength I P.val := by
  unfold RetainedPrimeCycle.coefficientAt
  change (∑ Q : RetainedMinimalPrime I T,
    if RetainedMinimalPrime.toComponent hI v hv Q = RetainedMinimalPrime.toComponent hI v hv P
      then actualLocalLength I Q.val else 0) = _
  rw [Finset.sum_eq_single P]
  · exact ite_eq_left rfl
  · intro Q _ hQP
    exact ite_eq_right (fun heq => hQP (RetainedMinimalPrime.toComponent_injective hI v hv heq))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ P))
theorem actualMultiplicityCycle_cut_expansion
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (x : MvPolynomial σ k) (hx : x.IsHomogeneous d)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hdim : ∀ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
      ringKrullDim (Localization.AtPrime Q.val ⧸
        I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val))) = 1)
    (hregular : ∀ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
      Function.Injective (W28.LocalIntersection.quotientMul
        (I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val)))
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val) x))) :
    (actualMultiplicityCycle (I ⊔ Ideal.span {x}) (cut_ideal_homogeneous I hI x hx) T v hv).degree =
      ∑ P : RetainedMinimalPrime I T, (actualLocalLength I P.val : ℚ) *
        ∑ Q : {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val},
          (actualLocalLength (P.val ⊔ Ideal.span {x}) Q.val.val : ℚ) *
          (RetainedMinimalPrime.toComponent (cut_ideal_homogeneous I hI x hx) v hv Q.val).hilbertDegree := by
  let D := actualMultiplicityCycle (I ⊔ Ideal.span {x}) (cut_ideal_homogeneous I hI x hx) T v hv
  have hrec (Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T) :=
    natural_local_onecut_recurrence I Q.val hI x hx Q.property.1 (hdim Q) (hregular Q)
  calc
    D.degree = ∑ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
        ∑ P : MinimalParentsBelow I Q.val,
          (actualLocalLength I P.val : ℚ) *
            (actualLocalLength (P.val ⊔ Ideal.span {x}) Q.val : ℚ) *
              (D.component Q).hilbertDegree := by
      unfold RetainedPrimeCycle.degree
      apply Finset.sum_congr rfl
      intro Q _
      let : Q.val.IsPrime := Q.property.1.1.1
      change (actualLocalLength (I ⊔ Ideal.span {x}) Q.val : ℚ) * (D.component Q).hilbertDegree = _
      rw [hrec Q, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro P _
      rw [Nat.cast_mul]
    _ = ∑ z : (Σ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
        MinimalParentsBelow I Q.val),
          (actualLocalLength I z.2.val : ℚ) *
            (actualLocalLength (z.2.val ⊔ Ideal.span {x}) z.1.val : ℚ) *
              (D.component z.1).hilbertDegree := by rw [Fintype.sum_sigma]
    _ = ∑ z : (Σ P : RetainedMinimalPrime I T,
        {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val}),
          (actualLocalLength I z.1.val : ℚ) *
            (actualLocalLength (z.1.val ⊔ Ideal.span {x}) z.2.val.val : ℚ) *
              (D.component z.2.val).hilbertDegree := by
      apply Fintype.sum_equiv (parentChildIncidenceEquiv I T x)
      intro z
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [Finset.mul_sum, mul_assoc, D, actualMultiplicityCycle]
theorem actualMultiplicityCycle_parent_budget
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (x : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hx : x.IsHomogeneous d)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (havoid : ∀ P : RetainedMinimalPrime I T, x ∉ P.val)
    (s : ℕ) (hparent : ∀ P : RetainedMinimalPrime I T,
      (actualHP P.val (RetainedMinimalPrime.toComponent hI v hv P).homogeneous).natDegree = s+1)
    (P : RetainedMinimalPrime I T) :
    (∑ Q : {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val},
      (actualLocalLength (P.val ⊔ Ideal.span {x}) Q.val.val : ℚ) *
        (RetainedMinimalPrime.toComponent (cut_ideal_homogeneous I hI x hx) v hv Q.val).hilbertDegree) ≤
      (d : ℚ) * (RetainedMinimalPrime.toComponent hI v hv P).hilbertDegree := by
  let C := actualMultiplicityCycle I hI T v hv
  let Qs := {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val}
  let Q : Qs → Ideal (MvPolynomial σ k) := fun q => q.val.val
  let E : Qs → ProjectiveComponent k σ := fun q =>
    RetainedMinimalPrime.toComponent (cut_ideal_homogeneous I hI x hx) v hv q.val
  have hQmin : ∀ q : Qs, Q q ∈ (Ideal.span {x} ⊔ P.val).minimalPrimes := by
    intro q
    simpa only [sup_comm] using minimal_cut_of_intermediate_parent I P.val q.val.val x
      q.val.property.1 P.property.1.1.2 q.property
  have hQdegree : ∀ q : Qs, (actualHP (Q q) (E q).homogeneous).natDegree = s := by
    intro q
    have hdim := RetainedPrimeCycle.retainedChild_dimension C x havoid s hparent T P
      ⟨Q q, hQmin q, q.val.property.2⟩
    exact actualHP_natDegree_of_prime_dimension (Q q) (E q).homogeneous
      (E q).coordinate (E q).coordinate_not_mem s hdim
  have hinj : Function.Injective Q := by
    intro q r h
    exact Subtype.ext (Subtype.ext h)
  have hb := prime_cut_component_budget P.val (C.component P).homogeneous x hx
    (havoid P) hd s (hparent P) Q hinj (fun q => (E q).homogeneous) hQmin
    (fun q => (E q).coordinate) (fun q => (E q).coordinate_not_mem) hQdegree
  change (∑ q : Qs,
    (actualLocalLength (P.val ⊔ Ideal.span {x}) (Q q) : ℚ) *
      actualMultiplicity (Q q) (E q).homogeneous
        (actualHP (Q q) (E q).homogeneous).natDegree) ≤
    (d : ℚ) * actualMultiplicity P.val (C.component P).homogeneous
      (actualHP P.val (C.component P).homogeneous).natDegree
  simp only [hQdegree, hparent]
  simpa only [sup_comm] using hb
theorem actualMultiplicityCycle_cut_degree_le
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (x : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hx : x.IsHomogeneous d)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (havoid : ∀ P : RetainedMinimalPrime I T, x ∉ P.val)
    (s : ℕ) (hparent : ∀ P : RetainedMinimalPrime I T,
      (actualHP P.val (RetainedMinimalPrime.toComponent hI v hv P).homogeneous).natDegree = s+1)
    (hdim : ∀ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
      ringKrullDim (Localization.AtPrime Q.val ⧸
        I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val))) = 1)
    (hregular : ∀ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
      Function.Injective (W28.LocalIntersection.quotientMul
        (I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val)))
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val) x))) :
    (actualMultiplicityCycle (I ⊔ Ideal.span {x}) (cut_ideal_homogeneous I hI x hx) T v hv).degree ≤
      (d : ℚ) * (actualMultiplicityCycle I hI T v hv).degree := by
  rw [actualMultiplicityCycle_cut_expansion I hI x hx T v hv hdim hregular]
  calc
    _ ≤ ∑ P : RetainedMinimalPrime I T, (actualLocalLength I P.val : ℚ) *
        ((d : ℚ) * (RetainedMinimalPrime.toComponent hI v hv P).hilbertDegree) := by
      apply Finset.sum_le_sum
      intro P _
      exact mul_le_mul_of_nonneg_left
        (actualMultiplicityCycle_parent_budget I hI x d hd hx T v hv havoid s hparent P)
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [RetainedPrimeCycle.degree, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro P _
      dsimp only [actualMultiplicityCycle]
      ring
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.RegularCutHistory
noncomputable section
namespace OAI
namespace PiExponentJets.W22
open scoped BigOperators Classical
local instance ddLocal134x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k] [Fintype σ]
abbrev HomogeneousPolynomialIdeal (k σ : Type u) [Field k] :=
  {I : Ideal (MvPolynomial σ k) // I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)}
noncomputable def zeroHomogeneousIdeal : HomogeneousPolynomialIdeal k σ :=
  ⟨⊥, Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule σ k)⟩
structure RegularPrefixCut
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (S : HomogeneousPolynomialIdeal k σ) where
  polynomial : MvPolynomial σ k
  polynomialDegree : ℕ
  positiveDegree : 0 < polynomialDegree
  homogeneous : polynomial.IsHomogeneous polynomialDegree
  avoidsParent : ∀ P : RetainedMinimalPrime S.val T, polynomial ∉ P.val
  dimensionIndex : ℕ
  parentDegree : ∀ P : RetainedMinimalPrime S.val T,
    (actualHP P.val (RetainedMinimalPrime.toComponent S.property v hv P).homogeneous).natDegree =
      dimensionIndex+1
  localDimension : ∀ Q : RetainedMinimalPrime (S.val ⊔ Ideal.span {polynomial}) T,
    ringKrullDim (Localization.AtPrime Q.val ⧸
      S.val.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val))) = 1
  regularAtChild : ∀ Q : RetainedMinimalPrime (S.val ⊔ Ideal.span {polynomial}) T,
    Function.Injective (W28.LocalIntersection.quotientMul
      (S.val.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val)))
      (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val) polynomial))
namespace RegularPrefixCut
variable {T : Ideal (MvPolynomial σ k)} {v : σ} {hv : MvPolynomial.X v ∉ T}
  {S : HomogeneousPolynomialIdeal k σ}
noncomputable def next (F : RegularPrefixCut T v hv S) : HomogeneousPolynomialIdeal k σ :=
  ⟨S.val ⊔ Ideal.span {F.polynomial}, cut_ideal_homogeneous S.val S.property F.polynomial F.homogeneous⟩
theorem degree_step (F : RegularPrefixCut T v hv S) :
    (actualMultiplicityCycle F.next.val F.next.property T v hv).degree ≤
      (F.polynomialDegree : ℚ) * (actualMultiplicityCycle S.val S.property T v hv).degree :=
  actualMultiplicityCycle_cut_degree_le S.val S.property F.polynomial F.polynomialDegree
    F.positiveDegree F.homogeneous T v hv F.avoidsParent F.dimensionIndex F.parentDegree
    F.localDimension F.regularAtChild
end RegularPrefixCut
inductive ActualRegularCutHistory
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (S₀ : HomogeneousPolynomialIdeal k σ) : HomogeneousPolynomialIdeal k σ → ℕ → Prop
  | nil : ActualRegularCutHistory T v hv S₀ S₀ 1
  | step {S : HomogeneousPolynomialIdeal k σ} {e : ℕ}
      (previous : ActualRegularCutHistory T v hv S₀ S e)
      (F : RegularPrefixCut T v hv S) :
      ActualRegularCutHistory T v hv S₀ F.next (e * F.polynomialDegree)
theorem ActualRegularCutHistory.degree_bound
    {T : Ideal (MvPolynomial σ k)} {v : σ} {hv : MvPolynomial.X v ∉ T}
    {S₀ S : HomogeneousPolynomialIdeal k σ} {e : ℕ}
    (h : ActualRegularCutHistory T v hv S₀ S e) :
    (actualMultiplicityCycle S.val S.property T v hv).degree ≤
      (e : ℚ) * (actualMultiplicityCycle S₀.val S₀.property T v hv).degree := by
  induction h with
  | nil => simp
  | @step S e previous F ih =>
    calc
      _ ≤ (F.polynomialDegree : ℚ) *
          (actualMultiplicityCycle S.val S.property T v hv).degree := F.degree_step
      _ ≤ (F.polynomialDegree : ℚ) * ((e : ℚ) *
          (actualMultiplicityCycle S₀.val S₀.property T v hv).degree) :=
        mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
      _ = _ := by rw [Nat.cast_mul]; ring
theorem actualMultiplicityCycle_zero_degree
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T) :
    (actualMultiplicityCycle (⊥ : Ideal (MvPolynomial σ k))
      (Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule σ k)) T v hv).degree = 1 := by
  let hbot := Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule σ k)
  have hminimal : (⊥ : Ideal (MvPolynomial σ k)) ∈ (⊥ : Ideal (MvPolynomial σ k)).minimalPrimes :=
    ⟨⟨inferInstance, le_rfl⟩, fun _ _ _ => bot_le⟩
  let B : RetainedMinimalPrime (⊥ : Ideal (MvPolynomial σ k)) T := ⟨⊥, hminimal, bot_le⟩
  have hevery (P : RetainedMinimalPrime (⊥ : Ideal (MvPolynomial σ k)) T) : P = B := by
    apply Subtype.ext
    exact le_antisymm (P.property.1.2 ⟨inferInstance, le_rfl⟩ bot_le) bot_le
  have hlength : actualLocalLength (⊥ : Ideal (MvPolynomial σ k)) ⊥ = 1 := by
    unfold actualLocalLength
    rw [localized_prime_factor_length_one]
    exact ENat.toNat_natCast 1
  let degrees : Fin ([] : List (MvPolynomial σ k)).length → ℕ := fun i => Fin.elim0 i
  have hhom : ∀ i : Fin ([] : List (MvPolynomial σ k)).length,
      ([] : List (MvPolynomial σ k))[i].IsHomogeneous (degrees i) := fun i => Fin.elim0 i
  have hreg := RingTheory.Sequence.IsRegular.nil (MvPolynomial σ k) (MvPolynomial σ k)
  have hlen : ([] : List (MvPolynomial σ k)).length < Fintype.card σ :=
    Fintype.card_pos_iff.mpr ⟨v⟩
  have hnilhom : (Ideal.ofList ([] : List (MvPolynomial σ k))).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) := by simpa only [Ideal.ofList_nil] using hbot
  have hdegree : actualMultiplicity (⊥ : Ideal (MvPolynomial σ k)) hbot
      (actualHP ⊥ hbot).natDegree = 1 := by
    simpa only [Ideal.ofList_nil, List.length_nil, Finset.range_zero, Finset.prod_empty,
      Nat.cast_one] using actualMultiplicity_regular_sequence [] degrees hhom hreg hlen hnilhom
  unfold RetainedPrimeCycle.degree
  change (∑ P : RetainedMinimalPrime (⊥ : Ideal (MvPolynomial σ k)) T,
    (actualLocalLength (⊥ : Ideal (MvPolynomial σ k)) P.val : ℚ) *
      (RetainedMinimalPrime.toComponent hbot v hv P).hilbertDegree) = 1
  rw [Finset.sum_eq_single B]
  · change (actualLocalLength (⊥ : Ideal (MvPolynomial σ k)) ⊥ : ℚ) *
      actualMultiplicity (⊥ : Ideal (MvPolynomial σ k)) hbot (actualHP ⊥ hbot).natDegree = 1
    rw [hlength, Nat.cast_one, hdegree, one_mul]
  · intro P _ hne
    exact False.elim (hne (hevery P))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ B))
theorem ActualRegularCutHistory.local_length_bound
    {T : Ideal (MvPolynomial σ k)} {v : σ} {hv : MvPolynomial.X v ∉ T}
    {S : HomogeneousPolynomialIdeal k σ} {e : ℕ}
    (h : ActualRegularCutHistory T v hv (zeroHomogeneousIdeal (k := k) (σ := σ)) S e)
    (Q : RetainedMinimalPrime S.val T) :
    Module.length (Localization.AtPrime Q.val)
      (Localization.AtPrime Q.val ⧸ S.val.map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val))) ≤ (e : ℕ∞) := by
  let C := actualMultiplicityCycle S.val S.property T v hv
  have hc := C.coefficientAt_le_degree (RetainedMinimalPrime.toComponent S.property v hv Q)
  rw [actualMultiplicityCycle_coefficient S.val S.property T v hv Q] at hc
  have hd := h.degree_bound
  dsimp only [zeroHomogeneousIdeal] at hd
  rw [actualMultiplicityCycle_zero_degree T v hv, mul_one] at hd
  have hn : actualLocalLength S.val Q.val ≤ e := by exact_mod_cast hc.trans hd
  rw [actualLocalLength_spec S.val Q.val S.property Q.property.1]
  exact_mod_cast hn
end PiExponentJets.W22
end OAI
end

-- DistinctDistances.Bridges.ProjectiveEnvelope
noncomputable section
namespace DistinctDistances.Bridges
open scoped BigOperators
noncomputable section
def homogeneousEquations {n : ℕ} (T : Set (ProjectivePoint n)) (D : ℕ) : Set (Poly n) :=
  {f | f.IsHomogeneous D ∧ ∀ v ∈ ProjectiveVariety.nonzeroRepresentatives T,
    MvPolynomial.eval v f = 0}
theorem homogeneous_eval_smul {n D : ℕ} (f : Poly n) (hf : f.IsHomogeneous D)
    (c : ℂ) (v : Point n) :
    MvPolynomial.eval (c • v) f = c ^ D * MvPolynomial.eval v f := by
  classical
  simp only [MvPolynomial.eval_eq, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← hf.degree_eq_sum_deg_support hs]
  ring
theorem homogeneous_eval_zero_mk_iff {n D : ℕ} (f : Poly n) (hf : f.IsHomogeneous D)
    (v : Point n) (hv : v ≠ 0) :
    MvPolynomial.eval (Projectivization.mk ℂ v hv).rep f = 0 ↔
      MvPolynomial.eval v f = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change (a : ℂ) • v = (Projectivization.mk ℂ v hv).rep at ha
  rw [← ha, homogeneous_eval_smul f hf]
  simp only [mul_eq_zero, pow_ne_zero D (Units.ne_zero a), false_or]
theorem projective_envelope (n : ℕ) (T : Set (ProjectivePoint n)) (D : ℕ) :
    ∃ V : ProjectiveVariety n,
      V.points = {p | ∀ f ∈ homogeneousEquations T D, MvPolynomial.eval p.rep f = 0} ∧
      (∀ f : Poly n, f.IsHomogeneous D →
        (f ∈ V.ideal ↔ ∀ v ∈ ProjectiveVariety.nonzeroRepresentatives T,
          MvPolynomial.eval v f = 0)) ∧
      ∀ W : ProjectiveVariety n, W.ideal ∈ V.ideal.minimalPrimes →
        W.ideal ∈ (Ideal.span (homogeneousEquations T D)).minimalPrimes := by
  classical
  let E := homogeneousEquations T D
  let S : Set (ProjectivePoint n) := {p | ∀ f ∈ E, MvPolynomial.eval p.rep f = 0}
  let V := ProjectiveVariety.closure S
  have hE (f : Poly n) (hf : f ∈ E) : f ∈ V.ideal := by
    intro v hv
    obtain ⟨hv, hvS⟩ := hv
    exact (homogeneous_eval_zero_mk_iff f hf.1 v hv).mp (hvS f hf)
  have hpoints : V.points = S := by
    apply le_antisymm
    · intro p hp f hf
      exact hp p.rep p.rep_nonzero (Projectivization.mk_rep p) f (hE f hf)
    · exact ProjectiveVariety.subset_closure S
  have hT : T ⊆ S := by
    intro p hp f hf
    apply hf.2 p.rep
    exact ⟨p.rep_nonzero, by simpa only [Projectivization.mk_rep] using hp⟩
  refine ⟨V, hpoints, ?_, ?_⟩
  · intro f hf
    constructor
    · intro hfV v hv
      obtain ⟨hv, hvT⟩ := hv
      exact (ProjectiveVariety.subset_closure S (hT hvT)) v hv rfl f hfV
    · intro hzero
      exact hE f ⟨hf, hzero⟩
  · intro W hW
    let I := Ideal.span E
    have hIV : I ≤ V.ideal := Ideal.span_le.mpr hE
    have hIW : I ≤ W.ideal := hIV.trans hW.le
    let : W.ideal.IsPrime := hW.isPrime
    obtain ⟨P, hP, hPW⟩ := Ideal.exists_minimalPrimes_le hIW
    let : P.IsPrime := hP.isPrime
    obtain ⟨i, hi⟩ : ∃ i : Fin n, MvPolynomial.X i ∉ W.ideal := by
      by_contra h
      push Not at h
      have hone : (1 : Poly n) ∈ W.ideal :=
        W.isSaturated 1 (fun i => ⟨1, by simpa only [pow_one, mul_one] using h i⟩)
      exact hW.isPrime.one_notMem hone
    have hVP : V.ideal ≤ P := by
      intro f hf
      have hxf : MvPolynomial.X i * f ∈ P := by
        rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
        intro x hx
        by_cases hxzero : x = 0
        · subst x
          simp
        · have hxS : Projectivization.mk ℂ x hxzero ∈ S := by
            intro g hg
            apply (homogeneous_eval_zero_mk_iff g hg.1 x hxzero).mpr
            exact hx g (hP.le (Ideal.subset_span hg))
          have hfx := (ProjectiveVariety.subset_closure S hxS) x hxzero rfl f hf
          simp only [map_mul, MvPolynomial.aeval_X, hfx, mul_zero]
      exact (hP.isPrime.mem_or_mem hxf).resolve_left (fun hxi => hi (hPW hxi))
    have he : P = W.ideal := le_antisymm hPW (hW.2 ⟨hP.isPrime, hVP⟩ hPW)
    simpa only [he] using hP
end
end DistinctDistances.Bridges
end

-- DistinctDistances.Foundations.GradedEvaluation
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace GenericFiber
section Graded
variable {σ R : Type*} [CommRing R] [Algebra ℂ R]
theorem aeval_monomial_graded (w : σ → ℕ) (a : σ → R) (d : σ →₀ ℕ) (c : ℂ) :
    MvPolynomial.aeval (fun s => (Polynomial.X ^ w s * Polynomial.C (a s) : Polynomial R))
        (MvPolynomial.monomial d c) =
      Polynomial.C (MvPolynomial.aeval a (MvPolynomial.monomial d c)) *
        Polynomial.X ^ (Finsupp.weight w d) := by
  classical
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.weight_apply,
    Polynomial.algebraMap_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul, map_mul, map_prod, map_pow]
  have hexp : (∑ s ∈ d.support, w s * d s) = ∑ s ∈ d.support, d s * w s :=
    Finset.sum_congr rfl (fun s _ => Nat.mul_comm _ _)
  rw [hexp]
  ring
theorem coeff_aeval_graded (w : σ → ℕ) (a : σ → R) (Φ : MvPolynomial σ ℂ) (D : ℕ) :
    (MvPolynomial.aeval (fun s => (Polynomial.X ^ w s * Polynomial.C (a s) : Polynomial R))
        Φ).coeff D =
      MvPolynomial.aeval a (MvPolynomial.weightedHomogeneousComponent w D Φ) := by
  classical
  conv_lhs => rw [Φ.as_sum]
  rw [MvPolynomial.weightedHomogeneousComponent_apply, map_sum, map_sum,
    Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [aeval_monomial_graded, Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight w d = D
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]
theorem aeval_graded_of_isWeightedHomogeneous {w : σ → ℕ} {Φ : MvPolynomial σ ℂ} {D : ℕ}
    (hΦ : Φ.IsWeightedHomogeneous w D) (a : σ → R) :
    MvPolynomial.aeval (fun s => (Polynomial.X ^ w s * Polynomial.C (a s) : Polynomial R)) Φ =
      Polynomial.C (MvPolynomial.aeval a Φ) * Polynomial.X ^ D := by
  ext k
  rw [coeff_aeval_graded, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k = D
  · subst hk
    rw [if_pos rfl, hΦ.weightedHomogeneousComponent_same]
  · rw [if_neg hk, hΦ.weightedHomogeneousComponent_ne k hk, map_zero]
theorem eval_aeval_polynomial (v : σ → Polynomial R) (c : R) (Φ : MvPolynomial σ ℂ) :
    (MvPolynomial.aeval v Φ).eval c = MvPolynomial.aeval (fun s => (v s).eval c) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C r =>
      simp only [MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Polynomial.eval_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X]
theorem aeval_scale_of_isWeightedHomogeneous {w : σ → ℕ} {Φ : MvPolynomial σ ℂ} {D : ℕ}
    (hΦ : Φ.IsWeightedHomogeneous w D) (b : σ → R) (c : R) :
    MvPolynomial.aeval (fun s => c ^ w s * b s) Φ = c ^ D * MvPolynomial.aeval b Φ := by
  have h := congrArg (Polynomial.eval c) (aeval_graded_of_isWeightedHomogeneous (R := R) hΦ b)
  rw [eval_aeval_polynomial] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at h
  rw [h, mul_comm]
end Graded
end GenericFiber
end
end DistinctDistances
end

-- DistinctDistances.TrackE.ProjectedMass
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators
noncomputable section
theorem projective_degree_nonneg {d : ℕ} (V : ProjectiveVariety d) : 0 ≤ V.degree := by
  exact OAI.PiExponentJets.W22.actualMultiplicity_nonneg V.ideal V.isHomogeneous
    V.dimension le_rfl
theorem projective_family_degree_mono {d : ℕ} (F G : ProjectiveFamily.Family d)
    (hFG : F ⊆ G) : ProjectiveFamily.degree F ≤ ProjectiveFamily.degree G := by
  apply Finset.sum_le_sum_of_subset_of_nonneg hFG
  intro V _ _
  exact projective_degree_nonneg V
theorem eventually_exponential_gap (s : ℕ → ℝ) (hs : Tendsto s atTop atTop)
    (C ε η : ℝ) (hC : 0 < C) (hgap : ε < η) :
    ∀ᶠ n in atTop, C * Real.exp (-η * s n) < Real.exp (-ε * s n) := by
  have hpos : 0 < η - ε := by linarith
  filter_upwards [hs.eventually_ge_atTop ((Real.log C + 1) / (η - ε))] with n hn
  have hbound : Real.log C + 1 ≤ (η - ε) * s n := by
    have h := (div_le_iff₀ hpos).mp hn
    nlinarith
  rw [← Real.exp_log hC, ← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  nlinarith
theorem uniform_small_mass_of_degree_gap (ι : ℕ → Type*)
    (mass total degree : (n : ℕ) → ι n → ℝ) (a s : ℕ → ℝ) (C ε η : ℝ)
    (hs : Tendsto s atTop atTop) (hC : 0 < C) (hgap : ε < η)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hmass : ∀ n i, 0 ≤ mass n i) (htotal : ∀ n i, 0 ≤ total n i)
    (hlower : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n in atTop, ∀ i : ι n,
      ρ * total n i ≤ mass n i → a n * Real.exp (-ε * s n) ≤ degree n i)
    (hupper : ∀ᶠ n in atTop, ∀ i : ι n,
      degree n i ≤ C * a n * Real.exp (-η * s n)) :
    Framework.UniformLittleO ι mass total := by
  intro ρ hρ
  filter_upwards [hlower ρ hρ, hupper, ha,
    eventually_exponential_gap s hs C ε η hC hgap] with n hlow hu han hstrict
  intro i
  rw [abs_of_nonneg (hmass n i), abs_of_nonneg (htotal n i)]
  have hsmall : mass n i < ρ * total n i := by
    by_contra! hlarge
    have hl := hlow i hlarge
    have hh : degree n i ≤ a n * (C * Real.exp (-η * s n)) := by
      calc
        _ ≤ C * a n * Real.exp (-η * s n) := hu i
        _ = _ := by ring
    have hexp := mul_lt_mul_of_pos_left hstrict han
    exact not_le_of_gt hexp (hl.trans hh)
  exact hsmall.le
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.TestDegreeRounding
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology
theorem rounded_test_degrees (C : ℕ) (T₀ T₁ : ℝ) (h₀ : 1 ≤ T₀) (h₁ : 2 ≤ T₁)
    (hgap : 4 * (C : ℝ) * T₀ ≤ T₁) :
    1 ≤ ⌈T₀⌉₊ ∧ C * ⌈T₀⌉₊ ≤ ⌊T₁⌋₊ ∧
      (⌈T₀⌉₊ : ℝ) / (⌊T₁⌋₊ : ℝ) ≤ 4 * (T₀ / T₁) := by
  have hL : (⌈T₀⌉₊ : ℝ) ≤ 2 * T₀ := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ T₀ by linarith)
    linarith
  have hD : T₁ / 2 ≤ (⌊T₁⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one T₁
    linarith
  have hT₁ : 0 < T₁ := by linarith
  have hDpos : 0 < (⌊T₁⌋₊ : ℝ) := by linarith
  refine ⟨Nat.one_le_ceil_iff.mpr (by linarith), ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg C : (0 : ℝ) ≤ C)
    have hbound : (C : ℝ) * (⌈T₀⌉₊ : ℝ) ≤ (⌊T₁⌋₊ : ℝ) := by nlinarith
    exact_mod_cast hbound
  · apply (div_le_iff₀ hDpos).mpr
    have hmul := mul_le_mul_of_nonneg_left hD
      (show 0 ≤ 4 * (T₀ / T₁) by positivity)
    have heq : 4 * (T₀ / T₁) * (T₁ / 2) = 2 * T₀ := by
      field_simp
      <;> ring
    rw [heq] at hmul
    exact hL.trans hmul
theorem eventually_rounded_test_degrees (C : ℕ) (s T₀ T₁ : ℕ → ℝ) (η : ℝ)
    (hs : Tendsto s atTop atTop) (hη : 0 < η)
    (h₀ : ∀ᶠ i in atTop, 1 ≤ T₀ i)
    (hratio : ∀ i, T₁ i = T₀ i * Real.exp (η * s i)) :
    ∀ᶠ i in atTop,
      1 ≤ ⌈T₀ i⌉₊ ∧ C * ⌈T₀ i⌉₊ ≤ ⌊T₁ i⌋₊ ∧
        (⌈T₀ i⌉₊ : ℝ) / (⌊T₁ i⌋₊ : ℝ) ≤ 4 * Real.exp (-η * s i) := by
  have hgrowth : ∀ᶠ i in atTop, 4 * (C : ℝ) + 2 < Real.exp (η * s i) := by
    filter_upwards [eventually_exponential_gap s hs (4 * (C : ℝ) + 2) 0 η
      (by positivity) hη] with i hi
    have hi' : (4 * (C : ℝ) + 2) * Real.exp (-η * s i) < 1 := by
      simpa using hi
    have hcancel : Real.exp (-η * s i) * Real.exp (η * s i) = 1 := by
      rw [← Real.exp_add, show -η * s i + η * s i = 0 by ring, Real.exp_zero]
    have hm := mul_lt_mul_of_pos_right hi' (Real.exp_pos (η * s i))
    simpa only [mul_assoc, hcancel, mul_one, one_mul] using hm
  filter_upwards [h₀, hgrowth] with i hi hg
  have hT₀ : 0 < T₀ i := by linarith
  have he : 2 ≤ Real.exp (η * s i) := by
    have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    linarith
  have hT₁ : 2 ≤ T₁ i := by
    rw [hratio i]
    have hm := mul_le_mul hi he (by norm_num : (0 : ℝ) ≤ 2) hT₀.le
    simpa using hm
  have hgap : 4 * (C : ℝ) * T₀ i ≤ T₁ i := by
    rw [hratio i]
    have hm := mul_le_mul_of_nonneg_right
      (show 4 * (C : ℝ) ≤ Real.exp (η * s i) by linarith) hT₀.le
    simpa only [mul_comm] using hm
  obtain ⟨hL, hthreshold, hrounded⟩ := rounded_test_degrees C (T₀ i) (T₁ i) hi hT₁ hgap
  refine ⟨hL, hthreshold, hrounded.trans_eq ?_⟩
  have hinv : T₀ i / T₁ i = Real.exp (-η * s i) := by
    rw [hratio i, show -η * s i = -(η * s i) by ring, Real.exp_neg]
    field_simp
  rw [hinv]
end DistinctDistances.SparseCones
end
