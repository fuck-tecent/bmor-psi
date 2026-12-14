import Mathlib
import Conjectures.Erdos.P1083.Part036
import Conjectures.Erdos.P1083.Part038

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackB.BridgesBAux
noncomputable section
namespace DistinctDistances.TrackB
namespace BridgesB
noncomputable section
open scoped BigOperators
local instance ddLocal847x6z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem exists_homogeneous_generators {n : ℕ} (I : Ideal (Poly n))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ)) :
    ∃ (τ : Type) (_ : Fintype τ) (f : τ → Poly n) (δ : τ → ℕ),
      (∀ i, f i ∈ I) ∧ (∀ i, (f i).IsHomogeneous (δ i)) ∧ I ≤ Ideal.span (Set.range f) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  let τ := Σ g : s, Fin (g.1.totalDegree + 1)
  refine ⟨τ, inferInstance, fun i => MvPolynomial.homogeneousComponent i.2 i.1.1,
    fun i => i.2, ?_, ?_, ?_⟩
  · intro i
    have hg : i.1.1 ∈ I := by
      rw [← hs]
      exact Submodule.subset_span i.1.2
    exact MvPolynomial.homogeneousComponent_mem_of_mem hI hg _
  · intro i
    exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
  · rw [← hs]
    apply Submodule.span_le.mpr
    intro g hg
    rw [← MvPolynomial.sum_homogeneousComponent g]
    apply Ideal.sum_mem
    intro d hd
    apply Ideal.subset_span
    exact ⟨⟨⟨g, hg⟩, ⟨d, Finset.mem_range.mp hd⟩⟩, rfl⟩
theorem homogeneousComponent_mul_of_isHomogeneous {n : ℕ} {q : Poly n} {δ D : ℕ}
    (hq : q.IsHomogeneous δ) (hδ : δ ≤ D) (c : Poly n) :
    MvPolynomial.homogeneousComponent D (c * q) =
      MvPolynomial.homogeneousComponent (D - δ) c * q := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent c]
  rw [Finset.sum_mul, map_sum]
  have hterm : ∀ k, MvPolynomial.homogeneousComponent D
      (MvPolynomial.homogeneousComponent k c * q) =
      if k + δ = D then MvPolynomial.homogeneousComponent k c * q else 0 := by
    intro k
    have hmem : MvPolynomial.homogeneousComponent k c * q ∈
        MvPolynomial.homogeneousSubmodule (Fin n) ℂ (k + δ) :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        ((MvPolynomial.homogeneousComponent_isHomogeneous k c).mul hq)
    rw [MvPolynomial.homogeneousComponent_of_mem hmem]
    by_cases h : k + δ = D
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun h' => h h'.symm), if_neg h]
  simp only [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  by_cases hmem : D - δ ∈ Finset.range (c.totalDegree + 1)
  · rw [Finset.sum_eq_single (D - δ)]
    · intro k hk hne
      exact absurd (by have := (Finset.mem_filter.mp hk).2; omega) hne
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hmem, by omega⟩) hnot
  · rw [Finset.sum_eq_zero]
    · have hz : MvPolynomial.homogeneousComponent (D - δ) c = 0 := by
        apply MvPolynomial.homogeneousComponent_eq_zero
        rw [Finset.mem_range] at hmem
        omega
      rw [hz, zero_mul]
    · intro k hk
      exfalso
      have h1 := (Finset.mem_filter.mp hk).2
      have h2 := (Finset.mem_filter.mp hk).1
      apply hmem
      rwa [show D - δ = k by omega]
def segreSlice {N1 N2 : ℕ} (x : Point N2) : Poly (N1 * N2) →ₐ[ℂ] Poly N1 :=
  MvPolynomial.aeval (fun k => MvPolynomial.C (x (finProdFinEquiv.symm k).2) *
    MvPolynomial.X (finProdFinEquiv.symm k).1)
theorem eval_segreSlice {N1 N2 : ℕ} (x : Point N2) (b : Point N1) (f : Poly (N1 * N2)) :
    MvPolynomial.aeval b (segreSlice x f) = MvPolynomial.aeval (segreVector b x) f := by
  rw [segreSlice, GenericFiber.eval_aeval]
  refine congrArg (fun φ => MvPolynomial.aeval φ f) ?_
  funext k
  simp [segreVector, mul_comm]
theorem segreSlice_isHomogeneous {N1 N2 : ℕ} (x : Point N2) {f : Poly (N1 * N2)} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : (segreSlice (N1 := N1) x f).IsHomogeneous δ := by
  have h := hf.aeval (fun k => (MvPolynomial.C (x (finProdFinEquiv.symm k).2) *
    MvPolynomial.X (finProdFinEquiv.symm k).1 : Poly N1))
    (fun k => MvPolynomial.isHomogeneous_C_mul_X _ _)
  simpa [segreSlice] using h
def segreSym {N1 N2 : ℕ} : Poly (N1 * N2) →ₐ[ℂ] MvPolynomial (Fin N1) (Poly N2) :=
  MvPolynomial.aeval (fun k => MvPolynomial.C (MvPolynomial.X (finProdFinEquiv.symm k).2) *
    MvPolynomial.X (finProdFinEquiv.symm k).1)
theorem map_segreSym {N1 N2 : ℕ} (x : Point N2) (f : Poly (N1 * N2)) :
    MvPolynomial.map (MvPolynomial.aeval x).toRingHom (segreSym (N1 := N1) f) =
      segreSlice x f := by
  have hhom : (MvPolynomial.mapAlgHom (MvPolynomial.aeval x)).comp (segreSym (N1 := N1)) =
      segreSlice x := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [segreSym, segreSlice]
  exact congrArg (fun F : Poly (N1 * N2) →ₐ[ℂ] Poly N1 => F f) hhom
theorem map_lift {N1 N2 : ℕ} (x : Point N2) (c : Poly N1) :
    MvPolynomial.map (MvPolynomial.aeval x).toRingHom
      (MvPolynomial.map (algebraMap ℂ (Poly N2)) c) = c := by
  rw [MvPolynomial.map_map]
  have : ((MvPolynomial.aeval x).toRingHom.comp (algebraMap ℂ (Poly N2))) = RingHom.id ℂ := by
    ext r
    simp
  rw [this, MvPolynomial.map_id]
def degFinset (N1 D : ℕ) : Finset (Fin N1 →₀ ℕ) :=
  ((Finset.univ : Finset (Fin N1 → Fin (D + 1))).image
    (fun f => Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ)))).filter
      (fun α => α.degree = D)
theorem le_degree_of {N1 : ℕ} (α : Fin N1 →₀ ℕ) (i : Fin N1) : α i ≤ α.degree := by
  classical
  by_cases hi : i ∈ α.support
  · exact Finset.single_le_sum (f := fun j => α j) (fun j _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _
theorem mem_degFinset {N1 D : ℕ} {α : Fin N1 →₀ ℕ} : α ∈ degFinset N1 D ↔ α.degree = D := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨fun i => ⟨α i, Nat.lt_succ_of_le (h ▸ le_degree_of α i)⟩, Finset.mem_univ _, ?_⟩, h⟩
    ext i
    simp
theorem degree_eq_sum_univ {N1 : ℕ} (α : Fin N1 →₀ ℕ) : α.degree = ∑ i, α i := by
  classical
  change ∑ i ∈ α.support, α i = _
  exact Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
theorem eval_homogeneous_sum {N1 D : ℕ} (P : Poly N1) (hP : P.IsHomogeneous D) (b : Point N1) :
    ∑ β : degFinset N1 D, P.coeff β.1 * ∏ k ∈ β.1.support, b k ^ β.1 k =
      MvPolynomial.aeval b P := by
  classical
  have hae : MvPolynomial.eval b P = MvPolynomial.aeval b P := by
    rw [← MvPolynomial.coe_aeval_eq_eval]
    rfl
  rw [← hae, MvPolynomial.eval_eq,
    Finset.sum_coe_sort (degFinset N1 D) (fun β => P.coeff β * ∏ k ∈ β.support, b k ^ β k)]
  symm
  apply Finset.sum_subset
  · intro d hd
    apply mem_degFinset.mpr
    have h := hP (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.degree_eq_weight_one]
    exact h
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
theorem segre_projection_closed {N1 N2 : ℕ} (K : ProjectiveVariety (N1 * N2))
    (x0 : ProjectivePoint N2)
    (hx0 : x0 ∈ (ProjectiveVariety.closure
      {x : ProjectivePoint N2 | ∃ b : ProjectivePoint N1, segrePoint b x ∈ K.points}).points) :
    ∃ b : ProjectivePoint N1, segrePoint b x0 ∈ K.points := by
  classical
  by_contra hno
  obtain ⟨τ, _, fg, δ, hfgK, hfgH, hspan⟩ := exists_homogeneous_generators K.ideal K.isHomogeneous
  let J : Ideal (Poly N1) := Ideal.span (Set.range (fun i => segreSlice x0.rep (fg i)))
  have hvanK : ∀ b : Point N1, (∀ i, MvPolynomial.aeval b (segreSlice x0.rep (fg i)) = 0) →
      ∀ f ∈ K.ideal, MvPolynomial.aeval (segreVector b x0.rep) f = 0 := by
    intro b hb f hf
    have hle : Ideal.span (Set.range fg) ≤
        RingHom.ker (MvPolynomial.aeval (segreVector b x0.rep) : Poly (N1 * N2) →ₐ[ℂ] ℂ) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, ← eval_segreSlice]
      exact hb i
    exact hle (hspan hf)
  have hzero : ∀ b ∈ MvPolynomial.zeroLocus ℂ J, b = 0 := by
    intro b hb
    by_contra hb0
    apply hno
    refine ⟨Projectivization.mk ℂ b hb0, ?_⟩
    have hseg : segrePoint (Projectivization.mk ℂ b hb0) x0 =
        Projectivization.mk ℂ (segreVector b x0.rep)
          (segreVector_ne_zero _ _ hb0 x0.rep_nonzero) := by
      conv_lhs => rw [← Projectivization.mk_rep x0]
      rw [segrePoint_mk]
    rw [hseg, ProjectiveVariety.mem_points_mk_iff]
    intro f hf
    exact hvanK b (fun i => hb _ (Ideal.subset_span ⟨i, rfl⟩)) f hf
  have hXrad : ∀ i : Fin N1, ∃ r : ℕ, (MvPolynomial.X i : Poly N1) ^ r ∈ J := by
    intro i
    have hmem : (MvPolynomial.X i : Poly N1) ∈ J.radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
        MvPolynomial.mem_vanishingIdeal_iff]
      intro b hb
      rw [hzero b hb]
      simp
    exact Ideal.mem_radical_iff.mp hmem
  choose rr hrr using hXrad
  let Nm : ℕ := (∑ i, rr i) + 1
  have hXNm : ∀ i, (MvPolynomial.X i : Poly N1) ^ Nm ∈ J := by
    intro i
    have hle : rr i ≤ Nm := by
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (rr j)) (Finset.mem_univ i)
      omega
    rw [show Nm = rr i + (Nm - rr i) by omega, pow_add]
    exact J.mul_mem_right _ (hrr i)
  let D : ℕ := N1 * Nm + (∑ i, δ i) + 1
  have hδD : ∀ i, δ i ≤ D := by
    intro i
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (δ j)) (Finset.mem_univ i)
    omega
  have hmono : ∀ α : Fin N1 →₀ ℕ, α.degree = D → MvPolynomial.monomial α (1 : ℂ) ∈ J := by
    intro α hα
    obtain ⟨i, hi⟩ : ∃ i, Nm ≤ α i := by
      by_contra hh
      push_neg at hh
      have h1 : α.degree ≤ N1 * (Nm - 1) := by
        rw [degree_eq_sum_univ]
        calc ∑ i, α i ≤ ∑ _i : Fin N1, (Nm - 1) :=
              Finset.sum_le_sum (fun i _ => by have := hh i; omega)
          _ = N1 * (Nm - 1) := by simp
      have h2 : N1 * (Nm - 1) ≤ N1 * Nm := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    have hsplit : MvPolynomial.monomial α (1 : ℂ) =
        (MvPolynomial.X i) ^ Nm * MvPolynomial.monomial (α - Finsupp.single i Nm) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
      congr 1
      rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hi)]
    rw [hsplit]
    exact J.mul_mem_right _ (hXNm i)
  have hcert : ∀ α : degFinset N1 D, ∃ c : τ → Poly N1,
      (∀ i, (c i).IsHomogeneous (D - δ i)) ∧
      MvPolynomial.monomial α.1 (1 : ℂ) = ∑ i, c i * segreSlice x0.rep (fg i) := by
    intro α
    have hmem := hmono α.1 (mem_degFinset.mp α.2)
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
    refine ⟨fun i => MvPolynomial.homogeneousComponent (D - δ i) (c i),
      fun i => MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
    have h1 : MvPolynomial.homogeneousComponent D (MvPolynomial.monomial α.1 (1 : ℂ)) =
        MvPolynomial.monomial α.1 1 := by
      have hm : MvPolynomial.monomial α.1 (1 : ℂ) ∈ MvPolynomial.homogeneousSubmodule (Fin N1) ℂ D :=
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (MvPolynomial.isHomogeneous_monomial _ (mem_degFinset.mp α.2))
      rw [MvPolynomial.homogeneousComponent_of_mem hm, if_pos rfl]
    rw [← h1, ← hc, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact homogeneousComponent_mul_of_isHomogeneous
      (segreSlice_isHomogeneous x0.rep (hfgH i)) (hδD i) (c i)
  choose c hcH hcEq using hcert
  let Psym : degFinset N1 D → MvPolynomial (Fin N1) (Poly N2) := fun α =>
    ∑ i, MvPolynomial.map (algebraMap ℂ (Poly N2)) (c α i) * segreSym (fg i)
  let M : Matrix (degFinset N1 D) (degFinset N1 D) (Poly N2) := fun α β => (Psym α).coeff β.1
  have hspec : ∀ (x : Point N2) (α β : degFinset N1 D),
      MvPolynomial.aeval x (M α β) = (∑ i, c α i * segreSlice x (fg i)).coeff β.1 := by
    intro x α β
    have hmap : MvPolynomial.map (MvPolynomial.aeval x).toRingHom (Psym α) =
        ∑ i, c α i * segreSlice x (fg i) := by
      simp only [Psym, map_sum, map_mul, map_lift, map_segreSym]
    rw [← hmap, MvPolynomial.coeff_map]
    rfl
  have hdetx : ∀ x : Point N2, MvPolynomial.aeval x M.det =
      (Matrix.of fun α β : degFinset N1 D =>
        (∑ i, c α i * segreSlice x (fg i)).coeff β.1).det := by
    intro x
    rw [AlgHom.map_det]
    congr 1
    ext α β
    exact hspec x α β
  have hGvan : M.det ∈ (ProjectiveVariety.closure
      {x : ProjectivePoint N2 | ∃ b : ProjectivePoint N1, segrePoint b x ∈ K.points}).ideal := by
    change M.det ∈ MvPolynomial.vanishingIdeal ℂ (ProjectiveVariety.nonzeroRepresentatives _)
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro v ⟨hv, b', hb'⟩
    have hseg : segrePoint b' (Projectivization.mk ℂ v hv) =
        Projectivization.mk ℂ (segreVector b'.rep v)
          (segreVector_ne_zero _ _ b'.rep_nonzero hv) := by
      conv_lhs => rw [← Projectivization.mk_rep b']
      rw [segrePoint_mk]
    rw [hseg] at hb'
    have hK : ∀ f ∈ K.ideal, MvPolynomial.aeval (segreVector b'.rep v) f = 0 :=
      fun f hf => hb' _ _ rfl f hf
    rw [hdetx, ← Matrix.exists_mulVec_eq_zero_iff]
    obtain ⟨k0, hk0⟩ : ∃ k0, b'.rep k0 ≠ 0 := by
      by_contra hh
      push_neg at hh
      exact b'.rep_nonzero (funext hh)
    refine ⟨fun β => ∏ k ∈ β.1.support, b'.rep k ^ β.1 k, ?_, ?_⟩
    · intro h0
      have hβ0 : Finsupp.single k0 D ∈ degFinset N1 D := by
        apply mem_degFinset.mpr
        simp
      have := congrFun h0 ⟨Finsupp.single k0 D, hβ0⟩
      have hD0 : D ≠ 0 := by omega
      simp [Finsupp.support_single_ne_zero _ hD0] at this
      exact hk0 this
    · funext α
      show ∑ β : degFinset N1 D, (∑ i, c α i * segreSlice v (fg i)).coeff β.1 *
        ∏ k ∈ β.1.support, b'.rep k ^ β.1 k = 0
      have hPhom : (∑ i, c α i * segreSlice v (fg i)).IsHomogeneous D := by
        apply MvPolynomial.IsHomogeneous.sum
        intro i _
        have := (hcH α i).mul (segreSlice_isHomogeneous v (hfgH i))
        rwa [Nat.sub_add_cancel (hδD i)] at this
      rw [eval_homogeneous_sum _ hPhom, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_mul, eval_segreSlice, hK _ (hfgK i), mul_zero]
  have hG1 : MvPolynomial.aeval x0.rep M.det = 1 := by
    rw [hdetx]
    have hone : (Matrix.of fun α β : degFinset N1 D =>
        (∑ i, c α i * segreSlice x0.rep (fg i)).coeff β.1) = 1 := by
      ext α β
      rw [Matrix.of_apply, ← hcEq α, MvPolynomial.coeff_monomial, Matrix.one_apply]
      by_cases h : α = β
      · subst h
        simp
      · rw [if_neg (fun h' => h (Subtype.ext h')), if_neg h]
    rw [hone, Matrix.det_one]
  have := hx0 x0.rep x0.rep_nonzero (Projectivization.mk_rep _) _ hGvan
  rw [hG1] at this
  exact one_ne_zero this
open MvPolynomial in
theorem aeval_smul_of_isHomogeneous {n D : ℕ} {f : Poly n} (hf : f.IsHomogeneous D) (c : ℂ)
    (x : Point n) : aeval (c • x) f = c ^ D * aeval x f := by
  have h := GenericFiber.aeval_scale_of_isWeightedHomogeneous (R := ℂ) (w := 1) hf x c
  have hfun : (fun s => c ^ (1 : Fin n → ℕ) s * x s) = c • x := by
    funext s
    simp
  rw [hfun] at h
  exact h
open MvPolynomial in
theorem exists_scalar_eval_ne_zero {m : ℕ} (h : Poly m) (v : Point m) (d : ℕ)
    (hd : aeval v (homogeneousComponent d h) ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ aeval (c • v) h ≠ 0 := by
  classical
  let N := h.totalDegree
  let Pv : Polynomial ℂ := ∑ k ∈ Finset.range (N + 1),
    Polynomial.C (aeval v (homogeneousComponent k h)) * Polynomial.X ^ k
  have heval : ∀ c : ℂ, Pv.eval c = aeval (c • v) h := by
    intro c
    conv_rhs => rw [← sum_homogeneousComponent h]
    rw [map_sum, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      aeval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous k h)]
    ring
  have hdN : d < N + 1 := by
    by_contra hlt
    apply hd
    rw [homogeneousComponent_eq_zero d h (by omega), map_zero]
  have hcoeff : Pv.coeff d = aeval v (homogeneousComponent d h) := by
    simp only [Pv, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hdN)]
  have hPv : Polynomial.X * Pv ≠ 0 := by
    refine mul_ne_zero Polynomial.X_ne_zero (fun h0 => hd ?_)
    rw [← hcoeff, h0, Polynomial.coeff_zero]
  by_contra hall
  push_neg at hall
  apply hPv
  apply Polynomial.funext
  intro c
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero]
  by_cases hc : c = 0
  · rw [hc, zero_mul]
  · rw [heval, hall c hc, mul_zero]
def coneSourceMap {n : ℕ} (I : Ideal (Poly n)) :
    MvPolynomial (Option (Fin n)) ℂ →ₐ[ℂ] Polynomial (Poly n ⧸ I) :=
  MvPolynomial.aeval (fun o => Option.elim o Polynomial.X
    (fun i => Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.X i))))
def conePullback {n m : ℕ} (F : Fin m → Poly n) :
    Poly m →ₐ[ℂ] MvPolynomial (Option (Fin n)) ℂ :=
  MvPolynomial.aeval (fun i => MvPolynomial.X none * MvPolynomial.rename some (F i))
theorem coneSourceMap_rename {n : ℕ} (I : Ideal (Poly n)) (f : Poly n) :
    coneSourceMap I (MvPolynomial.rename some f) = Polynomial.C (Ideal.Quotient.mk I f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Polynomial.algebraMap_apply, ← MvPolynomial.algebraMap_eq,
      Ideal.Quotient.mk_algebraMap]
  | add f h hf hh => rw [map_add, map_add, hf, hh, map_add, map_add]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, MvPolynomial.rename_X, map_mul, map_mul]
    simp [coneSourceMap]
theorem coneSourceMap_conePullback {n m : ℕ} (I : Ideal (Poly n)) (F : Fin m → Poly n)
    (f : Poly m) :
    coneSourceMap I (conePullback F f) =
      (scalarPolynomialPullback F f).map (Ideal.Quotient.mk I) := by
  have hhom : (coneSourceMap I).comp (conePullback F) =
      (Polynomial.mapAlgHom (Ideal.Quotient.mkₐ ℂ I)).comp (scalarPolynomialPullback F) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, conePullback, scalarPolynomialPullback, MvPolynomial.aeval_X,
      map_mul, coneSourceMap_rename]
    simp [coneSourceMap]
  exact congrArg (fun Φ : Poly m →ₐ[ℂ] Polynomial (Poly n ⧸ I) => Φ f) hhom
theorem closure_image_ideal_mem_iff {n m : ℕ} (X : AffineVariety n)
    (hX : X.IsIrreducible) (g : Poly n) (hg : g ∉ X.ideal)
    (F : Fin m → Poly n)
    (hF : ∀ x ∈ X.points, MvPolynomial.aeval x g ≠ 0 →
      (fun i => MvPolynomial.aeval x (F i)) ≠ 0) (f : Poly m) :
    f ∈ (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).ideal ↔
      (scalarPolynomialPullback F f).map (Ideal.Quotient.mk X.ideal) = 0 := by
  letI : X.ideal.IsPrime := hX
  let q : Poly n →+* Poly n ⧸ X.ideal := Ideal.Quotient.mk X.ideal
  change f ∈ ProjectiveVariety.vanishingIdeal (polynomialProjectiveImage X g F) ↔ _
  constructor
  · intro hf
    have hcoeff (k : ℕ) : (scalarPolynomialPullback F f).coeff k ∈ X.ideal := by
      apply principal_open_vanishing X hX g _ hg
      intro x hx hxg
      let P : Polynomial ℂ :=
        (scalarPolynomialPullback F f).map (MvPolynomial.aeval x).toRingHom
      have hP : P = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        apply Set.Infinite.mono (s := ({(0 : ℂ)} : Set ℂ)ᶜ)
          ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
        intro t ht
        have ht0 : t ≠ 0 := by simpa using ht
        let w : Point m := fun i => MvPolynomial.aeval x (F i)
        have hw : w ≠ 0 := hF x hx hxg
        have htw : t • w ≠ 0 := smul_ne_zero ht0 hw
        have heq : Projectivization.mk ℂ (t • w) htw = Projectivization.mk ℂ w hw :=
          (Projectivization.mk_eq_mk_iff' ℂ (t • w) w htw hw).2 ⟨t, rfl⟩
        have hp : Projectivization.mk ℂ w hw ∈ polynomialProjectiveImage X g F :=
          ⟨x, hx, hxg, hw, rfl⟩
        change P.eval t = 0
        rw [eval_scalarPolynomialPullback]
        exact hf (t • w) ⟨htw, heq.symm ▸ hp⟩
      have hz := congrArg (fun Q : Polynomial ℂ => Q.coeff k) hP
      simpa [P] using hz
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero, Polynomial.coeff_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hcoeff k)
  · intro hf
    rintro w ⟨hw, hp⟩
    obtain ⟨x, hx, hxg, hv, he⟩ := hp
    let v : Point m := fun i => MvPolynomial.aeval x (F i)
    have hcoeff (k : ℕ) : (scalarPolynomialPullback F f).coeff k ∈ X.ideal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hz := congrArg (fun Q : Polynomial (Poly n ⧸ X.ideal) => Q.coeff k) hf
      simpa [q] using hz
    have hP : (scalarPolynomialPullback F f).map (MvPolynomial.aeval x).toRingHom = 0 := by
      apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      exact hx _ (hcoeff k)
    have he' : Projectivization.mk ℂ w hw = Projectivization.mk ℂ v hv := he.symm
    obtain ⟨t, ht⟩ :=
      (Projectivization.mk_eq_mk_iff' ℂ w v hw hv).mp he'
    have hz := congrArg (Polynomial.eval t) hP
    simpa only [eval_scalarPolynomialPullback, Polynomial.eval_zero, ← ht] using hz
open MvPolynomial in
theorem polynomial_projective_image_contains_open {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible) (g : Poly n) (hg : g ∉ X.ideal)
    (F : Fin m → Poly n)
    (hF : ∀ x ∈ X.points, MvPolynomial.aeval x g ≠ 0 →
      (fun i => MvPolynomial.aeval x (F i)) ≠ 0) :
    ∃ (G : Poly m) (D : ℕ), G.IsHomogeneous D ∧
      G ∉ (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).ideal ∧
      ∀ p ∈ (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).points,
        MvPolynomial.aeval p.rep G ≠ 0 → p ∈ polynomialProjectiveImage X g F := by
  classical
  letI : X.ideal.IsPrime := hX
  let J := (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).ideal
  let θ := coneSourceMap X.ideal
  let φ := conePullback F
  let P : Ideal (MvPolynomial (Option (Fin n)) ℂ) := RingHom.ker θ
  haveI : P.IsPrime := RingHom.ker_isPrime θ
  let p : MvPolynomial (Option (Fin n)) ℂ := MvPolynomial.X none * rename some g
  have hp : p ∉ P := by
    change θ p ≠ 0
    simp only [p, θ, map_mul, coneSourceMap_rename]
    refine mul_ne_zero ?_ ?_
    · simp [coneSourceMap]
    · rw [Ne, Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hg
  obtain ⟨h, hhQ, hhpt⟩ := ImageOpen.polynomial_point_image_contains_open φ P p hp
  have hQJ : ∀ f, f ∈ P.comap φ ↔ f ∈ J := by
    intro f
    rw [closure_image_ideal_mem_iff X hX g hg F hF f, ← coneSourceMap_conePullback]
    rfl
  obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d h ∉ J := by
    by_contra hall
    push_neg at hall
    apply hhQ
    rw [hQJ, ← sum_homogeneousComponent h]
    exact J.sum_mem (fun d _ => hall d)
  refine ⟨homogeneousComponent d h, d, homogeneousComponent_isHomogeneous d h, hd, ?_⟩
  intro q hq hGq
  obtain ⟨c, hc0, hc⟩ := exists_scalar_eval_ne_zero h q.rep d hGq
  have hcv : c • q.rep ≠ 0 := smul_ne_zero hc0 q.rep_nonzero
  have hmkc : Projectivization.mk ℂ (c • q.rep) hcv = q := by
    rw [(Projectivization.mk_eq_mk_iff' ℂ _ _ hcv q.rep_nonzero).2 ⟨c, rfl⟩,
      Projectivization.mk_rep]
  have hy : ∀ f ∈ P.comap φ, aeval (c • q.rep) f = 0 := by
    intro f hf
    rw [hQJ] at hf
    exact hq (c • q.rep) hcv hmkc f hf
  obtain ⟨x, hxP, hxp, hxy⟩ := hhpt _ hy hc
  let x' : Point n := fun i => x (some i)
  have hrename : ∀ f : Poly n, aeval x (rename some f) = aeval x' f := by
    intro f
    rw [aeval_rename]
    rfl
  have hx'X : x' ∈ X.points := by
    intro f hf
    have hfP : rename some f ∈ P := by
      change θ (rename some f) = 0
      rw [coneSourceMap_rename, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
    have := hxP _ hfP
    rwa [hrename] at this
  have hxp' : x none * aeval x' g ≠ 0 := by
    have := hxp
    simp only [p, map_mul, MvPolynomial.aeval_X, hrename] at this
    exact this
  have hxg : aeval x' g ≠ 0 := right_ne_zero_of_mul hxp'
  have ht : x none ≠ 0 := left_ne_zero_of_mul hxp'
  have hFx := hF x' hx'X hxg
  have hyeq : c • q.rep = x none • (fun i => aeval x' (F i)) := by
    funext i
    rw [← hxy i]
    simp only [φ, conePullback, aeval_X, map_mul, hrename, Pi.smul_apply, smul_eq_mul]
  refine ⟨x', hx'X, hxg, hFx, ?_⟩
  rw [← hmkc]
  symm
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ hcv hFx).2
  exact ⟨x none, hyeq.symm⟩
open MvPolynomial in
def homogenizeAt {m : ℕ} (a : Fin m) (f : Poly m) : Poly m :=
  ∑ d ∈ Finset.range (f.totalDegree + 1),
    X a ^ (f.totalDegree - d) * homogeneousComponent d f
open MvPolynomial in
theorem homogenizeAt_isHomogeneous {m : ℕ} (a : Fin m) (f : Poly m) :
    (homogenizeAt a f).IsHomogeneous f.totalDegree := by
  apply IsHomogeneous.sum
  intro d hd
  have hdle : d ≤ f.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have h := (isHomogeneous_X_pow a (f.totalDegree - d)).mul
    (homogeneousComponent_isHomogeneous d f)
  rwa [Nat.sub_add_cancel hdle] at h
open MvPolynomial in
theorem aeval_homogenizeAt_of_eq_one {m : ℕ} (a : Fin m) (f : Poly m) (z : Point m)
    (hz : z a = 1) : aeval z (homogenizeAt a f) = aeval z f := by
  conv_rhs => rw [← sum_homogeneousComponent f]
  simp only [homogenizeAt, map_sum, map_mul, map_pow, aeval_X, hz, one_pow, one_mul]
theorem differential_eq_of_line_eq {m : ℕ} (f f' : Poly m) (y w : Point m)
    (h : ∀ t : ℂ, MvPolynomial.aeval (y + t • w) f = MvPolynomial.aeval (y + t • w) f') :
    differential f y w = differential f' y w := by
  have hline : lineRestriction y w f = lineRestriction y w f' := by
    apply Polynomial.funext
    intro t
    rw [eval_lineRestriction, eval_lineRestriction]
    exact h t
  rw [← coeff_one_lineRestriction, ← coeff_one_lineRestriction, hline]
section Derivations
open KaehlerDifferential
theorem kaehler_basis_of_algebraic {r : ℕ} (K : Type*) [Field K] [Algebra ℂ K]
    (x : Fin r → K) (hind : AlgebraicIndependent ℂ x)
    (halg : ∀ z : K, ∃ q : Polynomial (MvPolynomial (Fin r) ℂ), q ≠ 0 ∧
      q.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin r) ℂ →ₐ[ℂ] K).toRingHom z = 0) :
    ∃ b : Module.Basis (Fin r) K (Ω[K⁄ℂ]), ∀ i, b i = D ℂ K (x i) := by
  classical
  let P := MvPolynomial (Fin r) ℂ
  let E := FractionRing P
  letI : Algebra P K := (MvPolynomial.aeval x : P →ₐ[ℂ] K).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ P K := IsScalarTower.of_algebraMap_eq
    (fun c => ((MvPolynomial.aeval x : P →ₐ[ℂ] K).commutes c).symm)
  have hinj : Function.Injective (algebraMap P K) :=
    algebraicIndependent_iff_injective_aeval.mp hind
  letI : Algebra E K := (IsFractionRing.lift hinj).toAlgebra
  haveI : IsScalarTower P E K := IsScalarTower.of_algebraMap_eq
    (fun p => (IsFractionRing.lift_algebraMap hinj p).symm)
  haveI : Algebra.IsAlgebraic E K := by
    constructor
    intro z
    obtain ⟨q, hq, hz⟩ := halg z
    have hP : IsAlgebraic P z := ⟨q, hq, hz⟩
    exact hP.extendScalars (IsFractionRing.injective P E)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
  haveI : Algebra.FormallyEtale P E := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  haveI : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  haveI : Algebra.FormallyEtale P K := Algebra.FormallyEtale.comp P E K
  let e := tensorKaehlerEquivOfFormallyEtale ℂ P K
  let b0 := mvPolynomialBasis ℂ (Fin r)
  refine ⟨(b0.baseChange K).map e, fun i => ?_⟩
  have hb0 : b0 i = D ℂ P (MvPolynomial.X i) := by
    apply b0.repr.injective
    rw [Module.Basis.repr_self, mvPolynomialBasis_repr_D_X]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb0]
  have h := tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ℂ P K (MvPolynomial.X i)
  rw [← h, LinearEquiv.apply_symm_apply]
  congr 1
  change MvPolynomial.aeval x (MvPolynomial.X i) = x i
  exact MvPolynomial.aeval_X x i
theorem exists_coordinate_transcendence_basis {n r : ℕ} (I : Ideal (Poly n)) [I.IsPrime]
    (hdim : OAI.QuarticPowerFree.affineDimension I = r) :
    ∃ ι : Fin r → Fin n,
      AlgebraicIndependent ℂ (fun k => Ideal.Quotient.mk I (MvPolynomial.X (ι k))) ∧
      ∀ a : Poly n ⧸ I, IsAlgebraic (Algebra.adjoin ℂ
        (Set.range (fun k => Ideal.Quotient.mk I (MvPolynomial.X (ι k))))) a := by
  classical
  let A := Poly n ⧸ I
  let c : Fin n → A := fun i => Ideal.Quotient.mk I (MvPolynomial.X i)
  haveI : FaithfulSMul ℂ A :=
    (faithfulSMul_iff_algebraMap_injective ℂ A).mpr (algebraMap ℂ A).injective
  have htop : Algebra.adjoin ℂ (Set.range c) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    have hc : MvPolynomial.aeval c = Ideal.Quotient.mkₐ ℂ I := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X]
      show c i = _
      rfl
    rw [hc, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective ℂ I
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range c)) A := by
    constructor
    intro a
    have ha : a ∈ Algebra.adjoin ℂ (Set.range c) := htop ▸ Algebra.mem_top
    exact isAlgebraic_algebraMap (R := Algebra.adjoin ℂ (Set.range c)) (A := A) ⟨a, ha⟩
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range c)
  have hcard : Cardinal.mk t = r := by
    rw [ht.cardinalMk_eq_trdeg, ← GenericFiber.affineDimension_eq_trdeg, hdim]
  obtain ⟨e⟩ : Nonempty (t ≃ Fin r) := Cardinal.mk_eq_nat_iff.mp hcard
  have hsub : ∀ k : Fin r, ∃ i, c i = (e.symm k : A) := fun k => hts (e.symm k).2
  choose ι hι using hsub
  have hx : (fun k => Ideal.Quotient.mk I (MvPolynomial.X (ι k))) =
      ((↑) : t → A) ∘ e.symm := by
    funext k
    exact hι k
  refine ⟨ι, ?_, ?_⟩
  · rw [hx]
    exact ht.1.comp _ e.symm.injective
  · intro a
    have hrange : Set.range (fun k => Ideal.Quotient.mk I (MvPolynomial.X (ι k))) =
        Set.range ((↑) : t → A) := by
      rw [hx, EquivLike.range_comp]
    rw [hrange]
    exact ht.isAlgebraic.isAlgebraic a
theorem affine_separating_coordinate_derivations {n r : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible) (hdim : X.dimension = r)
    (K : Type*) [Field K] [Algebra ℂ K] [Algebra (Poly n ⧸ X.ideal) K]
    [IsScalarTower ℂ (Poly n ⧸ X.ideal) K] [IsFractionRing (Poly n ⧸ X.ideal) K] :
    ∃ ι : Fin r → Fin n, ∃ δ : Fin r → Derivation ℂ K K,
      (∀ i j, δ i (algebraMap (Poly n ⧸ X.ideal) K
        (Ideal.Quotient.mk X.ideal (MvPolynomial.X (ι j)))) = if i = j then 1 else 0) ∧
      (∀ i j x, δ i (δ j x) = δ j (δ i x)) ∧
      (∀ x : K, (∀ i, δ i x = 0) → ∃ c : ℂ, algebraMap ℂ K c = x) := by
  classical
  letI : X.ideal.IsPrime := hX
  let A := Poly n ⧸ X.ideal
  let P := MvPolynomial (Fin r) ℂ
  obtain ⟨ι, hind, halgA⟩ := exists_coordinate_transcendence_basis X.ideal hdim
  let xA : Fin r → A := fun k => Ideal.Quotient.mk X.ideal (MvPolynomial.X (ι k))
  let x : Fin r → K := fun k => algebraMap A K (xA k)
  have hAK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hindK : AlgebraicIndependent ℂ x := hind.map' (f := IsScalarTower.toAlgHom ℂ A K) hAK
  have haevalK : ∀ p : P, MvPolynomial.aeval x p = algebraMap A K (MvPolynomial.aeval xA p) := by
    intro p
    have hcomp : (IsScalarTower.toAlgHom ℂ A K).comp (MvPolynomial.aeval xA) =
        MvPolynomial.aeval x := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [x]
    rw [← hcomp]
    rfl
  letI : Algebra P K := (MvPolynomial.aeval x : P →ₐ[ℂ] K).toRingHom.toAlgebra
  have hA : ∀ a : A, IsAlgebraic P (algebraMap A K a) := by
    intro a
    obtain ⟨q', hq', hz'⟩ := halgA a
    let ε := hind.aevalEquiv
    refine ⟨q'.map (ε.symm : _ →+* P), (Polynomial.map_ne_zero_iff ε.symm.injective).mpr hq', ?_⟩
    change Polynomial.eval₂ (MvPolynomial.aeval x : P →ₐ[ℂ] K).toRingHom (algebraMap A K a)
      (q'.map (ε.symm : _ →+* P)) = 0
    rw [Polynomial.eval₂_map]
    have hring : ((MvPolynomial.aeval x : P →ₐ[ℂ] K).toRingHom.comp (ε.symm : _ →+* P)) =
        (algebraMap A K).comp (algebraMap (Algebra.adjoin ℂ (Set.range xA)) A) := by
      ext s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [haevalK, ← hind.algebraMap_aevalEquiv]
      simp [ε]
    rw [hring, ← Polynomial.hom_eval₂]
    change algebraMap A K (Polynomial.aeval a q') = 0
    rw [hz', map_zero]
  have halgK : ∀ z : K, ∃ q : Polynomial P, q ≠ 0 ∧
      q.eval₂ (MvPolynomial.aeval x : P →ₐ[ℂ] K).toRingHom z = 0 := by
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hz : IsAlgebraic P (algebraMap A K a / algebraMap A K b) := by
      rw [div_eq_mul_inv]
      exact (hA a).mul (IsAlgebraic.inv_iff.mpr (hA b))
    exact hz
  obtain ⟨b, hb⟩ := kaehler_basis_of_algebraic K x hindK halgK
  let δ : Fin r → Derivation ℂ K K := fun i => (b.coord i).compDer (D ℂ K)
  have hδx : ∀ i j, δ i (x j) = if i = j then 1 else 0 := by
    intro i j
    change b.coord i (D ℂ K (x j)) = _
    rw [← hb j, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h
      simp
    · rw [if_neg (Ne.symm h), if_neg h]
  have hzero : ∀ E : Derivation ℂ K K, (∀ k, E (x k) = 0) → ∀ y, E y = 0 := by
    intro E hE y
    have hl : E.liftKaehlerDifferential = 0 := by
      apply b.ext
      intro k
      rw [hb k, Derivation.liftKaehlerDifferential_comp_D, hE k, LinearMap.zero_apply]
    rw [← Derivation.liftKaehlerDifferential_comp_D E y, hl, LinearMap.zero_apply]
  refine ⟨ι, δ, fun i j => hδx i j, ?_, ?_⟩
  · intro i j y
    have hcomm := hzero ⁅δ i, δ j⁆ (fun k => by
      rw [Derivation.commutator_apply, hδx j k, hδx i k]
      split_ifs <;> simp [Derivation.map_one_eq_zero]) y
    rw [Derivation.commutator_apply] at hcomm
    exact sub_eq_zero.mp hcomm
  · intro y hy
    have hD : D ℂ K y = 0 := by
      apply b.ext_elem
      intro i
      rw [map_zero, Finsupp.zero_apply]
      exact hy i
    haveI : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
    haveI : Algebra.EssFiniteType ℂ K := Algebra.EssFiniteType.comp ℂ A K
    obtain ⟨c, hc⟩ := TrackD.differential_zero_is_constant K y hD
    exact ⟨c, hc.symm⟩
end Derivations
end
end BridgesB
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.Requests
noncomputable section
namespace DistinctDistances.TrackB.Request
theorem affine_prime_same_dimension_eq {n k : ℕ}
    (I J : Ideal (Poly n)) [I.IsPrime] [J.IsPrime] (hIJ : I ≤ J)
    (hI : OAI.QuarticPowerFree.affineDimension I = k)
    (hJ : OAI.QuarticPowerFree.affineDimension J = k) : I = J := by
  classical
  by_contra hne
  have hlt : I < J := lt_of_le_of_ne hIJ hne
  obtain ⟨p, hpJ, hpI⟩ := SetLike.exists_of_lt hlt
  have hcut : I ⊔ Ideal.span {p} ≤ J :=
    sup_le hIJ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpJ))
  let P := OAI.QuarticPowerFree.coordinateHilbert I
  let Q := OAI.QuarticPowerFree.coordinateHilbert (I ⊔ Ideal.span {p})
  have hP : ∀ᶠ T : ℕ in Filter.atTop,
      P.eval (T : ℚ) =
        (Module.finrank ℂ ((OAI.QuarticPowerFree.totalSpace T).map
          (Ideal.Quotient.mkₐ ℂ I).toLinearMap) : ℚ) := by
    exact (OAI.QuarticPowerFree.coordinateHilbert_eventually I).mono
      (fun _ h => h.symm)
  have hQ : ∀ᶠ T : ℕ in Filter.atTop,
      Q.eval (T : ℚ) =
        (Module.finrank ℂ ((OAI.QuarticPowerFree.totalSpace T).map
          (Ideal.Quotient.mkₐ ℂ (I ⊔ Ideal.span {p})).toLinearMap) : ℚ) := by
    exact (OAI.QuarticPowerFree.coordinateHilbert_eventually _).mono
      (fun _ h => h.symm)
  have hI' : P.natDegree = k := by
    simpa [P, OAI.QuarticPowerFree.affineDimension] using hI
  by_cases hk : k = 0
  · have hcutInfo := OAI.QuarticPowerFree.proper_cut_hilbert_polynomial
      I p hpI P Q hP hQ 0 (by rw [hI', hk]; omega)
    have hcoeffP : P.coeff 1 = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [hI', hk]
      omega
    have hcoeffQ : Q.coeff 0 ≤ 0 := by
      simpa [hcoeffP] using hcutInfo.2
    have hcutDim : OAI.QuarticPowerFree.affineDimension
        (I ⊔ Ideal.span {p}) = 0 := by
      have hQdim : Q.natDegree = 0 := Nat.eq_zero_of_le_zero hcutInfo.1
      simpa [Q, OAI.QuarticPowerFree.affineDimension] using hQdim
    have hcutProper : I ⊔ Ideal.span {p} ≠ ⊤ := by
      intro htop
      have htopJ : (⊤ : Ideal (Poly n)) ≤ J := htop ▸ hcut
      exact Ideal.IsPrime.ne_top' (top_le_iff.mp htopJ)
    have hdegreeQ : OAI.QuarticPowerFree.affineDegree
        (I ⊔ Ideal.span {p}) = Q.coeff 0 := by
      simp [OAI.QuarticPowerFree.affineDegree, Q, hcutDim]
    have hpositive := OAI.QuarticPowerFree.one_le_affineDegree
      (I ⊔ Ideal.span {p}) hcutProper
    rw [hdegreeQ] at hpositive
    have : (1 : ℚ) ≤ 0 := hpositive.trans hcoeffQ
    norm_num at this
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    let d := k - 1
    have hdegP : P.natDegree ≤ d + 1 := by
      rw [hI']
      omega
    have hcutInfo := OAI.QuarticPowerFree.proper_cut_hilbert_polynomial
      I p hpI P Q hP hQ d hdegP
    have hnon : ∀ᶠ T : ℕ in Filter.atTop,
        0 ≤ (OAI.QuarticPowerFree.coordinateHilbert J).eval (T : ℚ) := by
      filter_upwards [OAI.QuarticPowerFree.coordinateHilbert_eventually J] with T hT
      rw [← hT]
      positivity
    have hle : ∀ᶠ T : ℕ in Filter.atTop,
        (OAI.QuarticPowerFree.coordinateHilbert J).eval (T : ℚ) ≤ Q.eval (T : ℚ) := by
      filter_upwards [OAI.QuarticPowerFree.coordinateHilbert_eventually J,
        OAI.QuarticPowerFree.coordinateHilbert_eventually (I ⊔ Ideal.span {p})]
        with T hJT hQT
      rw [← hJT, ← hQT]
      exact_mod_cast OAI.QuarticPowerFree.quotient_hilbert_le
        (I ⊔ Ideal.span {p}) J hcut T
    have hdimJ : (OAI.QuarticPowerFree.coordinateHilbert J).natDegree ≤ d := by
      exact (OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds _ _
        hnon hle).trans hcutInfo.1
    have hJ' : (OAI.QuarticPowerFree.coordinateHilbert J).natDegree = k := by
      simpa [OAI.QuarticPowerFree.affineDimension] using hJ
    have : k ≤ d := by omega
    dsimp [d] at this
    omega
theorem polynomial_projective_image_dimension {n m d : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible) (g : Poly n) (hg : g ∉ X.ideal)
    (F : Fin m → Poly n)
    (hF : ∀ x ∈ X.points, MvPolynomial.aeval x g ≠ 0 →
      (fun i => MvPolynomial.aeval x (F i)) ≠ 0)
    (hfib : ∀ p ∈ polynomialProjectiveImage X g F,
      (AffineVariety.closure (polynomialProjectiveFiber X g F p)).dimension = d) :
    X.dimension = (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).dimension + d :=
  GenericFiber.polynomial_projective_image_dimension X hX g hg F hF hfib
theorem affine_linear_principal_open_dimension {n d : ℕ}
    (b : Point n) (φ : Point d →ₗ[ℂ] Point n) (hφ : Function.Injective φ)
    (g : Poly n) (t0 : Point d) (ht0 : MvPolynomial.aeval (b + φ t0) g ≠ 0) :
    (AffineVariety.closure {x | ∃ t : Point d, x = b + φ t ∧ MvPolynomial.aeval x g ≠ 0}).dimension = d :=
  GenericFiber.affine_linear_principal_open_dimension b φ hφ g t0 ht0
theorem projective_segre_projection_closed {n m : ℕ} (Y : ProjectiveVariety (n * m))
    (hY : ∀ b ∈ Y.points, ∃ p : ProjectivePoint n, ∃ q : ProjectivePoint m,
      segrePoint p q = b) :
    {q : ProjectivePoint m | ∃ p : ProjectivePoint n, segrePoint p q ∈ Y.points} =
      (ProjectiveVariety.closure
        {q : ProjectivePoint m | ∃ p : ProjectivePoint n, segrePoint p q ∈ Y.points}).points := by
  apply Set.Subset.antisymm (ProjectiveVariety.subset_closure _)
  intro q hq
  exact BridgesB.segre_projection_closed Y q hq
theorem affine_separating_coordinate_derivations {n r : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible) (hdim : X.dimension = r)
    (K : Type*) [Field K] [Algebra ℂ K] [Algebra (Poly n ⧸ X.ideal) K]
    [IsScalarTower ℂ (Poly n ⧸ X.ideal) K] [IsFractionRing (Poly n ⧸ X.ideal) K] :
    ∃ ι : Fin r → Fin n, ∃ δ : Fin r → Derivation ℂ K K,
      (∀ i j, δ i (algebraMap (Poly n ⧸ X.ideal) K
        (Ideal.Quotient.mk X.ideal (MvPolynomial.X (ι j)))) = if i = j then 1 else 0) ∧
      (∀ i j x, δ i (δ j x) = δ j (δ i x)) ∧
      (∀ x : K, (∀ i, δ i x = 0) → ∃ c : ℂ, algebraMap ℂ K c = x) :=
  BridgesB.affine_separating_coordinate_derivations X hX hdim K
theorem polynomial_projective_image_contains_open {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible) (g : Poly n) (hg : g ∉ X.ideal)
    (F : Fin m → Poly n)
    (hF : ∀ x ∈ X.points, MvPolynomial.aeval x g ≠ 0 →
      (fun i => MvPolynomial.aeval x (F i)) ≠ 0) :
    ∃ (G : Poly m) (D : ℕ), G.IsHomogeneous D ∧
      G ∉ (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).ideal ∧
      ∀ p ∈ (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).points,
        MvPolynomial.aeval p.rep G ≠ 0 → p ∈ polynomialProjectiveImage X g F :=
  BridgesB.polynomial_projective_image_contains_open X hX g hg F hF
end DistinctDistances.TrackB.Request
end

-- DistinctDistances.TrackB.ParameterImageSupport
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
def rulingOpenPolynomial {e : ℕ} (H : Poly (skewDim e)) : Poly (skewDim e + e) :=
  MvPolynomial.rename (Fin.castAdd e) H
theorem eval_rulingOpenPolynomial {e : ℕ} (H : Poly (skewDim e))
    (w : Point (skewDim e + e)) :
    MvPolynomial.aeval w (rulingOpenPolynomial H) = MvPolynomial.aeval (firstPoint w) H := by
  rw [rulingOpenPolynomial, MvPolynomial.aeval_rename]
  rfl
def rulingGraphPolynomials {e : ℕ} (C : SkewCoordinates e) :
    Fin (e + e) → Poly (skewDim e + e) :=
  Fin.addCases
    (fun i => MvPolynomial.X (Fin.natAdd (skewDim e) i))
    (fun i => ∑ k : Fin (skewDim e), ∑ l : Fin e,
      MvPolynomial.C (((C.decode (Pi.single k 1)).val (Pi.single l 1)) (Pi.single i 1)) *
        MvPolynomial.X (Fin.castAdd e k) * MvPolynomial.X (Fin.natAdd (skewDim e) l))
theorem eval_rulingGraphPolynomials {e : ℕ} (C : SkewCoordinates e)
    (w : Point (skewDim e + e)) :
    (fun i => MvPolynomial.aeval w (rulingGraphPolynomials C i)) =
      graphVector C (firstPoint w) (secondPoint w) := by
  ext i
  cases i using Fin.addCases with
  | left i => simp [rulingGraphPolynomials, graphVector, joinPoints, secondPoint]
  | right i =>
      let z : Point (skewDim e) := firstPoint w
      let v : Point e := secondPoint w
      have hz : z = ∑ k : Fin (skewDim e), z k • (Pi.single k (1 : ℂ) : Point (skewDim e)) := by
        simpa using ((Pi.basisFun ℂ (Fin (skewDim e))).sum_repr z).symm
      have hv : v = ∑ l : Fin e, v l • (Pi.single l (1 : ℂ) : Point e) := by
        simpa using ((Pi.basisFun ℂ (Fin e)).sum_repr v).symm
      have heval : ((C.decode z).val v) (Pi.single i 1) =
          ∑ k : Fin (skewDim e), ∑ l : Fin e,
            (((C.decode (Pi.single k 1)).val (Pi.single l 1)) (Pi.single i 1)) * z k * v l := by
        conv_lhs => rw [hz, hv]
        simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro l hl
        ring
      simpa only [rulingGraphPolynomials, graphVector, joinPoints, Fin.addCases_right,
        pointOfCovector, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        z, v, firstPoint, secondPoint, Algebra.algebraMap_self, RingHom.id_apply] using heval.symm
def parameterQuadricPolynomial (e : ℕ) : Poly (e + e) :=
  ∑ i : Fin e, MvPolynomial.X (Fin.castAdd e i) * MvPolynomial.X (Fin.natAdd e i)
theorem eval_parameterQuadricPolynomial {e : ℕ} (w : Point (e + e)) :
    MvPolynomial.aeval w (parameterQuadricPolynomial e) = parameterValue w := by
  simp only [parameterQuadricPolynomial, map_sum, map_mul, MvPolynomial.aeval_X,
    parameterValue, covectorOfPoint, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, firstPoint, secondPoint]
  apply Finset.sum_congr rfl
  intro i hi
  ring
theorem parameterQuadric_mk_iff {e : ℕ} (w : Point (e + e)) (hw : w ≠ 0) :
    Projectivization.mk ℂ w hw ∈ parameterQuadric e ↔ parameterValue w = 0 := by
  constructor
  · intro hp
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
    change parameterValue (Projectivization.mk ℂ w hw).rep = 0 at hp
    rw [← hu, Units.smul_def, parameterValue_smul] at hp
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ u.ne_zero)
  · exact parameterQuadric_mk w hw
theorem parameterQuadricPolynomial_mem_closure {e : ℕ}
    (T : Set (ProjectivePoint (e + e))) (hT : T ⊆ parameterQuadric e) :
    parameterQuadricPolynomial e ∈ (ProjectiveVariety.closure T).ideal := by
  rintro w ⟨hw, hp⟩
  rw [eval_parameterQuadricPolynomial]
  exact (parameterQuadric_mk_iff w hw).mp (hT hp)
theorem closure_subset_parameterQuadric {e : ℕ}
    (T : Set (ProjectivePoint (e + e))) (hT : T ⊆ parameterQuadric e) :
    (ProjectiveVariety.closure T).points ⊆ parameterQuadric e := by
  intro p hp
  change parameterValue p.rep = 0
  rw [← eval_parameterQuadricPolynomial]
  exact hp p.rep p.rep_nonzero (Projectivization.mk_rep p)
    (parameterQuadricPolynomial e) (parameterQuadricPolynomial_mem_closure T hT)
theorem graphParameter_mem_quadric {e : ℕ} (C : SkewCoordinates e)
    (z : Point (skewDim e)) (v : Point e) (hv : v ≠ 0) :
    graphParameter C z v hv ∈ parameterQuadric e := by
  apply parameterQuadric_mk
  have hfirst : firstPoint (graphVector C z v) = v := by
    ext i
    simp [graphVector, joinPoints, firstPoint]
  have hsecond : secondPoint (graphVector C z v) = pointOfCovector ((C.decode z).val v) := by
    funext i
    change Fin.addCases v (pointOfCovector ((C.decode z).val v)) (Fin.natAdd e i) =
      pointOfCovector ((C.decode z).val v) i
    exact Fin.addCases_right (m := e) (n := e) (motive := fun _ => ℂ)
      (left := v) (right := pointOfCovector ((C.decode z).val v)) i
  rw [parameterValue, hfirst, hsecond, covector_point_inverse]
  exact (C.decode z).property v
theorem parameterClosure_subset_quadric {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) :
    (parameterClosure C Γ H).points ⊆ parameterQuadric e := by
  apply closure_subset_parameterQuadric
  rintro p ⟨z, v, hw, hv, rfl⟩
  exact graphParameter_mem_quadric C z v hv
section Ruling
variable {e j N : ℕ} (C : SkewCoordinates e)
  (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
  (H : Poly (skewDim e)) (a : Fin e) (R : IsRulingIncidence C V Γ H a j N)
include R
theorem rulingOpenPolynomial_not_mem : rulingOpenPolynomial H ∉ Γ.ideal := by
  intro hmem
  apply R.nonzero_section
  rw [← V.vanishingIdeal_points]
  intro z hz
  by_contra hzH
  obtain ⟨v, hv⟩ := R.dominant z ⟨hz, hzH⟩
  have hzero := hv (rulingOpenPolynomial H) hmem
  rw [eval_rulingOpenPolynomial] at hzero
  have hfirst : firstPoint (joinPoints z v) = z := by
    ext i
    simp [firstPoint, joinPoints]
  exact hzH (by simpa only [hfirst] using hzero)
theorem rulingGraphPolynomials_nonzero (w : Point (skewDim e + e)) (hw : w ∈ Γ.points) :
    (fun i => MvPolynomial.aeval w (rulingGraphPolynomials C i)) ≠ 0 := by
  rw [eval_rulingGraphPolynomials]
  apply graphVector_ne_zero
  intro hzero
  have h := R.normalized w hw
  rw [hzero] at h
  exact zero_ne_one h
theorem ruling_polynomial_projective_image :
    polynomialProjectiveImage Γ (rulingOpenPolynomial H) (rulingGraphPolynomials C) =
      parameterImage C Γ H := by
  ext p
  constructor
  · rintro ⟨w, hw, hwH, hv, hp⟩
    let z := firstPoint w
    let v := secondPoint w
    have hwjoin : joinPoints z v = w := by
      exact joinPoints_eta w
    have hvne : v ≠ 0 := by
      intro hvzero
      have hnorm := R.normalized w hw
      change v a = 1 at hnorm
      rw [hvzero] at hnorm
      exact zero_ne_one hnorm
    refine ⟨z, v, ?_, hvne, ?_⟩
    · rw [hwjoin]
      exact ⟨hw, (eval_rulingOpenPolynomial H w) ▸ hwH⟩
    · simp only [eval_rulingGraphPolynomials] at hp
      exact hp
  · rintro ⟨z, v, hw, hv, hp⟩
    refine ⟨joinPoints z v, hw.1, ?_, ?_, ?_⟩
    · simpa only [eval_rulingOpenPolynomial] using hw.2
    · exact rulingGraphPolynomials_nonzero C V Γ H a R _ hw.1
    · let f : Point (e + e) :=
        fun i => MvPolynomial.aeval (joinPoints z v) (rulingGraphPolynomials C i)
      have hf : f ≠ 0 := rulingGraphPolynomials_nonzero C V Γ H a R _ hw.1
      have hcoords : f = graphVector C z v := by
        have hfirst : firstPoint (n := skewDim e) (m := e) (joinPoints z v) = z := by
          funext i
          exact Fin.addCases_left (m := skewDim e) (n := e) (motive := fun _ => ℂ)
            (left := z) (right := v) i
        have hsecond : secondPoint (n := skewDim e) (m := e) (joinPoints z v) = v := by
          funext i
          exact Fin.addCases_right (m := skewDim e) (n := e) (motive := fun _ => ℂ)
            (left := z) (right := v) i
        have hcoord := eval_rulingGraphPolynomials C (joinPoints z v)
        rw [hfirst, hsecond] at hcoord
        exact hcoord
      have hmk : Projectivization.mk ℂ f hf = graphParameter C z v hv := by
        apply (Projectivization.mk_eq_mk_iff' ℂ f (graphVector C z v) hf
          (graphVector_ne_zero C z v hv)).mpr
        exact ⟨1, by simpa only [one_smul] using hcoords.symm⟩
      exact hmk.trans hp
theorem ruling_polynomial_projective_fiber_coordinates (p : ProjectivePoint (e + e))
    (hp : p ∈ polynomialProjectiveImage Γ (rulingOpenPolynomial H) (rulingGraphPolynomials C)) :
    ∃ (b : Point (skewDim e + e))
      (φ : Point (flatDim e) →ₗ[ℂ] Point (skewDim e + e)), Function.Injective φ ∧
    polynomialProjectiveFiber Γ (rulingOpenPolynomial H) (rulingGraphPolynomials C) p =
        {w | ∃ t : Point (flatDim e), w = b + φ t ∧
          MvPolynomial.aeval w (rulingOpenPolynomial H) ≠ 0} := by
  classical
  obtain ⟨w0, hw0, hH0, hF0, hp0⟩ := hp
  let z0 : Point (skewDim e) := firstPoint w0
  let v0 : Point e := secondPoint w0
  have hv0 : v0 ≠ 0 := by
    intro hv
    have hnorm := R.normalized w0 hw0
    change v0 a = 1 at hnorm
    rw [hv] at hnorm
    exact zero_ne_one hnorm
  have hva0 : v0 a = 1 := R.normalized w0 hw0
  have hwjoin0 : joinPoints z0 v0 = w0 := joinPoints_eta w0
  have hH0z : MvPolynomial.aeval z0 H ≠ 0 := by
    simpa only [z0, eval_rulingOpenPolynomial] using hH0
  have hrule0 : joinPoints z0 v0 ∈ rulingPoints Γ H := by
    rw [hwjoin0]
    exact ⟨hw0, hH0z⟩
  have hFgraph0 :
      (fun i => MvPolynomial.aeval w0 (rulingGraphPolynomials C i)) =
        graphVector C z0 v0 := by
    simpa only [z0, v0] using eval_rulingGraphPolynomials C w0
  have hgv0 : graphVector C z0 v0 ≠ 0 := graphVector_ne_zero C z0 v0 hv0
  have hpGraph : graphParameter C z0 v0 hv0 = p := by
    have hmk : Projectivization.mk ℂ
        (fun i => MvPolynomial.aeval w0 (rulingGraphPolynomials C i)) hF0 =
          Projectivization.mk ℂ (graphVector C z0 v0) hgv0 := by
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ hF0 hgv0).2
      exact ⟨1, by simpa only [one_smul] using hFgraph0.symm⟩
    change Projectivization.mk ℂ (graphVector C z0 v0) hgv0 = p
    exact hmk.symm.trans hp0
  have hpimage : p ∈ parameterImage C Γ H := ⟨z0, v0, hrule0, hv0, hpGraph⟩
  obtain ⟨u0, hu0⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
    (graphVector C z0 v0) hgv0
  have hrep0' : p.rep = (u0 : ℂ) • graphVector C z0 v0 := by
    calc
      p.rep = (graphParameter C z0 v0 hv0).rep := by rw [hpGraph]
      _ = (u0 : ℂ) • graphVector C z0 v0 := by
        exact hu0.symm
  have hfirstRep : firstPoint p.rep = (u0 : ℂ) • v0 := by
    rw [hrep0']
    ext i
    change (u0 : ℂ) *
      Fin.addCases v0 (pointOfCovector ((C.decode z0).val v0)) (Fin.castAdd e i) =
        (u0 : ℂ) * v0 i
    rw [Fin.addCases_left]
  have hsecondRep : secondPoint p.rep =
      (u0 : ℂ) • pointOfCovector ((C.decode z0).val v0) := by
    rw [hrep0']
    ext i
    change (u0 : ℂ) *
      Fin.addCases v0 (pointOfCovector ((C.decode z0).val v0)) (Fin.natAdd e i) =
        (u0 : ℂ) * pointOfCovector ((C.decode z0).val v0) i
    rw [Fin.addCases_right]
  have hcovectorSmul (c : ℂ) (y : Point e) :
      covectorOfPoint (c • y) = c • covectorOfPoint y := by
    ext x
    simp [covectorOfPoint, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  let E : Point (skewDim e) →ₗ[ℂ] Module.Dual ℂ (Point e) :=
    (alternatingEvaluation v0).comp C.decode.toLinearMap
  have hflat : evaluationFlat C p = {z | E z = E z0} := by
    ext z
    change (C.decode z).val (firstPoint p.rep) =
      covectorOfPoint (secondPoint p.rep) ↔ E z = E z0
    constructor
    · intro hz
      have hz' := hz
      rw [hfirstRep, hsecondRep] at hz'
      have hscaled : (u0 : ℂ) • ((C.decode z).val v0) =
          (u0 : ℂ) • ((C.decode z0).val v0) := by
        calc
          (u0 : ℂ) • ((C.decode z).val v0) =
              (C.decode z).val ((u0 : ℂ) • v0) := by rw [map_smul]
          _ = covectorOfPoint ((u0 : ℂ) • pointOfCovector ((C.decode z0).val v0)) := hz'
          _ = (u0 : ℂ) • ((C.decode z0).val v0) := by
            rw [hcovectorSmul, covector_point_inverse]
      have hcancel := u0.isUnit.smul_left_cancel.mp hscaled
      change E z = E z0
      exact hcancel
    · intro hz
      have hz' : (C.decode z).val v0 = (C.decode z0).val v0 := by
        change E z = E z0 at hz
        exact hz
      rw [hfirstRep, hsecondRep]
      calc
        (C.decode z).val ((u0 : ℂ) • v0) =
            (u0 : ℂ) • ((C.decode z).val v0) := by rw [map_smul]
        _ = (u0 : ℂ) • ((C.decode z0).val v0) := congrArg (fun y => (u0 : ℂ) • y) hz'
        _ = covectorOfPoint ((u0 : ℂ) • pointOfCovector ((C.decode z0).val v0)) := by
          rw [hcovectorSmul, covector_point_inverse]
  have hflatV : evaluationFlat C p ⊆ V.points := by
    rw [← hpGraph]
    exact R.actual_flats z0 v0 hrule0 hv0
  let K := LinearMap.ker E
  have hKdim : Module.finrank ℂ K = flatDim e := by
    have hEq := (C.decode.ofSubmodule' (LinearMap.ker (alternatingEvaluation v0))).finrank_eq
    change Module.finrank ℂ K =
      Module.finrank ℂ (LinearMap.ker (alternatingEvaluation v0)) at hEq
    rw [hEq, alternatingEvaluation_kernel_finrank v0 hv0, Module.finrank_fin_fun]
    rfl
  let basisK : Module.Basis (Fin (flatDim e)) ℂ K :=
    (Module.finBasis ℂ K).reindex (finCongr hKdim)
  let kEquiv : K ≃ₗ[ℂ] Point (flatDim e) := basisK.equivFun
  let ψ : Point (flatDim e) →ₗ[ℂ] Point (skewDim e) :=
    K.subtype.comp kEquiv.symm.toLinearMap
  let b0 : Point (skewDim e + e) := joinPoints z0 v0
  let φ : Point (flatDim e) →ₗ[ℂ] Point (skewDim e + e) := {
    toFun t := joinPoints (ψ t) 0
    map_add' t s := by
      change joinPoints (ψ (t + s)) 0 =
        joinPoints (ψ t) 0 + joinPoints (ψ s) 0
      rw [map_add]
      simpa using joinPoints_add (ψ t) (ψ s) 0 0
    map_smul' c t := by
      change joinPoints (ψ (c • t)) 0 = c • joinPoints (ψ t) 0
      rw [map_smul]
      simpa using joinPoints_smul c (ψ t) 0
  }
  have firstPoint_join (x : Point (skewDim e)) (y : Point e) :
      firstPoint (joinPoints x y) = x := by
    funext i
    exact Fin.addCases_left (m := skewDim e) (n := e) (motive := fun _ => ℂ)
      (left := x) (right := y) i
  have hψinj : Function.Injective ψ := Subtype.val_injective.comp kEquiv.symm.injective
  have hφ : Function.Injective φ := by
    intro t s hts
    have hfirst := congrArg firstPoint hts
    have hψ : ψ t = ψ s := by
      calc
        ψ t = firstPoint (joinPoints (ψ t) 0) := (firstPoint_join (ψ t) 0).symm
        _ = firstPoint (joinPoints (ψ s) 0) := hfirst
        _ = ψ s := firstPoint_join (ψ s) 0
    exact hψinj hψ
  have direction_unique :
      ∀ (z₁ z₂ : Point (skewDim e)) (v₁ v₂ : Point e)
        (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hva₁ : v₁ a = 1) (hva₂ : v₂ a = 1),
          graphParameter C z₁ v₁ hv₁ = graphParameter C z₂ v₂ hv₂ →
            v₁ = v₂ := by
    intro z₁ z₂ v₁ v₂ hv₁ hv₂ hva₁ hva₂ heq
    change Projectivization.mk ℂ (graphVector C z₁ v₁) _ =
      Projectivization.mk ℂ (graphVector C z₂ v₂) _ at heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp heq
    have hfirst : (c : ℂ) • v₂ = v₁ := by
      have h := congrArg firstPoint hc
      have hleft : firstPoint ((c : ℂ) • graphVector C z₂ v₂) =
          (c : ℂ) • v₂ := by
        ext i
        simp [firstPoint, Pi.smul_apply, graphVector, joinPoints, Fin.addCases_left]
      have hright : firstPoint (graphVector C z₁ v₁) = v₁ := by
        ext i
        simp [firstPoint, graphVector, joinPoints]
      rw [hleft, hright] at h
      exact h
    have hcval : (c : ℂ) = 1 := by
      have h := congrFun hfirst a
      simpa [Pi.smul_apply, smul_eq_mul, hva₁, hva₂] using h
    rw [hcval, one_smul] at hfirst
    exact hfirst.symm
  refine ⟨b0, φ, hφ, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, hwH, hF, hproj⟩
    let z : Point (skewDim e) := firstPoint w
    let v : Point e := secondPoint w
    have hva : v a = 1 := R.normalized w hw
    have hv : v ≠ 0 := by
      intro hvzero
      have h := congrFun hvzero a
      rw [h] at hva
      exact zero_ne_one hva
    have hHz : MvPolynomial.aeval z H ≠ 0 := by
      rw [eval_rulingOpenPolynomial] at hwH
      exact hwH
    have hGcoord :
        (fun i => MvPolynomial.aeval w (rulingGraphPolynomials C i)) =
          graphVector C z v := by
      simpa only [z, v] using eval_rulingGraphPolynomials C w
    have hpw : graphParameter C z v hv = p := by
      have hgv := graphVector_ne_zero C z v hv
      have hmk : Projectivization.mk ℂ
          (fun i => MvPolynomial.aeval w (rulingGraphPolynomials C i)) hF =
            Projectivization.mk ℂ (graphVector C z v) hgv := by
        apply (Projectivization.mk_eq_mk_iff' ℂ _ _ hF hgv).2
        exact ⟨1, by simpa only [one_smul] using hGcoord.symm⟩
      change Projectivization.mk ℂ (graphVector C z v) hgv = p
      exact hmk.symm.trans hproj
    have hzwork : z ∈ workingPoints V H := by
      refine ⟨?_, hHz⟩
      exact R.point_containment w hw
    have hzflat : z ∈ evaluationFlat C p := by
      have hrule : joinPoints z v ∈ rulingPoints Γ H := by
        have hjoin : joinPoints z v = w := joinPoints_eta w
        rw [hjoin]
        exact ⟨hw, hHz⟩
      apply (R.full_parameter_fibers p hpimage z hzwork).mpr
      exact ⟨v, hrule, hv, hpw⟩
    have hEz : E z = E z0 := by
      rw [hflat] at hzflat
      exact hzflat
    have hk : z - z0 ∈ K := by
      change E (z - z0) = 0
      rw [map_sub, hEz, sub_self]
    let k : K := ⟨z - z0, hk⟩
    let t : Point (flatDim e) := kEquiv k
    have hψt : ψ t = z - z0 := by
      simp [ψ, t, k]
    have hvEq := direction_unique z z0 v v0 hv hv0 hva hva0 (hpw.trans hpGraph.symm)
    have hbφ : b0 + φ t = joinPoints z v0 := by
      calc
        b0 + φ t = joinPoints z0 v0 + joinPoints (z - z0) 0 := by
          simp [b0, φ, hψt]
        _ = joinPoints (z0 + (z - z0)) (v0 + 0) := (joinPoints_add _ _ _ _).symm
        _ = joinPoints z v0 := by congr 1 <;> simp
    have hwEq : w = b0 + φ t := by
      calc
        w = joinPoints z v := (joinPoints_eta w).symm
        _ = b0 + φ t := by rw [hvEq, ← hbφ]
    exact ⟨t, hwEq, hwH⟩
  · rintro ⟨t, rfl, hwH⟩
    let z : Point (skewDim e) := z0 + ψ t
    have hwform : b0 + φ t = joinPoints z v0 := by
      calc
        b0 + φ t = joinPoints z0 v0 + joinPoints (ψ t) 0 := by simp [b0, φ]
        _ = joinPoints (z0 + ψ t) (v0 + 0) := (joinPoints_add _ _ _ _).symm
        _ = joinPoints z v0 := by simp [z]
    have hfirst : firstPoint (b0 + φ t) = z := by
      rw [hwform]
      ext i
      simp [firstPoint, joinPoints, z]
    have hHz : MvPolynomial.aeval z H ≠ 0 := by
      have h := hwH
      rw [eval_rulingOpenPolynomial] at h
      simpa only [hfirst] using h
    have hψK : E (ψ t) = 0 := (kEquiv.symm t).property
    have hEz : E z = E z0 := by
      change E (z0 + ψ t) = E z0
      rw [map_add, hψK, add_zero]
    have hzflat : z ∈ evaluationFlat C p := by
      rw [hflat]
      exact hEz
    have hzwork : z ∈ workingPoints V H := ⟨hflatV hzflat, hHz⟩
    obtain ⟨v, hrule, hv, hpv⟩ := (R.full_parameter_fibers p hpimage z hzwork).mp hzflat
    change joinPoints z v ∈ Γ.points ∧ _ at hrule
    have hva : v a = 1 := by
      have hn := R.normalized (joinPoints z v) hrule.1
      simpa [secondPoint, joinPoints] using hn
    have hvEq := direction_unique z z0 v v0 hv hv0 hva hva0 (hpv.trans hpGraph.symm)
    subst v
    have hwΓ : b0 + φ t ∈ Γ.points := by
      rw [hwform]
      exact hrule.1
    have hF :
        (fun i => MvPolynomial.aeval (b0 + φ t) (rulingGraphPolynomials C i)) ≠ 0 :=
      rulingGraphPolynomials_nonzero C V Γ H a R _ hwΓ
    have hGcoord :
        (fun i => MvPolynomial.aeval (b0 + φ t) (rulingGraphPolynomials C i)) =
          graphVector C z v0 := by
      have h := eval_rulingGraphPolynomials C (b0 + φ t)
      rw [hfirst, show secondPoint (b0 + φ t) = v0 by
        rw [hwform]; ext i; simp [secondPoint, joinPoints]] at h
      exact h
    have hpw : graphParameter C z v0 hv0 = p := hpv
    have hproj :
        Projectivization.mk ℂ
          (fun i => MvPolynomial.aeval (b0 + φ t) (rulingGraphPolynomials C i)) hF = p := by
      have hgv := graphVector_ne_zero C z v0 hv0
      have hmk : Projectivization.mk ℂ
          (fun i => MvPolynomial.aeval (b0 + φ t) (rulingGraphPolynomials C i)) hF =
            Projectivization.mk ℂ (graphVector C z v0) hgv := by
        apply (Projectivization.mk_eq_mk_iff' ℂ _ _ hF hgv).2
        exact ⟨1, by simpa only [one_smul] using hGcoord.symm⟩
      exact hmk.trans hpw
    exact ⟨hwΓ, hwH, hF, hproj⟩
theorem ruling_polynomial_projective_fiber_dimension (p : ProjectivePoint (e + e))
    (hp : p ∈ polynomialProjectiveImage Γ (rulingOpenPolynomial H) (rulingGraphPolynomials C)) :
    (AffineVariety.closure (polynomialProjectiveFiber Γ (rulingOpenPolynomial H)
      (rulingGraphPolynomials C) p)).dimension = flatDim e := by
  obtain ⟨b, φ, hφ, hfib⟩ := ruling_polynomial_projective_fiber_coordinates C V Γ H a R p hp
  obtain ⟨w, hw, hwg, hF, hproj⟩ := hp
  have hwfib : w ∈ polynomialProjectiveFiber Γ (rulingOpenPolynomial H) (rulingGraphPolynomials C) p :=
    ⟨hw, hwg, hF, hproj⟩
  rw [hfib] at hwfib
  obtain ⟨t0, rfl, ht0⟩ := hwfib
  rw [hfib]
  exact Request.affine_linear_principal_open_dimension b φ hφ (rulingOpenPolynomial H) t0 ht0
theorem parameterClosure_irreducible : (parameterClosure C Γ H).IsIrreducible := by
  rw [parameterClosure, ← ruling_polynomial_projective_image C V Γ H a R]
  exact polynomialProjectiveImage_irreducible Γ R.incidence_irreducible
    (rulingOpenPolynomial H) (rulingOpenPolynomial_not_mem C V Γ H a R)
    (rulingGraphPolynomials C) (fun w hw _ => rulingGraphPolynomials_nonzero C V Γ H a R w hw)
end Ruling
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.IncidenceLinearSupport
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
open LinearMap (BilinForm)
def pointCovectorLinear (e : ℕ) : Point e →ₗ[ℂ] Module.Dual ℂ (Point e) where
  toFun := covectorOfPoint
  map_add' v w := by
    ext x
    simp [covectorOfPoint, LinearMap.sum_apply, LinearMap.smul_apply,
      Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext x
    simp [covectorOfPoint, LinearMap.sum_apply, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
def covectorPointLinear (e : ℕ) : Module.Dual ℂ (Point e) →ₗ[ℂ] Point e where
  toFun := pointOfCovector
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
theorem covectorPointLinear_apply {e : ℕ} (y : Module.Dual ℂ (Point e)) :
    covectorPointLinear e y = pointOfCovector y := rfl
def coordinateWedgeForm {e : ℕ} (i : Fin e) :
    Module.Dual ℂ (Point e) →ₗ[ℂ] alternatingForms (U := Point e) where
  toFun y := ⟨BilinForm.linMulLin (LinearMap.proj i) y -
    BilinForm.linMulLin y (LinearMap.proj i), by
      intro v
      simp [BilinForm.linMulLin_apply]
      ring⟩
  map_add' y z := by
    apply Subtype.ext
    apply BilinForm.ext
    intro v w
    simp only [Submodule.coe_add, LinearMap.sub_apply, LinearMap.add_apply,
      BilinForm.linMulLin_apply]
    ring
  map_smul' c y := by
    apply Subtype.ext
    apply BilinForm.ext
    intro v w
    simp only [Submodule.coe_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      BilinForm.linMulLin_apply, RingHom.id_apply, smul_eq_mul]
    ring
def coordinateWedge {e : ℕ} (C : SkewCoordinates e) (i : Fin e) :
    Point e →ₗ[ℂ] Point (skewDim e) :=
  C.decode.symm.toLinearMap.comp ((coordinateWedgeForm i).comp (pointCovectorLinear e))
def incidenceChartVector {e : ℕ} (C : SkewCoordinates e) (i : Fin e)
    (v : Point e) (p : Point (e + e)) (u : Point (skewDim e + 1)) :
    Point (skewDim e + 1) :=
  Fin.cons (u 0 * firstPoint p i)
    (u 0 • coordinateWedge C i (secondPoint p) + v i • Fin.tail u -
      coordinateWedge C i (pointOfCovector ((C.decode (Fin.tail u)).val v)))
def secondBlockLinear (e : ℕ) : Point (e + e) →ₗ[ℂ] Point e :=
  LinearMap.pi (fun k => LinearMap.proj (Fin.natAdd e k))
theorem secondBlockLinear_apply {e : ℕ} (p : Point (e + e)) :
    secondBlockLinear e p = secondPoint p := rfl
def incidenceChartTailLinear {e : ℕ} (C : SkewCoordinates e) (i : Fin e)
    (j : Fin (e + e)) (u : Point (skewDim e + 1)) :
    Point (e * (e + e)) →ₗ[ℂ] Point (skewDim e) :=
  u 0 • (coordinateWedge C i).comp ((secondBlockLinear e).comp (segreRow i)) +
    LinearMap.smulRight (LinearMap.proj (finProdFinEquiv (i, j))) (Fin.tail u) -
    (coordinateWedge C i).comp ((covectorPointLinear e).comp
      (LinearMap.comp (C.decode (Fin.tail u)).val (segreColumn j)))
def incidenceChartLinear {e : ℕ} (C : SkewCoordinates e) (i : Fin e)
    (j : Fin (e + e)) (u : Point (skewDim e + 1)) :
    Point (e * (e + e)) →ₗ[ℂ] Point (skewDim e + 1) :=
  LinearMap.pi (Fin.cons
    (u 0 • LinearMap.proj (finProdFinEquiv (i, Fin.castAdd e i)))
    (fun k => (LinearMap.proj k).comp (incidenceChartTailLinear C i j u)))
theorem incidenceChartLinear_apply {e : ℕ} (C : SkewCoordinates e) (i : Fin e)
    (j : Fin (e + e)) (u : Point (skewDim e + 1)) (b : Point (e * (e + e))) :
    incidenceChartLinear C i j u b =
      incidenceChartVector C i (segreColumn j b) (segreRow i b) u := by
  funext k
  cases k using Fin.cases <;>
    simp [incidenceChartLinear, incidenceChartTailLinear, incidenceChartVector,
      secondBlockLinear_apply, covectorPointLinear_apply, segreColumn, segreRow,
      firstPoint, secondPoint]
theorem incidenceCondition_mk_iff {e : ℕ} (C : SkewCoordinates e)
    (v : Point e) (p : Point (e + e)) (x : Point (skewDim e + 1))
    (hv : v ≠ 0) (hp : p ≠ 0) (hx : x ≠ 0) :
    incidenceCondition C (Projectivization.mk ℂ v hv) (Projectivization.mk ℂ p hp)
      (Projectivization.mk ℂ x hx) ↔
    ∃ t : ℂ, firstPoint p = t • v ∧ covectorOfPoint (secondPoint p) v = 0 ∧
      (x 0, C.decode (Fin.tail x)) ∈ incidenceFiber v t (covectorOfPoint (secondPoint p)) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ p hp
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  let α : ℂ := a
  let β : ℂ := b
  let γ : ℂ := c
  have hdrep : (Projectivization.mk ℂ v hv).rep = α • v := by
    simpa only [α, Units.smul_def] using ha.symm
  have hprep : (Projectivization.mk ℂ p hp).rep = β • p := by
    simpa only [β, Units.smul_def] using hb.symm
  have hxrep : (Projectivization.mk ℂ x hx).rep = γ • x := by
    simpa only [γ, Units.smul_def] using hc.symm
  let y : Module.Dual ℂ (Point e) := covectorOfPoint (secondPoint p)
  let D : alternatingForms (U := Point e) := C.decode (Fin.tail x)
  have hfirstp : firstPoint (β • p) = β • firstPoint p := by
    funext i
    simp [firstPoint, Pi.smul_apply]
  have hsecondp : secondPoint (β • p) = β • secondPoint p := by
    funext i
    simp [secondPoint, Pi.smul_apply]
  have hY : covectorOfPoint (secondPoint (β • p)) = β • y := by
    change pointCovectorLinear e (secondPoint (β • p)) = _
    rw [hsecondp]
    exact (pointCovectorLinear e).map_smul β (secondPoint p)
  have hx0 : (γ • x) 0 = γ * x 0 := by
    simp [Pi.smul_apply, smul_eq_mul]
  have hD : C.decode (Fin.tail (γ • x)) = γ • D := by
    have htail : Fin.tail (γ • x) = γ • Fin.tail x := by
      funext i
      change (γ • x) (Fin.succ i) = γ * x (Fin.succ i)
      simp [Pi.smul_apply, smul_eq_mul]
    rw [htail]
    exact C.decode.map_smul γ (Fin.tail x)
  have hYeval : (β • y) (α • v) = (α * β) * y v := by
    simp only [LinearMap.smul_apply, LinearMap.map_smul, smul_eq_mul]
    ring
  have hEvalScale :
      homogeneousEvaluation (α • v) (γ * x 0, γ • D) =
        (γ * x 0, (α * γ) • alternatingEvaluation v D) := by
    apply Prod.ext
    · rfl
    · change (γ • D).val (α • v) = (α * γ) • D.val v
      simp only [Submodule.coe_smul, LinearMap.smul_apply, LinearMap.map_smul,
        smul_smul, smul_eq_mul]
      congr 1
      ring
  have hα : α ≠ 0 := by simp [α]
  have hβ : β ≠ 0 := by simp [β]
  have hγ : γ ≠ 0 := by simp [γ]
  simp only [incidenceCondition]
  rw [hdrep, hprep, hxrep, hfirstp, hY, hx0, hD]
  constructor
  · rintro ⟨t₀, ht₀, hy₀, hmem₀⟩
    let t : ℂ := α * t₀ / β
    have ht : firstPoint p = t • v := by
      funext i
      have hcoord := congrFun ht₀ i
      dsimp [t]
      simp only [Pi.smul_apply, smul_eq_mul] at hcoord ⊢
      field_simp [hβ]
      linear_combination hcoord
    have hy : y v = 0 := by
      rw [hYeval] at hy₀
      exact (mul_eq_zero.mp hy₀).resolve_left (mul_ne_zero hα hβ)
    change homogeneousEvaluation (α • v) (γ * x 0, γ • D) ∈
      Submodule.span ℂ {(t₀, β • y)} at hmem₀
    rw [hEvalScale, Submodule.mem_span_singleton] at hmem₀
    rcases hmem₀ with ⟨s, hs⟩
    have hfst : γ * x 0 = s * t₀ := by
      have h := congrArg Prod.fst hs
      simpa [smul_eq_mul] using h.symm
    have hsnd : (α * γ) • alternatingEvaluation v D = s • (β • y) := by
      have h := congrArg Prod.snd hs
      simpa [smul_smul] using h.symm
    let r : ℂ := (α * γ)⁻¹ * s * β
    have hDspan : alternatingEvaluation v D = r • y := by
      have hαγ : α * γ ≠ 0 := mul_ne_zero hα hγ
      have h := congrArg (fun z : Module.Dual ℂ (Point e) => (α * γ)⁻¹ • z) hsnd
      simp only [smul_smul] at h
      rw [inv_mul_cancel₀ hαγ, one_smul] at h
      simpa [r, mul_assoc] using h
    have hfstspan : x 0 = r * t := by
      dsimp [r, t]
      field_simp [hα, hβ, hγ] at hfst ⊢
      linear_combination hfst
    have hfiber : (x 0, D) ∈ incidenceFiber v t y := by
      change (x 0, alternatingEvaluation v D) ∈ Submodule.span ℂ {(t, y)}
      rw [Submodule.mem_span_singleton]
      refine ⟨r, ?_⟩
      apply Prod.ext
      · change r * t = x 0
        exact hfstspan.symm
      · change r • y = alternatingEvaluation v D
        exact hDspan.symm
    exact ⟨t, ht, hy, hfiber⟩
  · rintro ⟨t, ht, hy, hfiber⟩
    let t₀ : ℂ := β * t / α
    have ht₀ : firstPoint (β • p) = t₀ • (α • v) := by
      calc
        firstPoint (β • p) = β • firstPoint p := hfirstp
        _ = β • (t • v) := by rw [ht]
        _ = (β * t) • v := by rw [smul_smul]
        _ = t₀ • (α • v) := by
          funext i
          dsimp [t₀]
          change β * t * v i = (β * t / α) * (α * v i)
          field_simp [hα]
    have hy₀ : (β • y) (α • v) = 0 := by
      rw [hYeval, hy]
      simp
    change (x 0, alternatingEvaluation v D) ∈ Submodule.span ℂ {(t, y)} at hfiber
    rw [Submodule.mem_span_singleton] at hfiber
    rcases hfiber with ⟨s, hs⟩
    have hfst : x 0 = s * t := by
      have h := congrArg Prod.fst hs
      simpa [smul_eq_mul] using h.symm
    have hsnd : alternatingEvaluation v D = s • y := by
      have h := congrArg Prod.snd hs
      simpa [smul_smul] using h.symm
    let r' : ℂ := α * γ * s / β
    have hscaled :
        (γ * x 0, (α * γ) • alternatingEvaluation v D) =
          r' • (t₀, β • y) := by
      apply Prod.ext
      · dsimp [r', t₀]
        rw [hfst]
        field_simp [hα, hβ, hγ]
      · rw [hsnd]
        dsimp [r']
        simp only [smul_smul]
        congr 1
        field_simp [hβ]
    have hmem₀ : homogeneousEvaluation (α • v) (γ * x 0, γ • D) ∈
        Submodule.span ℂ {(t₀, β • y)} := by
      rw [hEvalScale, Submodule.mem_span_singleton]
      exact ⟨r', hscaled.symm⟩
    exact ⟨t₀, ht₀, hy₀, hmem₀⟩
private theorem coordinateWedge_apply {e : ℕ} (C : SkewCoordinates e)
    (i : Fin e) (y : Point e) (v w : Point e) :
    ((C.decode (coordinateWedge C i y)).val v) w =
      v i * covectorOfPoint y w - covectorOfPoint y v * w i := by
  have h : C.decode (coordinateWedge C i y) = coordinateWedgeForm i
      (covectorOfPoint y) := by
    simp [coordinateWedge, pointCovectorLinear]
  have hval := congrArg Subtype.val h
  have happly := congrArg (fun B : BilinForm ℂ (Point e) => B v w) hval
  simpa [coordinateWedgeForm, BilinForm.linMulLin_apply,
    LinearMap.proj_apply] using happly
theorem incidenceChartVector_mem {e : ℕ} (C : SkewCoordinates e) (i : Fin e)
    (v : Point e) (p : Point (e + e)) (t : ℂ)
    (ht : firstPoint p = t • v) (hy : covectorOfPoint (secondPoint p) v = 0)
    (u : Point (skewDim e + 1)) :
    ((incidenceChartVector C i v p u) 0,
      C.decode (Fin.tail (incidenceChartVector C i v p u))) ∈
      incidenceFiber v t (covectorOfPoint (secondPoint p)) := by
  let y : Module.Dual ℂ (Point e) := covectorOfPoint (secondPoint p)
  let D₀ : alternatingForms (U := Point e) := C.decode (Fin.tail u)
  let q : Point e := pointOfCovector (D₀.val v)
  have hD₀ : D₀.val v v = 0 := D₀.2.self_eq_zero v
  have hq : covectorOfPoint q = D₀.val v := by
    exact covector_point_inverse (D₀.val v)
  have hEval : (C.decode (Fin.tail (incidenceChartVector C i v p u))).val v =
      (u 0 * v i) • y := by
    have hlin : alternatingEvaluation v
        (u 0 • C.decode (coordinateWedge C i (secondPoint p)) +
          v i • D₀ - C.decode (coordinateWedge C i q)) = (u 0 * v i) • y := by
      apply LinearMap.ext
      intro w
      change u 0 * ((C.decode (coordinateWedge C i (secondPoint p))).val v w) +
          v i * (D₀.val v w) -
          ((C.decode (coordinateWedge C i q)).val v w) =
        u 0 * v i * y w
      rw [coordinateWedge_apply, coordinateWedge_apply, hq]
      simp only [y]
      rw [hy, hD₀]
      ring
    have hdecode : C.decode (Fin.tail (incidenceChartVector C i v p u)) =
        u 0 • C.decode (coordinateWedge C i (secondPoint p)) +
          v i • D₀ - C.decode (coordinateWedge C i q) := by
      simp [incidenceChartVector, D₀, q]
    rw [hdecode]
    exact hlin
  have hfirst : (incidenceChartVector C i v p u) 0 = (u 0 * v i) * t := by
    simp only [incidenceChartVector, Fin.cons_zero]
    have hi := congrFun ht i
    simpa [Pi.smul_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
      congrArg (fun a : ℂ => u 0 * a) hi
  change homogeneousEvaluation v
      ((incidenceChartVector C i v p u) 0,
        C.decode (Fin.tail (incidenceChartVector C i v p u))) ∈
      Submodule.span ℂ {(t, y)}
  rw [Submodule.mem_span_singleton]
  refine ⟨u 0 * v i, ?_⟩
  have hpair : homogeneousEvaluation v
      ((incidenceChartVector C i v p u) 0,
        C.decode (Fin.tail (incidenceChartVector C i v p u))) =
      (u 0 * v i) • (t, y) := by
    apply Prod.ext
    · change (incidenceChartVector C i v p u) 0 = (u 0 * v i) * t
      rw [hfirst]
    · change alternatingEvaluation v
        (C.decode (Fin.tail (incidenceChartVector C i v p u))) = _
      exact hEval
  exact hpair.symm
theorem incidenceChartVector_surjective {e : ℕ} (C : SkewCoordinates e) (i : Fin e)
    (v : Point e) (p : Point (e + e)) (t : ℂ)
    (ht : firstPoint p = t • v) (hy : covectorOfPoint (secondPoint p) v = 0)
    (hvi : v i ≠ 0) (x : Point (skewDim e + 1))
    (hx : (x 0, C.decode (Fin.tail x)) ∈ incidenceFiber v t (covectorOfPoint (secondPoint p))) :
    ∃ u : Point (skewDim e + 1), incidenceChartVector C i v p u = x := by
  let y : Module.Dual ℂ (Point e) := covectorOfPoint (secondPoint p)
  let D : alternatingForms (U := Point e) := C.decode (Fin.tail x)
  change homogeneousEvaluation v (x 0, D) ∈ Submodule.span ℂ {(t, y)} at hx
  rw [Submodule.mem_span_singleton] at hx
  obtain ⟨q, hq⟩ := hx
  have hx0 : q * t = x 0 := by
    have h := congrArg Prod.fst hq
    change q * t = x 0 at h
    exact h
  have hDy : q • y = D.val v := by
    have h := congrArg Prod.snd hq
    simpa [homogeneousEvaluation, alternatingEvaluation] using h
  let a : ℂ := v i
  let u : Point (skewDim e + 1) := Fin.cons (q / a) (a⁻¹ • Fin.tail x)
  have hD₀ : C.decode (Fin.tail u) = a⁻¹ • D := by
    simp [u, D, a]
  have hEvalD₀ : (C.decode (Fin.tail u)).val v = a⁻¹ • (q • y) := by
    rw [hD₀]
    simp only [Submodule.coe_smul, LinearMap.smul_apply, LinearMap.map_smul]
    rw [hDy]
  have hpoint : pointOfCovector ((C.decode (Fin.tail u)).val v) =
      a⁻¹ • (q • secondPoint p) := by
    rw [hEvalD₀]
    change covectorPointLinear e (a⁻¹ • (q • y)) = _
    rw [(covectorPointLinear e).map_smul, (covectorPointLinear e).map_smul]
    simp only [y, covectorPointLinear_apply, point_covector_inverse]
  have hcorrection : coordinateWedge C i
      (pointOfCovector ((C.decode (Fin.tail u)).val v)) =
      a⁻¹ • (q • coordinateWedge C i (secondPoint p)) := by
    rw [hpoint]
    simp only [(coordinateWedge C i).map_smul]
  have htail : (q / a) • coordinateWedge C i (secondPoint p) +
      a • (a⁻¹ • Fin.tail x) -
        a⁻¹ • (q • coordinateWedge C i (secondPoint p)) = Fin.tail x := by
    ext k
    change (q / a) * (coordinateWedge C i (secondPoint p)) k +
      a * (a⁻¹ * Fin.tail x k) -
        a⁻¹ * (q * (coordinateWedge C i (secondPoint p)) k) = Fin.tail x k
    field_simp [a, hvi]
    ring
  refine ⟨u, ?_⟩
  ext k
  cases k using Fin.cases with
  | zero =>
      change (q / a) * firstPoint p i = x 0
      have hi : firstPoint p i = t * v i := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun ht i
      rw [hi]
      field_simp [a, hvi]
      linear_combination a * hx0
  | succ k =>
      change (q / a) • coordinateWedge C i (secondPoint p) k +
          a • (a⁻¹ • Fin.tail x) k -
            coordinateWedge C i
              (pointOfCovector ((C.decode (Fin.tail u)).val v)) k =
        Fin.tail x k
      rw [hcorrection]
      exact congrFun htail k
theorem incidenceCondition_flatClosure {e : ℕ} (C : SkewCoordinates e)
    (d : ProjectivePoint e) (p : ProjectivePoint (e + e)) (hp : p ∈ affineParameters e)
    (hdp : (d, p) ∈ resolutionPairs e) (x : ProjectivePoint (skewDim e + 1))
    (hx : incidenceCondition C d p x) :
    x ∈ (ProjectiveVariety.closure (affineEmbedding '' evaluationFlat C p)).points := by
  rcases hx with ⟨t, ht, hy, hfiber⟩
  let y : Module.Dual ℂ (Point e) := covectorOfPoint (secondPoint p.rep)
  let D : alternatingForms (U := Point e) := C.decode (Fin.tail x.rep)
  change homogeneousEvaluation d.rep (x.rep 0, D) ∈ Submodule.span ℂ {(t, y)} at hfiber
  rw [Submodule.mem_span_singleton] at hfiber
  obtain ⟨q, hq⟩ := hfiber
  have hfirst : q * t = x.rep 0 := by
    have h := congrArg Prod.fst hq
    change q * t = x.rep 0 at h
    exact h
  have hsecond : q • y = D.val d.rep := by
    have h := congrArg Prod.snd hq
    simpa [homogeneousEvaluation, alternatingEvaluation] using h
  have heval : D.val (firstPoint p.rep) = x.rep 0 • y := by
    calc
      D.val (firstPoint p.rep) = D.val (t • d.rep) := by rw [ht]
      _ = t • D.val d.rep := (D.val).map_smul t d.rep
      _ = t • (q • y) := by rw [hsecond]
      _ = (t * q) • y := by rw [smul_smul]
      _ = (q * t) • y := by congr 1 <;> ring
      _ = x.rep 0 • y := by rw [hfirst]
  rw [evaluationFlat_projectiveClosure C p hp]
  exact heval
theorem graph_incidenceCondition {e : ℕ} (C : SkewCoordinates e)
    (z : Point (skewDim e)) (v : Point e) (hv : v ≠ 0) :
    incidenceCondition C (Projectivization.mk ℂ v hv) (graphParameter C z v hv)
      (affineEmbedding z) := by
  let W : Point (e + e) := graphVector C z v
  let X : Point (skewDim e + 1) := Fin.cons (1 : ℂ) z
  have hW : W ≠ 0 := graphVector_ne_zero C z v hv
  have hxrep : X ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [X] using h0)
  have hsecond : secondPoint W = pointOfCovector ((C.decode z).val v) := by
    ext i
    change Fin.addCases v (pointOfCovector ((C.decode z).val v)) (Fin.natAdd e i) =
      pointOfCovector ((C.decode z).val v) i
    exact Fin.addCases_right (m := e) (n := e) (motive := fun _ => ℂ)
      (left := v) (right := pointOfCovector ((C.decode z).val v)) i
  have hy : covectorOfPoint (secondPoint W) v = 0 := by
    rw [hsecond, covector_point_inverse]
    exact (C.decode z).2.self_eq_zero v
  have hcov : covectorOfPoint (secondPoint W) = (C.decode z).val v := by
    rw [hsecond, covector_point_inverse]
  have hfiber :
      (X 0, C.decode (Fin.tail X)) ∈
        incidenceFiber v 1 (covectorOfPoint (secondPoint W)) := by
    change homogeneousEvaluation v (X 0, C.decode (Fin.tail X)) ∈
      Submodule.span ℂ {(1, covectorOfPoint (secondPoint W))}
    have hX0 : X 0 = 1 := by simp [X]
    have hXtail : Fin.tail X = z := by simp [X]
    rw [hX0, hXtail]
    change homogeneousEvaluation v (1, C.decode z) ∈
      Submodule.span ℂ {(1, covectorOfPoint (secondPoint W))}
    rw [Submodule.mem_span_singleton]
    refine ⟨1, ?_⟩
    simp [homogeneousEvaluation, alternatingEvaluation, hcov, smul_eq_mul]
  have hraw : incidenceCondition C
      (Projectivization.mk ℂ v hv) (Projectivization.mk ℂ W hW)
      (Projectivization.mk ℂ X hxrep) := by
    apply (incidenceCondition_mk_iff C v W X hv hW hxrep).2
    refine ⟨1, ?_, hy, hfiber⟩
    have hfirst : firstPoint W = v := by
      ext i
      simp [W, graphVector, firstPoint, joinPoints]
    simpa using hfirst
  simpa [W, X, graphParameter, affineEmbedding] using hraw
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.RulingPolynomialImages
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
def rulingPairPolynomials {e : ℕ} (C : SkewCoordinates e) :
    Fin (e * (e + e)) → Poly (skewDim e + e) :=
  fun k => MvPolynomial.X (Fin.natAdd (skewDim e) (finProdFinEquiv.symm k).1) *
    rulingGraphPolynomials C (finProdFinEquiv.symm k).2
def rulingTriplePolynomials {e : ℕ} (C : SkewCoordinates e) :
    Fin ((e * (e + e)) * (skewDim e + 1)) → Poly (skewDim e + e) :=
  fun k => rulingPairPolynomials C (finProdFinEquiv.symm k).1 *
    (Fin.cons (MvPolynomial.C 1 : Poly (skewDim e + e))
      (fun i : Fin (skewDim e) => MvPolynomial.X (Fin.castAdd e i)) :
      Fin (skewDim e + 1) → Poly (skewDim e + e)) (finProdFinEquiv.symm k).2
theorem eval_rulingPairPolynomials {e : ℕ} (C : SkewCoordinates e)
    (w : Point (skewDim e + e)) :
    (fun k => MvPolynomial.aeval w (rulingPairPolynomials C k)) =
      segreVector (secondPoint w) (graphVector C (firstPoint w) (secondPoint w)) := by
  funext k
  have hgraph := congrFun (eval_rulingGraphPolynomials C w) (finProdFinEquiv.symm k).2
  simpa only [rulingPairPolynomials, map_mul, MvPolynomial.aeval_X, segreVector,
    secondPoint] using congrArg (fun a : ℂ => w (Fin.natAdd (skewDim e)
      (finProdFinEquiv.symm k).1) * a) hgraph
theorem eval_rulingTriplePolynomials {e : ℕ} (C : SkewCoordinates e)
    (w : Point (skewDim e + e)) :
    (fun k => MvPolynomial.aeval w (rulingTriplePolynomials C k)) =
      segreVector (segreVector (secondPoint w) (graphVector C (firstPoint w) (secondPoint w)))
        (Fin.cons 1 (firstPoint w)) := by
  funext k
  let a := (finProdFinEquiv.symm k).1
  let b := (finProdFinEquiv.symm k).2
  change MvPolynomial.aeval w (rulingPairPolynomials C a *
    (Fin.cons (MvPolynomial.C 1 : Poly (skewDim e + e))
      (fun i : Fin (skewDim e) => MvPolynomial.X (Fin.castAdd e i)) :
      Fin (skewDim e + 1) → Poly (skewDim e + e)) b) = _
  rw [map_mul, congrFun (eval_rulingPairPolynomials C w) a]
  have hlast : MvPolynomial.aeval w
      ((Fin.cons (MvPolynomial.C 1 : Poly (skewDim e + e))
        (fun i : Fin (skewDim e) => MvPolynomial.X (Fin.castAdd e i)) :
        Fin (skewDim e + 1) → Poly (skewDim e + e)) b) =
      (Fin.cons (1 : ℂ) (firstPoint (n := skewDim e) (m := e) w) :
        Point (skewDim e + 1)) b := by
    cases b using Fin.cases <;> simp [firstPoint]
  rw [hlast]
  rfl
section Ruling
variable {e j N : ℕ} (C : SkewCoordinates e)
  (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
  (H : Poly (skewDim e)) (a : Fin e) (R : IsRulingIncidence C V Γ H a j N)
include R
theorem rulingPairPolynomials_nonzero (w : Point (skewDim e + e)) (hw : w ∈ Γ.points) :
    (fun k => MvPolynomial.aeval w (rulingPairPolynomials C k)) ≠ 0 := by
  have hv : secondPoint w ≠ 0 := by
    intro hzero
    have h := R.normalized w hw
    rw [hzero] at h
    exact zero_ne_one h
  rw [eval_rulingPairPolynomials]
  exact segreVector_ne_zero _ _ hv (graphVector_ne_zero C _ _ hv)
theorem rulingTriplePolynomials_nonzero (w : Point (skewDim e + e)) (hw : w ∈ Γ.points) :
    (fun k => MvPolynomial.aeval w (rulingTriplePolynomials C k)) ≠ 0 := by
  have hp := rulingPairPolynomials_nonzero C V Γ H a R w hw
  rw [eval_rulingPairPolynomials] at hp
  rw [eval_rulingTriplePolynomials]
  apply segreVector_ne_zero _ _ hp
  intro hz
  have h := congrFun hz 0
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using h)
end Ruling
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.NullFieldSupport
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
open LinearMap (BilinForm)
def splitParameterForm (K : Type*) [Field K] (e : ℕ) : BilinForm K (Fin (e + e) → K) :=
  ∑ i : Fin e,
    (BilinForm.linMulLin (LinearMap.proj (Fin.castAdd e i)) (LinearMap.proj (Fin.natAdd e i)) +
      BilinForm.linMulLin (LinearMap.proj (Fin.natAdd e i)) (LinearMap.proj (Fin.castAdd e i)))
theorem splitParameterForm_apply (K : Type*) [Field K] (e : ℕ) (x y : Fin (e + e) → K) :
    splitParameterForm K e x y = ∑ i : Fin e,
      (x (Fin.castAdd e i) * y (Fin.natAdd e i) +
        x (Fin.natAdd e i) * y (Fin.castAdd e i)) := by
  simp [splitParameterForm, LinearMap.sum_apply, BilinForm.linMulLin_apply]
theorem splitParameterForm_symm (K : Type*) [Field K] (e : ℕ) :
    (splitParameterForm K e).IsSymm := by
  constructor
  intro x y
  rw [splitParameterForm_apply, splitParameterForm_apply]
  apply Finset.sum_congr rfl
  intro i hi
  ring
theorem splitParameterForm_nondegenerate (K : Type*) [Field K] (e : ℕ) :
    (splitParameterForm K e).Nondegenerate := by
  have hleft : (splitParameterForm K e).SeparatingLeft := by
    intro x hx
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      have hcast_ne_nat : ∀ (k : Fin e), Fin.castAdd e k ≠ Fin.natAdd e j := by
        intro k h
        have hk := congrArg Fin.val h
        rw [Fin.val_castAdd, Fin.val_natAdd] at hk
        have : k.val < e := k.isLt
        omega
      have h1 := hx (fun l => if l = Fin.natAdd e j then (1 : K) else 0)
      rw [splitParameterForm_apply] at h1
      have hsum : ∑ k : Fin e,
          (x (Fin.castAdd e k) * (if Fin.natAdd e k = Fin.natAdd e j then (1 : K) else 0) +
           x (Fin.natAdd e k) * (if Fin.castAdd e k = Fin.natAdd e j then (1 : K) else 0)) =
          x (Fin.castAdd e j) := by
        rw [Finset.sum_eq_single j]
        · simp only [if_true, if_neg (hcast_ne_nat j), mul_one, mul_zero, add_zero]
        · intro k _ hkj
          have hkj_nat : Fin.natAdd e k ≠ Fin.natAdd e j := by
            intro h
            apply hkj
            have hk := congrArg Fin.val h
            rw [Fin.val_natAdd, Fin.val_natAdd] at hk
            ext
            omega
          simp only [if_neg hkj_nat, if_neg (hcast_ne_nat k), mul_zero, add_zero]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      rw [hsum] at h1
      exact h1
    · intro j
      have hnat_ne_cast : ∀ (k : Fin e), Fin.natAdd e k ≠ Fin.castAdd e j := by
        intro k h
        have hk := congrArg Fin.val h
        rw [Fin.val_natAdd, Fin.val_castAdd] at hk
        have : j.val < e := j.isLt
        omega
      have h1 := hx (fun l => if l = Fin.castAdd e j then (1 : K) else 0)
      rw [splitParameterForm_apply] at h1
      have hsum : ∑ k : Fin e,
          (x (Fin.castAdd e k) * (if Fin.natAdd e k = Fin.castAdd e j then (1 : K) else 0) +
           x (Fin.natAdd e k) * (if Fin.castAdd e k = Fin.castAdd e j then (1 : K) else 0)) =
          x (Fin.natAdd e j) := by
        rw [Finset.sum_eq_single j]
        · simp only [if_neg (hnat_ne_cast j), if_true, mul_zero, mul_one, zero_add]
        · intro k _ hkj
          have hkj_cast : Fin.castAdd e k ≠ Fin.castAdd e j := by
            intro h
            apply hkj
            have hk := congrArg Fin.val h
            rw [Fin.val_castAdd, Fin.val_castAdd] at hk
            ext
            omega
          simp only [if_neg (hnat_ne_cast k), if_neg hkj_cast, mul_zero, add_zero]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      rw [hsum] at h1
      exact h1
  refine ⟨hleft, ?_⟩
  intro y hy
  apply hleft
  intro x
  rw [(splitParameterForm_symm K e).eq]
  exact hy x
theorem splitParameterForm_derivation {K : Type*} [Field K] [Algebra ℂ K]
    (e : ℕ) (δ : Derivation ℂ K K) (x y : Fin (e + e) → K) :
    δ (splitParameterForm K e x y) =
      splitParameterForm K e (fun l => δ (x l)) y +
        splitParameterForm K e x (fun l => δ (y l)) := by
  rw [splitParameterForm_apply, splitParameterForm_apply, splitParameterForm_apply]
  simp only [map_sum, map_add, Derivation.leibniz, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem generic_null_tangent_derivation {e : ℕ} (X : AffineVariety (e + e))
    (hX : X.IsIrreducible) (g : Poly (e + e)) (hg : g ∉ X.ideal)
    (hnull : ∀ x ∈ X.points, MvPolynomial.aeval x g ≠ 0 →
      ∀ v ∈ X.tangentSpace x, parameterValue v = 0)
    (K : Type*) [Field K] [Algebra ℂ K] [Algebra (Poly (e + e) ⧸ X.ideal) K]
    [IsScalarTower ℂ (Poly (e + e) ⧸ X.ideal) K]
    [IsFractionRing (Poly (e + e) ⧸ X.ideal) K] (δ : Derivation ℂ K K) :
    splitParameterForm K e
      (fun l => δ (TrackD.coordinateFieldMap X.ideal K (MvPolynomial.X l)))
      (fun l => δ (TrackD.coordinateFieldMap X.ideal K (MvPolynomial.X l))) = 0 := by
  classical
  let φ := TrackD.coordinateFieldMap X.ideal K
  have hker : RingHom.ker φ = X.ideal := TrackD.coordinateFieldMap_kernel X.ideal K
  obtain ⟨q, nums, hq, hnums⟩ := TrackD.polynomial_common_denominator X.ideal K
    (Finset.univ : Finset (Fin (e + e))) (fun l => δ (φ (MvPolynomial.X l)))
  have hn : ∀ l, φ (nums l) = φ q * δ (φ (MvPolynomial.X l)) :=
    fun l => hnums l (Finset.mem_univ l)
  have ht : ∀ x ∈ X.points, (fun l => MvPolynomial.aeval x (nums l)) ∈ X.tangentSpace x := by
    intro x hx
    simp only [AffineVariety.tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
    intro f
    have hfmem : f.val ∈ RingHom.ker φ := by
      rw [hker]
      exact f.property
    have hf : φ f.val = 0 := RingHom.mem_ker.mp hfmem
    have hv : φ (TrackD.velocityPairing f.val nums) = 0 := by
      rw [TrackD.image_velocityPairing K φ δ q nums hn, hf, map_zero, mul_zero]
    have hi : TrackD.velocityPairing f.val nums ∈ X.ideal :=
      (SetLike.ext_iff.mp hker _).mp (RingHom.mem_ker.mpr hv)
    have heval0 : MvPolynomial.aeval x (TrackD.velocityPairing f.val nums) = 0 := hx _ hi
    simpa only [TrackD.eval_velocityPairing, MvPolynomial.aeval_eq_eval] using heval0
  let P : Poly (e + e) :=
    ∑ i : Fin e, nums (Fin.natAdd e i) * nums (Fin.castAdd e i)
  have hPvanish : ∀ x ∈ X.points, MvPolynomial.aeval x g ≠ 0 → MvPolynomial.aeval x P = 0 := by
    intro x hx hxg
    have hnullx := hnull x hx hxg (fun l => MvPolynomial.aeval x (nums l)) (ht x hx)
    simp only [parameterValue, covectorOfPoint, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, firstPoint, secondPoint,
      smul_eq_mul] at hnullx
    simp only [P, map_sum, map_mul]
    exact hnullx
  have hPI : P ∈ X.ideal := principal_open_vanishing X hX g P hg hPvanish
  have hP0 : φ P = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact hPI
  have hphiP : φ P = (φ q)^2 * ∑ i : Fin e,
      δ (φ (MvPolynomial.X (Fin.natAdd e i))) * δ (φ (MvPolynomial.X (Fin.castAdd e i))) := by
    calc
      φ P = ∑ i : Fin e, φ (nums (Fin.natAdd e i)) * φ (nums (Fin.castAdd e i)) := by
        simp only [P, map_sum, map_mul]
      _ = ∑ i : Fin e, (φ q * δ (φ (MvPolynomial.X (Fin.natAdd e i)))) *
          (φ q * δ (φ (MvPolynomial.X (Fin.castAdd e i)))) := by
        simp only [hn]
      _ = (φ q)^2 * ∑ i : Fin e,
          δ (φ (MvPolynomial.X (Fin.natAdd e i))) * δ (φ (MvPolynomial.X (Fin.castAdd e i))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [hphiP] at hP0
  have hq2_ne : (φ q)^2 ≠ 0 := pow_ne_zero 2 hq
  have hsum_zero : (∑ i : Fin e,
      δ (φ (MvPolynomial.X (Fin.natAdd e i))) * δ (φ (MvPolynomial.X (Fin.castAdd e i)))) = 0 := by
    exact (mul_eq_zero.mp hP0).resolve_left hq2_ne
  rw [splitParameterForm_apply]
  calc
    (∑ i : Fin e,
      (δ (φ (MvPolynomial.X (Fin.castAdd e i))) * δ (φ (MvPolynomial.X (Fin.natAdd e i))) +
       δ (φ (MvPolynomial.X (Fin.natAdd e i))) * δ (φ (MvPolynomial.X (Fin.castAdd e i))))) =
      2 * ∑ i : Fin e,
        δ (φ (MvPolynomial.X (Fin.natAdd e i))) * δ (φ (MvPolynomial.X (Fin.castAdd e i))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 2 * (0 : K) := by rw [hsum_zero]
    _ = 0 := mul_zero 2
theorem splitParameterForm_diagonal_complex {e : ℕ} (x : Point (e + e)) :
    splitParameterForm ℂ e x x = 2 * parameterValue x := by
  rw [splitParameterForm_apply]
  simp only [parameterValue, covectorOfPoint, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, firstPoint, secondPoint,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem splitParameterForm_baseChange {K : Type*} [Field K] [Algebra ℂ K]
    {e : ℕ} (x y : Point (e + e)) :
    splitParameterForm K e (fun l => algebraMap ℂ K (x l)) (fun l => algebraMap ℂ K (y l)) =
      algebraMap ℂ K (splitParameterForm ℂ e x y) := by
  rw [splitParameterForm_apply, splitParameterForm_apply]
  simp only [map_sum, map_add, map_mul]
theorem null_derivations_affine {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]
    (e : ℕ) (δ : Fin e → Derivation ℂ K K) (ξ : Fin (e + e) → K)
    (ι : Fin e → Fin (e + e))
    (hcomm : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    (hcoords : ∀ i j, δ i (ξ (ι j)) = if i = j then 1 else 0)
    (hconstants : ∀ x : K, (∀ i, δ i x = 0) → ∃ c : ℂ, algebraMap ℂ K c = x)
    (hnull : ∀ i j, splitParameterForm K e
      (fun l => δ i (ξ l)) (fun l => δ j (ξ l)) = 0) :
    ∃ a : Fin (e + e) → Fin e → ℂ, ∃ b : Fin (e + e) → ℂ,
      (∀ l i, algebraMap ℂ K (a l i) = δ i (ξ l)) ∧
      (∀ l, ξ l = algebraMap ℂ K (b l) +
        ∑ i, algebraMap ℂ K (a l i) * ξ (ι i)) := by
  classical
  have hH := commuting_derivation_null_hessian_zero e δ ξ ι
    (splitParameterForm K e) (splitParameterForm_nondegenerate K e)
    (splitParameterForm_symm K e)
    (fun i x y => splitParameterForm_derivation e (δ i) x y)
    hcomm hcoords hnull
  have hslopes : ∀ l i, ∃ c : ℂ, algebraMap ℂ K c = δ i (ξ l) :=
    fun l i => hconstants (δ i (ξ l)) (fun j => by
      rw [← hcomm]
      exact hH i j l)
  choose a ha using hslopes
  have hres : ∀ l j, δ j (ξ l - ∑ i, algebraMap ℂ K (a l i) * ξ (ι i)) = 0 := by
    intro l j
    simp only [map_sub, map_sum, Derivation.leibniz, Derivation.map_algebraMap,
      smul_eq_mul, hcoords, mul_ite, mul_one, mul_zero, add_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [ha l j]
    exact sub_self _
  choose b hb using fun l => hconstants
    (ξ l - ∑ i, algebraMap ℂ K (a l i) * ξ (ι i)) (hres l)
  refine ⟨a, b, ha, ?_⟩
  intro l
  have hbl := hb l
  linear_combination -hbl
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.NullProjectiveSupport
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
theorem aeval_smul_of_isHomogeneous {n D : ℕ} {f : Poly n} (hf : f.IsHomogeneous D) (c : ℂ)
    (x : Point n) : MvPolynomial.aeval (c • x) f = c ^ D * MvPolynomial.aeval x f := by
  have h := GenericFiber.aeval_scale_of_isWeightedHomogeneous (R := ℂ) (w := 1) hf x c
  have hfun : (fun s => c ^ (1 : Fin n → ℕ) s * x s) = c • x := by
    funext s
    simp
  rw [hfun] at h
  exact h
theorem differential_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Poly n) (x v : Point n) :
    differential (∑ i ∈ s, F i) x v = ∑ i ∈ s, differential (F i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      simp [differential]
  | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, differential_add, ih]
theorem differential_homogeneous_smul {n : ℕ} (F : Poly n) (d : ℕ) (hhom : F.IsHomogeneous d)
    (x v : Point n) (c : ℂ) (hc : c ≠ 0) (hdiff : differential F (c • x) v = 0) :
    differential F x v = 0 := by
  let P := lineRestriction x v F
  let Q := lineRestriction (c • x) (c • v) F
  have hPQ : Q = Polynomial.C (c ^ d) * P := by
    have hsub : Q - Polynomial.C (c ^ d) * P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hall : {t : ℂ | Polynomial.IsRoot (Q - Polynomial.C (c ^ d) * P) t} = Set.univ := by
        apply Set.eq_univ_of_forall
        intro t
        change Polynomial.eval t (Q - Polynomial.C (c ^ d) * P) = 0
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        rw [eval_lineRestriction, eval_lineRestriction]
        have hsmul : c • x + t • (c • v) = c • (x + t • v) := by
          calc
            c • x + t • (c • v) = c • x + (t * c) • v := by rw [smul_smul]
            _ = c • x + (c * t) • v := by rw [mul_comm t c]
            _ = c • x + c • (t • v) := by rw [smul_smul]
            _ = c • (x + t • v) := (smul_add c x (t • v)).symm
        rw [hsmul, aeval_smul_of_isHomogeneous hhom]
        ring
      rw [hall]
      exact Set.infinite_univ
    exact sub_eq_zero.mp hsub
  have hQcoeff : Q.coeff 1 = (Polynomial.C (c ^ d) * P).coeff 1 := by rw [hPQ]
  rw [Polynomial.coeff_C_mul, coeff_one_lineRestriction, coeff_one_lineRestriction] at hQcoeff
  have hQlin : differential F (c • x) (c • v) = c * differential F (c • x) v := by
    simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, Pi.smul_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hQlin, hdiff, mul_zero] at hQcoeff
  have hpow : c ^ d ≠ 0 := pow_ne_zero d hc
  exact (mul_eq_zero.mp hQcoeff.symm).resolve_left hpow
theorem projective_cone_tangent_scaling {n : ℕ} (Y : ProjectiveVariety n)
    (x : Point n) (c : ℂ) (hc : c ≠ 0) :
    Y.affineCone.tangentSpace (c • x) = Y.affineCone.tangentSpace x := by
  have hle : ∀ (y : Point n) (a : ℂ) (ha : a ≠ 0),
      Y.affineCone.tangentSpace (a • y) ≤ Y.affineCone.tangentSpace y := by
    intro y a ha v hv
    simp only [AffineVariety.tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
    intro f
    have hfsum : differential f.val y v =
        ∑ d ∈ Finset.range (f.val.totalDegree + 1),
          differential (MvPolynomial.homogeneousComponent d f.val) y v := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f.val]
      exact differential_sum _ _ y v
    rw [hfsum]
    apply Finset.sum_eq_zero
    intro d hd
    have hFmem : MvPolynomial.homogeneousComponent d f.val ∈ Y.ideal :=
      MvPolynomial.homogeneousComponent_mem_of_mem Y.isHomogeneous f.property d
    have hdiff_zero := hv ⟨MvPolynomial.homogeneousComponent d f.val, hFmem⟩
    exact differential_homogeneous_smul (MvPolynomial.homogeneousComponent d f.val) d
      (MvPolynomial.homogeneousComponent_isHomogeneous d f.val) y v a ha hdiff_zero
  apply le_antisymm (hle x c hc)
  have hinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hle_inv := hle (c • x) c⁻¹ hinv
  rw [inv_smul_smul₀ hc] at hle_inv
  exact hle_inv
theorem projective_null_tangent_open {e D : ℕ} (Y : ProjectiveVariety (e + e))
    (g : Poly (e + e)) (hD : 0 < D) (hhom : g.IsHomogeneous D)
    (hnull : ∀ p ∈ Y.points, MvPolynomial.aeval p.rep g ≠ 0 →
      ∀ v ∈ Y.affineCone.tangentSpace p.rep, parameterValue v = 0) :
    ∀ x ∈ Y.affineCone.points, MvPolynomial.aeval x g ≠ 0 →
      ∀ v ∈ Y.affineCone.tangentSpace x, parameterValue v = 0 := by
  intro x hxcone hxg v hv
  have hxne : x ≠ 0 := by
    rintro rfl
    have hzero : MvPolynomial.aeval (0 : Point (e + e)) g = 0 := by
      have hsmul := aeval_smul_of_isHomogeneous hhom (0 : ℂ) (0 : Point (e + e))
      simp only [zero_smul, zero_pow hD.ne', zero_mul] at hsmul
      exact hsmul
    exact hxg hzero
  let p : ProjectivePoint (e + e) := Projectivization.mk ℂ x hxne
  have hpY : p ∈ Y.points := (Y.mem_points_mk_iff x hxne).mpr hxcone
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hxne
  have hrep : p.rep = (u : ℂ) • x := by simpa only [Units.smul_def] using hu.symm
  have hu0 : (u : ℂ) ≠ 0 := Units.ne_zero u
  have hgrep : MvPolynomial.aeval p.rep g ≠ 0 := by
    rw [hrep, aeval_smul_of_isHomogeneous hhom]
    exact mul_ne_zero (pow_ne_zero D hu0) hxg
  have hnullp := hnull p hpY hgrep
  have hscale := projective_cone_tangent_scaling Y x (u : ℂ) hu0
  rw [← hrep] at hscale
  rw [← hscale] at hv
  exact hnullp v hv
theorem linearProjectivePlane_cone_ideal {n : ℕ} (L : Submodule ℂ (Point n))
    (hL : ∃ x ∈ L, x ≠ 0) :
    (linearProjectivePlane L).ideal = MvPolynomial.vanishingIdeal ℂ (L : Set (Point n)) := by
  classical
  let T : Set (ProjectivePoint n) := {p | ∃ x ∈ L, ∃ hx : x ≠ 0, Projectivization.mk ℂ x hx = p}
  have hTnonempty : T.Nonempty := by
    obtain ⟨x, hxL, hx0⟩ := hL
    exact ⟨Projectivization.mk ℂ x hx0, ⟨x, hxL, hx0, rfl⟩⟩
  change (ProjectiveVariety.closure T).ideal = MvPolynomial.vanishingIdeal ℂ (L : Set (Point n))
  apply le_antisymm
  · intro f hf
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]
      have h0cone := zero_mem_projective_cone T hTnonempty
      exact h0cone f hf
    · have hrep : x ∈ ProjectiveVariety.nonzeroRepresentatives T := by
        refine ⟨hx0, ?_⟩
        exact ⟨x, hx, hx0, rfl⟩
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf) x hrep
  · intro f hf
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    rintro v ⟨hv0, ⟨x, hxL, hx0, hmk⟩⟩
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ v x hv0 hx0).mp hmk.symm
    have hvL : v ∈ L := by
      rw [← hu]
      change (u : ℂ) • x ∈ L
      exact Submodule.smul_mem L (u : ℂ) hxL
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf) v hvL
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.NullConeRigidity
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
theorem null_cone_coordinate_linear {e : ℕ} (he : 0 < e)
    (Y : ProjectiveVariety (e + e)) (hY : Y.IsIrreducible) (hdim : Y.dimension = e - 1)
    (K : Type*) [Field K] [Algebra ℂ K] [CharZero K]
    [Algebra (Poly (e + e) ⧸ Y.ideal) K]
    [IsScalarTower ℂ (Poly (e + e) ⧸ Y.ideal) K]
    [IsFractionRing (Poly (e + e) ⧸ Y.ideal) K]
    (ι : Fin e → Fin (e + e)) (δ : Fin e → Derivation ℂ K K)
    (hcomm : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    (hcoords : ∀ i j, δ i (TrackD.coordinateFieldMap Y.ideal K (MvPolynomial.X (ι j))) =
      if i = j then 1 else 0)
    (hconstants : ∀ x : K, (∀ i, δ i x = 0) → ∃ c : ℂ, algebraMap ℂ K c = x)
    (hnull : ∀ i j, splitParameterForm K e
      (fun l => δ i (TrackD.coordinateFieldMap Y.ideal K (MvPolynomial.X l)))
      (fun l => δ j (TrackD.coordinateFieldMap Y.ideal K (MvPolynomial.X l))) = 0) :
    ∃ L : Submodule ℂ (Point (e + e)), IsMaximalIsotropic L ∧ Y = linearProjectivePlane L := by
  classical
  let φ := TrackD.coordinateFieldMap Y.ideal K
  let ξ : Fin (e + e) → K := fun l => φ (MvPolynomial.X l)
  obtain ⟨a, b, ha, hξ⟩ := null_derivations_affine e δ ξ ι hcomm hcoords hconstants hnull
  have hker : RingHom.ker φ = Y.ideal := TrackD.coordinateFieldMap_kernel Y.ideal K
  have hφC (c : ℂ) : φ (MvPolynomial.C c) = algebraMap ℂ K c := φ.commutes c
  let F : Fin (e + e) → Poly (e + e) := fun l =>
    MvPolynomial.X l - ∑ i, MvPolynomial.C (a l i) * MvPolynomial.X (ι i) - MvPolynomial.C (b l)
  have hFI : ∀ l, F l ∈ Y.ideal := by
    intro l
    rw [← hker]
    apply RingHom.mem_ker.mpr
    simp only [F, map_sub, map_sum, map_mul, hφC]
    change ξ l - ∑ i, algebraMap ℂ K (a l i) * ξ (ι i) - algebraMap ℂ K (b l) = 0
    linear_combination hξ l
  have hYclosure : ProjectiveVariety.closure Y.points = Y := by
    apply ProjectiveVariety.ext
    exact Y.vanishingIdeal_points
  have h0 : (0 : Point (e + e)) ∈ Y.affineCone.points := by
    have h := zero_mem_projective_cone Y.points (ProjectiveFamily.irreducible_points_nonempty Y hY)
    rwa [hYclosure] at h
  have hb0 : ∀ l, b l = 0 := by
    intro l
    have h := h0 (F l) (hFI l)
    have hneg : -(b l) = 0 := by simpa [F] using h
    exact neg_eq_zero.mp hneg
  have hacoords : ∀ k i, a (ι k) i = if i = k then 1 else 0 := by
    intro k i
    apply (algebraMap ℂ K).injective
    rw [ha, hcoords]
    split_ifs <;> simp
  let col : Fin e → Point (e + e) := fun i l => a l i
  let A : Point e →ₗ[ℂ] Point (e + e) :=
    { toFun := fun c => ∑ i, c i • col i
      map_add' := by intro c d; simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intro t c; simp [Pi.smul_apply, smul_smul, Finset.smul_sum] }
  have hAcoords : ∀ c k, A c (ι k) = c k := by
    intro c k
    change (∑ i, c i • col i) (ι k) = c k
    simp [col, hacoords, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hAinj : Function.Injective A := by
    intro c d h
    funext k
    have hk := congrFun h (ι k)
    simpa only [hAcoords] using hk
  let L := LinearMap.range A
  have hLdim : Module.finrank ℂ L = e := by
    rw [LinearMap.finrank_range_of_inj hAinj, Module.finrank_fin_fun]
  have hcolnull : ∀ i j, splitParameterForm ℂ e (col i) (col j) = 0 := by
    intro i j
    apply (algebraMap ℂ K).injective
    rw [map_zero, ← splitParameterForm_baseChange]
    simp only [col, ha]
    exact hnull i j
  have hLnull : ∀ x ∈ L, parameterValue x = 0 := by
    intro x hx
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hx
    have hpolar : splitParameterForm ℂ e (A c) (A c) = 0 := by
      change splitParameterForm ℂ e (∑ i, c i • col i) (∑ j, c j • col j) = 0
      simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hcolnull]
    rw [splitParameterForm_diagonal_complex] at hpolar
    exact (mul_eq_zero.mp hpolar).resolve_left (by norm_num)
  have hXL : Y.affineCone.points ⊆ (L : Set (Point (e + e))) := by
    intro x hx
    apply LinearMap.mem_range.mpr
    refine ⟨fun i => x (ι i), ?_⟩
    funext l
    have h := hx (F l) (hFI l)
    have heq : x l = ∑ i, a l i * x (ι i) := by
      apply sub_eq_zero.mp
      simpa [F, hb0] using h
    change (∑ i, x (ι i) • col i) l = x l
    rw [heq]
    simp [Finset.sum_apply, Pi.smul_apply, col, smul_eq_mul, mul_comm]
  let W := AffineVariety.closure (L : Set (Point (e + e)))
  have hplane : {x | ∃ t : Point e, x = (0 : Point (e + e)) + A t} =
      (L : Set (Point (e + e))) := by
    ext x
    simp [L, LinearMap.mem_range, eq_comm]
  have hWprime : W.IsIrreducible := by
    have h := vanishingIdeal_affineLinearImage_prime (0 : Point (e + e)) A
    rw [hplane] at h
    exact h
  have hWdim : W.dimension = e := by
    have h := Request.affine_linear_principal_open_dimension (0 : Point (e + e)) A hAinj
      (1 : Poly (e + e)) 0 (by simp)
    have hset : {x | ∃ t : Point e, x = (0 : Point (e + e)) + A t ∧
        MvPolynomial.aeval x (1 : Poly (e + e)) ≠ 0} = (L : Set (Point (e + e))) := by
      simpa using hplane
    rw [hset] at h
    exact h
  have hconeDim : Y.affineCone.dimension = e := by
    rw [Y.dimension_cone (ProjectiveFamily.irreducible_points_nonempty Y hY), hdim]
    omega
  have hsub : Y.affineCone.Subvariety W :=
    (AffineVariety.subvariety_iff_points_subset _ _).mpr
      (hXL.trans (AffineVariety.subset_closure _))
  letI : W.ideal.IsPrime := hWprime
  letI : Y.ideal.IsPrime := hY
  have hEq : W.ideal = Y.ideal :=
    Request.affine_prime_same_dimension_eq W.ideal Y.ideal hsub hWdim hconeDim
  have hLne : ∃ x ∈ L, x ≠ 0 := by
    letI : Nontrivial L := Module.nontrivial_of_finrank_pos (by rw [hLdim]; exact he)
    obtain ⟨x, hx⟩ := exists_ne (0 : L)
    refine ⟨x.val, x.property, ?_⟩
    intro hx0
    exact hx (Subtype.ext hx0)
  refine ⟨L, ⟨hLdim, hLnull⟩, ?_⟩
  apply ProjectiveVariety.ext
  rw [linearProjectivePlane_cone_ideal L hLne]
  exact hEq.symm
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.FlatEndpointSupport
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open LinearMap (BilinForm)
theorem evaluationFlat_affine_coordinates {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (hp : p ∈ affineParameters e) :
    ∃ b : Point (skewDim e), ∃ φ : Point (flatDim e) →ₗ[ℂ] Point (skewDim e),
      Function.Injective φ ∧ evaluationFlat C p = {z | ∃ t, z = b + φ t} := by
  let v := firstPoint p.rep
  let y := covectorOfPoint (secondPoint p.rep)
  have hv : v ≠ 0 := hp.2
  have hy : y v = 0 := hp.1
  obtain ⟨D, hD, hDv⟩ := alternating_evaluation_surjective v hv y hy
  let z0 := C.decode.symm ⟨D, hD⟩
  have hz0 : z0 ∈ evaluationFlat C p := by
    change (C.decode z0).val v = y
    simpa [z0] using hDv
  let E : Point (skewDim e) →ₗ[ℂ] Module.Dual ℂ (Point e) :=
    (alternatingEvaluation v).comp C.decode.toLinearMap
  let K := LinearMap.ker E
  have hKdim : Module.finrank ℂ K = flatDim e := by
    have hEq := (C.decode.ofSubmodule' (LinearMap.ker (alternatingEvaluation v))).finrank_eq
    change Module.finrank ℂ K =
      Module.finrank ℂ (LinearMap.ker (alternatingEvaluation v)) at hEq
    rw [hEq, alternatingEvaluation_kernel_finrank v hv, Module.finrank_fin_fun]
    rfl
  let b : Module.Basis (Fin (flatDim e)) ℂ K := (Module.finBasis ℂ K).reindex (finCongr hKdim)
  let kEquiv : K ≃ₗ[ℂ] Point (flatDim e) := b.equivFun
  let φ : Point (flatDim e) →ₗ[ℂ] Point (skewDim e) :=
    K.subtype.comp kEquiv.symm.toLinearMap
  refine ⟨z0, φ, ?_, ?_⟩
  · exact Subtype.val_injective.comp kEquiv.symm.injective
  · ext z
    constructor
    · intro hz
      have hEz : E z = y := hz
      have hE0 : E z0 = y := hz0
      have hk : z - z0 ∈ K := by
        rw [LinearMap.mem_ker, map_sub, hEz, hE0, sub_self]
      let k : K := ⟨z - z0, hk⟩
      refine ⟨kEquiv k, ?_⟩
      have hφ : φ (kEquiv k) = z - z0 := by simp [φ, k]
      rw [hφ]
      abel
    · rintro ⟨t, rfl⟩
      have hk : E (φ t) = 0 := (kEquiv.symm t).property
      change E (z0 + φ t) = y
      rw [map_add, hk, add_zero]
      exact hz0
theorem evaluationFlat_closure_dimension {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (hp : p ∈ affineParameters e) :
    (AffineVariety.closure (evaluationFlat C p)).dimension = flatDim e := by
  obtain ⟨b, φ, hφ, hset⟩ := evaluationFlat_affine_coordinates C p hp
  have hdim := Request.affine_linear_principal_open_dimension b φ hφ (1 : Poly (skewDim e))
    0 (by simp)
  simpa [hset] using hdim
theorem alternating_common_radical_zero {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (hdim : 2 ≤ Module.finrank ℂ U) (w : U)
    (hw : ∀ D : BilinForm ℂ U, D.IsAlt → D w = 0) : w = 0 := by
  by_contra hw0
  let S := Submodule.span ℂ {w}
  have hAnn : S.dualAnnihilator = ⊥ := by
    apply bot_unique
    intro y hy
    have hyw : y w = 0 := (Submodule.mem_dualAnnihilator _).mp hy w
      (Submodule.mem_span_singleton_self _)
    obtain ⟨D, hD, hDw⟩ := alternating_evaluation_surjective w hw0 y hyw
    have hy0 : y = 0 := hDw.symm.trans (hw D hD)
    simpa [hy0]
  have hspan : Module.finrank ℂ S = 1 := by
    exact finrank_span_singleton hw0
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  rw [hAnn, finrank_bot, hspan] at hsum
  omega
theorem alternating_kernel_common_radical {e : ℕ} (he : 3 ≤ e)
    (v w : Point e) (hv : v ≠ 0)
    (hw : ∀ D : BilinForm ℂ (Point e), D.IsAlt → D v = 0 → D w = 0) :
    w ∈ Submodule.span ℂ {v} := by
  let S := Submodule.span ℂ {v}
  have hSv : S.mkQ v = 0 := by
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact Submodule.mem_span_singleton_self _
  have hdim : 2 ≤ Module.finrank ℂ (Point e ⧸ S) := by
    have hsum := Submodule.finrank_quotient_add_finrank (R := ℂ) (M := Point e) S
    have hspan : Module.finrank ℂ S = 1 := finrank_span_singleton hv
    rw [hspan, Module.finrank_fin_fun] at hsum
    omega
  have hquot : S.mkQ w = 0 := by
    apply alternating_common_radical_zero hdim
    intro D hD
    let D' := D.compl₁₂ S.mkQ S.mkQ
    have hAlt : D'.IsAlt := fun x => hD (S.mkQ x)
    have hDv : D' v = 0 := by
      ext x
      simp [D', hSv]
    have hDw := hw D' hAlt hDv
    apply LinearMap.ext
    intro x
    obtain ⟨u, rfl⟩ := S.mkQ_surjective x
    exact LinearMap.congr_fun hDw u
  have hmem : w ∈ LinearMap.ker S.mkQ := LinearMap.mem_ker.mpr hquot
  simpa only [Submodule.ker_mkQ] using hmem
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.FlatIdentificationSupport
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open LinearMap (BilinForm)
theorem affine_linear_fiber_closed {n m : ℕ} (E : Point n →ₗ[ℂ] Point m) (y : Point m) :
    (AffineVariety.closure {z | E z = y}).points = {z | E z = y} := by
  apply Set.Subset.antisymm ?_ (AffineVariety.subset_closure _)
  intro z hz
  let ψ : AffineProjection n m := ⟨E, 0⟩
  funext i
  let f : Poly n := ψ.pullback (MvPolynomial.X i - MvPolynomial.C (y i))
  have hf : f ∈ (AffineVariety.closure {z | E z = y}).ideal := by
    intro x hx
    change E x = y at hx
    change MvPolynomial.aeval x (ψ.pullback _) = 0
    rw [AffineProjection.eval_pullback]
    simp [AffineProjection.apply, ψ, hx]
  have heq := hz f hf
  rw [AffineProjection.eval_pullback] at heq
  simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at heq
  have heq' : E z i - y i = 0 := by simpa [AffineProjection.apply, ψ] using heq
  exact sub_eq_zero.mp heq'
theorem evaluationFlat_closed {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) :
    (AffineVariety.closure (evaluationFlat C p)).points = evaluationFlat C p := by
  let E : Point (skewDim e) →ₗ[ℂ] Point e :=
    (covectorPointLinear e).comp ((alternatingEvaluation (firstPoint p.rep)).comp C.decode.toLinearMap)
  have hset : evaluationFlat C p = {z | E z = secondPoint p.rep} := by
    ext z
    constructor
    · intro hz
      change pointOfCovector ((C.decode z).val (firstPoint p.rep)) = secondPoint p.rep
      rw [hz, point_covector_inverse]
    · intro hz
      have heq := congrArg covectorOfPoint hz
      change covectorOfPoint (pointOfCovector ((C.decode z).val (firstPoint p.rep))) =
        covectorOfPoint (secondPoint p.rep) at heq
      change (C.decode z).val (firstPoint p.rep) = covectorOfPoint (secondPoint p.rep)
      rwa [covector_point_inverse] at heq
  rw [hset]
  exact affine_linear_fiber_closed E _
theorem evaluationFlat_parameter_injective {e : ℕ} (C : SkewCoordinates e) (he : 3 ≤ e)
    (p q : ProjectivePoint (e + e)) (hp : p ∈ affineParameters e)
    (hq : q ∈ affineParameters e) (hsub : evaluationFlat C p ⊆ evaluationFlat C q) : p = q := by
  let v := firstPoint p.rep
  let w := firstPoint q.rep
  let y := covectorOfPoint (secondPoint p.rep)
  let η := covectorOfPoint (secondPoint q.rep)
  obtain ⟨b, φ, hφ, hset⟩ := evaluationFlat_affine_coordinates C p hp
  have hbp : b ∈ evaluationFlat C p := by rw [hset]; exact ⟨0, by simp⟩
  have hbq : b ∈ evaluationFlat C q := hsub hbp
  have hwv : w ∈ Submodule.span ℂ {v} := by
    apply alternating_kernel_common_radical he v w hp.2
    intro D hD hDv
    let zD := C.decode.symm ⟨D, hD⟩
    have hzDp : b + zD ∈ evaluationFlat C p := by
      change (C.decode (b + zD)).val v = y
      rw [map_add, Submodule.coe_add, LinearMap.add_apply]
      have hDz : (C.decode zD).val = D := by simp [zD]
      rw [hDz, hDv, add_zero]
      exact hbp
    have hzDq : b + zD ∈ evaluationFlat C q := hsub hzDp
    change (C.decode (b + zD)).val w = η at hzDq
    have heq : (C.decode b).val w + D w = η := by simpa [zD] using hzDq
    have hbq' : (C.decode b).val w = η := hbq
    rw [hbq'] at heq
    exact add_left_cancel (heq.trans (add_zero η).symm)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hwv
  have hw : w = t • v := ht.symm
  have hη : η = t • y := by
    calc
      η = (C.decode b).val w := hbq.symm
      _ = t • ((C.decode b).val v) := by rw [hw, map_smul]
      _ = t • y := by rw [show (C.decode b).val v = y from hbp]
  have hsecond : secondPoint q.rep = t • secondPoint p.rep := by
    have h := congrArg pointOfCovector hη
    simpa only [η, y, point_covector_inverse, pointOfCovector_smul] using h
  have hrep : q.rep = t • p.rep := by
    calc
      q.rep = joinPoints w (secondPoint q.rep) := (joinPoints_eta q.rep).symm
      _ = joinPoints (t • v) (t • secondPoint p.rep) := by rw [hw, hsecond]
      _ = t • p.rep := by rw [joinPoints_smul, joinPoints_eta]
  symm
  rw [← Projectivization.mk_rep q, ← Projectivization.mk_rep p]
  exact (Projectivization.mk_eq_mk_iff' ℂ q.rep p.rep q.rep_nonzero p.rep_nonzero).mpr
    ⟨t, hrep.symm⟩
theorem carrier_eq_evaluationFlat_closure {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (hp : p ∈ affineParameters e)
    (V : AffineVariety (skewDim e)) (hV : V.IsIrreducible)
    (hdim : V.dimension = flatDim e) (hsub : evaluationFlat C p ⊆ V.points) :
    V = AffineVariety.closure (evaluationFlat C p) := by
  let W := AffineVariety.closure (evaluationFlat C p)
  letI : V.ideal.IsPrime := hV
  letI : W.ideal.IsPrime := evaluationFlat_vanishingIdeal_prime C p hp
  have hle : V.ideal ≤ W.ideal := by
    intro f hf z hz
    exact hsub hz f hf
  apply AffineVariety.ext
  exact Request.affine_prime_same_dimension_eq V.ideal W.ideal hle hdim
    (evaluationFlat_closure_dimension C p hp)
theorem same_dimension_carrier_unique_parameter {e : ℕ} (C : SkewCoordinates e) (he : 3 ≤ e)
    (V : AffineVariety (skewDim e)) (hV : V.IsIrreducible) (hdim : V.dimension = flatDim e)
    (p q : ProjectivePoint (e + e)) (hp : p ∈ affineParameters e)
    (hq : q ∈ affineParameters e) (hVp : evaluationFlat C p ⊆ V.points)
    (hVq : evaluationFlat C q ⊆ V.points) : p = q := by
  apply evaluationFlat_parameter_injective C he p q hp hq
  have hqeq := carrier_eq_evaluationFlat_closure C q hq V hV hdim hVq
  rw [hqeq, evaluationFlat_closed] at hVp
  exact hVp
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackE.DirectionFibers
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace Reduction
variable {d : ℕ}
theorem mem_line_of_radialProjection_eq (p q r : RPoint d)
    (hq : cplx q ≠ cplx p) (hr : cplx r ≠ cplx p)
    (h : radialProjection (cplx p) (cplx r) hr =
      radialProjection (cplx p) (cplx q) hq) :
    r ∈ affineSpan ℝ {p, q} := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ
    (cplx r - cplx p) (cplx q - cplx p) (sub_ne_zero.mpr hr) (sub_ne_zero.mpr hq)).mp h
  have hreal : a.re • (q - p) = r - p := by
    ext i
    have hi := congrArg Complex.re (congrFun ha i)
    simpa [cplx, PiLp.smul_apply, PiLp.sub_apply, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re] using hi
  have hm := smul_vsub_vadd_mem_affineSpan_pair a.re p q
  simpa only [vsub_eq_sub, vadd_eq_add, hreal, sub_add_cancel] using hm
open Classical in
def directionFiber (T : Finset (RPoint d)) (p : RPoint d) (z : ProjectivePoint d) :
    Finset (RPoint d) :=
  T.filter fun q => ∃ h : cplx q ≠ cplx p, radialProjection (cplx p) (cplx q) h = z
open Classical in
theorem card_directionFiber_le (P T : Finset (RPoint d)) (p : RPoint d)
    (z : ProjectivePoint d) (H : ℝ) (hH : 0 ≤ H) (hT : T ⊆ P)
    (hlight : ∀ q ∈ T, ((P.filter (· ∈ affineSpan ℝ {p, q})).card : ℝ) ≤ H) :
    ((directionFiber T p z).card : ℝ) ≤ H := by
  classical
  by_cases hne : (directionFiber T p z).Nonempty
  · obtain ⟨q, hq⟩ := hne
    obtain ⟨hqT, hqc, hqz⟩ := Finset.mem_filter.mp hq
    have hsubset : directionFiber T p z ⊆ P.filter (· ∈ affineSpan ℝ {p, q}) := by
      intro r hr
      obtain ⟨hrT, hrc, hrz⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hT hrT,
        mem_line_of_radialProjection_eq p q r hqc hrc (hrz.trans hqz.symm)⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsubset)).trans (hlight q hqT)
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    simpa only [hempty, Finset.card_empty, Nat.cast_zero] using hH
open Classical in
theorem card_partners_on_finite_directions_le (P T : Finset (RPoint d)) (p : RPoint d)
    (F : Finset (ProjectivePoint d)) (H : ℝ) (hH : 0 ≤ H) (hT : T ⊆ P)
    (hlight : ∀ q ∈ T, ((P.filter (· ∈ affineSpan ℝ {p, q})).card : ℝ) ≤ H)
    (hcover : ∀ q ∈ T, ∃ h : cplx q ≠ cplx p,
      radialProjection (cplx p) (cplx q) h ∈ F) :
    (T.card : ℝ) ≤ H * F.card := by
  classical
  have hsubset : T ⊆ F.biUnion (directionFiber T p) := by
    intro q hq
    obtain ⟨hc, hz⟩ := hcover q hq
    exact Finset.mem_biUnion.mpr ⟨radialProjection (cplx p) (cplx q) hc, hz,
      Finset.mem_filter.mpr ⟨hq, hc, rfl⟩⟩
  calc
    (T.card : ℝ) ≤ ((F.biUnion (directionFiber T p)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsubset)
    _ ≤ ∑ z ∈ F, ((directionFiber T p z).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := F) (t := directionFiber T p))
    _ ≤ ∑ _ ∈ F, H := Finset.sum_le_sum fun z _ =>
      card_directionFiber_le P T p z H hH hT hlight
    _ = H * F.card := by simp [mul_comm]
open Classical in
theorem card_partners_on_finite_directions_le_degree (P T : Finset (RPoint d))
    (p : RPoint d) (F : Finset (ProjectivePoint d)) (H degree : ℝ)
    (hH : 0 ≤ H) (hT : T ⊆ P)
    (hlight : ∀ q ∈ T, ((P.filter (· ∈ affineSpan ℝ {p, q})).card : ℝ) ≤ H)
    (hcover : ∀ q ∈ T, ∃ h : cplx q ≠ cplx p,
      radialProjection (cplx p) (cplx q) h ∈ F)
    (hdegree : (F.card : ℝ) ≤ degree) :
    (T.card : ℝ) ≤ H * degree :=
  (card_partners_on_finite_directions_le P T p F H hH hT hlight hcover).trans
    (mul_le_mul_of_nonneg_left hdegree hH)
end Reduction
end
end DistinctDistances
end
