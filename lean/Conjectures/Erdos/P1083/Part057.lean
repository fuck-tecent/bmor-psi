import Mathlib
import Conjectures.Erdos.P1083.Part050

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackB.TripleRankChart
noncomputable section
namespace DistinctDistances.TrackB
namespace TripleRankRoute
noncomputable section
open scoped BigOperators
local instance ddLocal885x6z0 (R : Type*) {M : Type*} [CommSemiring R] {σ : Type*} (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
noncomputable local instance : AddRightCancelMonoid (Fin 3 →₀ ℕ) :=
  { (inferInstance : AddMonoid (Fin 3 →₀ ℕ)) with add_right_cancel := fun _ _ _ h => add_right_cancel h }
section Chart
variable {e : ℕ} (C : SkewCoordinates e) (Γ : AffineVariety (skewDim e + e))
  (H : Poly (skewDim e))
def hval (c : Fin e → ℂ) (d : Point e) (ξ : Point (skewDim e + 1)) (k : Fin e) : ℂ :=
  (C.decode (Fin.tail ξ)).val d (Pi.single k 1) - ξ 0 * c k * ∑ j, c j * d j
theorem eval_genH (c : Fin e → ℂ) (d : Point e) (p : Point (e + e))
    (ξ : Point (skewDim e + 1)) (k : Fin e) :
    MvPolynomial.aeval (tj d p ξ) (genH C c k) = hval C c d ξ k := by
  unfold genH genQ hval
  simp only [map_sub, map_mul, map_sum, MvPolynomial.aeval_C, eval_ptVar, eval_dirVar,
    eval_dForm, Algebra.algebraMap_self, RingHom.id_apply]
theorem eval_genQ (c : Fin e → ℂ) (d : Point e) (p : Point (e + e))
    (ξ : Point (skewDim e + 1)) :
    MvPolynomial.aeval (tj d p ξ) (genQ (e := e) c) = ∑ j, c j * d j := by
  unfold genQ
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, eval_dirVar, Algebra.algebraMap_self,
    RingHom.id_apply]
theorem tpoly_ext (f g : TPoly e)
    (h : ∀ (d : Point e) (p : Point (e + e)) (ξ : Point (skewDim e + 1)),
      MvPolynomial.aeval (tj d p ξ) f = MvPolynomial.aeval (tj d p ξ) g) : f = g := by
  apply MvPolynomial.funext
  intro w
  let b : Point (e + (e + e)) := fun j => w (Fin.castAdd (skewDim e + 1) j)
  let xi : Point (skewDim e + 1) := fun a => w (Fin.natAdd (e + (e + e)) a)
  let d : Point e := fun i => b (Fin.castAdd (e + e) i)
  let p : Point (e + e) := fun j => b (Fin.natAdd e j)
  have hw : w = tj d p xi := by
    funext a
    refine Fin.addCases (fun bl => ?_) (fun kr => ?_) a
    · refine Fin.addCases (fun dl => ?_) (fun pr => ?_) bl
      · simp [tj, joinPoints, d, b]
      · simp [tj, joinPoints, p, b]
    · simp [tj, joinPoints, xi]
  rw [hw]
  simp only [← MvPolynomial.aeval_eq_eval]
  exact h d p xi
def psiHom (c : Fin e → ℂ) (i : Fin e) (K : Finset (Fin e)) : TPoly e →ₐ[ℂ] TPoly e :=
  MvPolynomial.aeval (fun a : Fin (e + (e + e) + (skewDim e + 1)) =>
    Fin.addCases (fun b => MvPolynomial.X (Fin.castAdd (skewDim e + 1) b))
      (fun k : Fin (skewDim e + 1) => Fin.cases (dirVar i * ptVar 0)
        (fun kk => dirVar i * ptVar (Fin.succ kk) -
          ∑ k' ∈ K, MvPolynomial.C (alphaC C i kk k') * genH C c k') k) a)
def psiVec (c : Fin e → ℂ) (i : Fin e) (K : Finset (Fin e)) (d : Point e)
    (ξ : Point (skewDim e + 1)) : Point (skewDim e + 1) :=
  Fin.cons (d i * ξ 0) (d i • Fin.tail ξ - ∑ k' ∈ K, (hval C c d ξ k') •
    C.decode.symm (anchAlt (LinearMap.proj i) (LinearMap.proj k')))
theorem psi_eval (c : Fin e → ℂ) (i : Fin e) (K : Finset (Fin e)) (d : Point e)
    (p : Point (e + e)) (ξ : Point (skewDim e + 1)) (f : TPoly e) :
    MvPolynomial.aeval (tj d p ξ) (psiHom C c i K f) =
      MvPolynomial.aeval (tj d p (psiVec C c i K d ξ)) f := by
  unfold psiHom
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  congr 1
  funext a
  refine Fin.addCases (fun b => ?_) (fun k => ?_) a
  · simp [tj, joinPoints]
  · refine Fin.cases ?_ (fun kk => ?_) k
    · simp only [Fin.addCases_right, Fin.cases_zero, map_mul, eval_dirVar, eval_ptVar]
      simp [tj, joinPoints, psiVec]
    · simp only [Fin.addCases_right, Fin.cases_succ, map_sub, map_mul, map_sum,
        MvPolynomial.aeval_C, eval_dirVar, eval_ptVar, eval_genH, Algebra.algebraMap_self,
        RingHom.id_apply]
      simp [tj, joinPoints, psiVec, alphaC, Fin.tail, Finset.sum_apply, mul_comm]
theorem hval_psiVec (c : Fin e → ℂ) (i : Fin e) (K : Finset (Fin e)) (d : Point e)
    (ξ : Point (skewDim e + 1)) (k : Fin e) :
    hval C c d (psiVec C c i K d ξ) k = d i * hval C c d ξ k -
      ∑ k' ∈ K, hval C c d ξ k' *
        (d i * (if k' = k then 1 else 0) - d k' * (if i = k then 1 else 0)) := by
  have htail : Fin.tail (psiVec C c i K d ξ) = d i • Fin.tail ξ - ∑ k' ∈ K,
      (hval C c d ξ k') • C.decode.symm (anchAlt (LinearMap.proj i) (LinearMap.proj k')) := by
    funext k; simp [psiVec, Fin.tail]
  have h0 : psiVec C c i K d ξ 0 = d i * ξ 0 := by simp [psiVec]
  have hk : hval C c d ξ k = (C.decode (Fin.tail ξ)).val d (Pi.single k 1) -
      ξ 0 * c k * ∑ j, c j * d j := rfl
  rw [show hval C c d (psiVec C c i K d ξ) k =
      (C.decode (Fin.tail (psiVec C c i K d ξ))).val d (Pi.single k 1) -
        psiVec C c i K d ξ 0 * c k * ∑ j, c j * d j from rfl, htail, h0, hk]
  simp only [map_sub, map_smul, map_sum, LinearEquiv.apply_symm_apply, Submodule.coe_sub,
    Submodule.coe_smul, Submodule.coe_sum, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul]
  simp only [anchAlt, IncidenceLocal.anchoredForm, LinearMap.sub_apply,
    LinearMap.BilinForm.linMulLin_apply, LinearMap.proj_apply, Pi.single_apply]
  ring
theorem psi_genH_ne (c : Fin e → ℂ) (i : Fin e) (K : Finset (Fin e)) (k : Fin e) (hk : k ≠ i) :
    psiHom C c i K (genH C c k) = if k ∈ K then 0 else dirVar i * genH C c k := by
  apply tpoly_ext
  intro d p ξ
  rw [psi_eval, eval_genH, hval_psiVec]
  have hs : (∑ k' ∈ K, hval C c d ξ k' *
      (d i * (if k' = k then 1 else 0) - d k' * (if i = k then 1 else 0))) =
      if k ∈ K then hval C c d ξ k * d i else 0 := by
    rw [← Finset.sum_ite_eq' K k (fun k' => hval C c d ξ k' * d i)]
    apply Finset.sum_congr rfl
    intro k' _
    have hik : ¬ i = k := fun h => hk h.symm
    simp only [hik, if_false, mul_zero, sub_zero]
    split_ifs <;> ring
  rw [hs]
  by_cases hkK : k ∈ K
  · simp only [hkK, if_true, map_zero]
    ring
  · simp only [hkK, if_false, map_mul, eval_dirVar, eval_genH]
    ring
theorem psi_genH_self (c : Fin e → ℂ) (i : Fin e) (K : Finset (Fin e)) :
    psiHom C c i K (genH C c i) = ∑ l ∈ insert i K, dirVar l * genH C c l := by
  apply tpoly_ext
  intro d p ξ
  rw [psi_eval, eval_genH, hval_psiVec]
  simp only [map_sum, map_mul, eval_dirVar, eval_genH, ite_true, mul_one]
  have hs : (∑ k' ∈ K, hval C c d ξ k' *
      (d i * (if k' = i then 1 else 0) - d k')) =
      (if i ∈ K then hval C c d ξ i * d i else 0) - ∑ k' ∈ K, d k' * hval C c d ξ k' := by
    rw [← Finset.sum_ite_eq' K i (fun k' => hval C c d ξ k' * d i), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k' _
    split_ifs <;> ring
  rw [hs]
  by_cases hiK : i ∈ K
  · rw [Finset.insert_eq_of_mem hiK, if_pos hiK]
    ring
  · rw [Finset.sum_insert hiK, if_neg hiK]
    ring
theorem psi_genH_univ_self (c : Fin e → ℂ) (i : Fin e) :
    psiHom C c i Finset.univ (genH C c i) = -(ptVar (e := e) 0 * (genQ (e := e) c) ^ 2) := by
  rw [psi_genH_self, Finset.insert_eq_of_mem (Finset.mem_univ i), sum_dir_genH]
theorem psi_x0 (c : Fin e → ℂ) (i : Fin e) (K : Finset (Fin e)) :
    psiHom C c i K (ptVar 0) = dirVar i * ptVar 0 := by
  simp [psiHom, ptVar]
theorem base_mem_of_fix (φ : TPoly e →ₐ[ℂ] TPoly e)
    (hφ : ∀ b : Fin (e + (e + e)), φ (MvPolynomial.X (Fin.castAdd (skewDim e + 1) b)) =
      MvPolynomial.X (Fin.castAdd (skewDim e + 1) b))
    (f : TPoly e) (hf : f ∈ baseIdeal C Γ H) : φ f ∈ baseIdeal C Γ H := by
  have hcomp : φ.comp (MvPolynomial.rename (Fin.castAdd (skewDim e + 1))) =
      MvPolynomial.rename (Fin.castAdd (skewDim e + 1)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [hφ]
  have hle : baseIdeal C Γ H ≤ (baseIdeal C Γ H).comap φ := by
    unfold baseIdeal
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    simp only [Ideal.mem_comap]
    have := congrArg (fun χ : Poly (e + (e + e)) →ₐ[ℂ] TPoly e => χ g) hcomp
    simp only [AlgHom.comp_apply] at this
    rw [this]
    exact Ideal.mem_map_of_mem _ hg
  exact hle hf
theorem fix_genQ (φ : TPoly e →ₐ[ℂ] TPoly e)
    (hφ : ∀ b : Fin (e + (e + e)), φ (MvPolynomial.X (Fin.castAdd (skewDim e + 1) b)) =
      MvPolynomial.X (Fin.castAdd (skewDim e + 1) b)) (c : Fin e → ℂ) :
    φ (genQ (e := e) c) = genQ (e := e) c := by
  unfold genQ dirVar
  simp only [map_sum, map_mul, MvPolynomial.algHom_C, hφ]
  rfl
theorem psi_fix (c : Fin e → ℂ) (i : Fin e) (K : Finset (Fin e)) (b : Fin (e + (e + e))) :
    psiHom C c i K (MvPolynomial.X (Fin.castAdd (skewDim e + 1) b)) =
      MvPolynomial.X (Fin.castAdd (skewDim e + 1) b) := by
  simp [psiHom]
theorem scale_fix (i : Fin e) (b : Fin (e + (e + e))) :
    scaleHom i (MvPolynomial.X (Fin.castAdd (skewDim e + 1) b)) =
      MvPolynomial.X (Fin.castAdd (skewDim e + 1) b) := by
  simp [scaleHom]
theorem rho_fix (i : Fin e) (b : Fin (e + (e + e))) :
    rhoHom C i (MvPolynomial.X (Fin.castAdd (skewDim e + 1) b)) =
      MvPolynomial.X (Fin.castAdd (skewDim e + 1) b) := by
  simp [rhoHom]
theorem psi_scale_sub_mem (c : Fin e → ℂ) (i : Fin e) (K : Finset (Fin e)) (f : TPoly e) :
    scaleHom i f - psiHom C c i K f ∈ Ideal.span (genH C c '' (K : Set (Fin e))) := by
  apply algHom_sub_mem
  intro a
  refine Fin.addCases (fun b => ?_) (fun k => ?_) a
  · simp [scaleHom, psiHom]
  · refine Fin.cases ?_ (fun kk => ?_) k
    · simp [scaleHom, psiHom, ptVar]
    · simp only [scaleHom, psiHom, MvPolynomial.aeval_X, Fin.addCases_right, Fin.cases_succ]
      have : dirVar i * MvPolynomial.X (Fin.natAdd (e + (e + e)) kk.succ) -
          (dirVar i * ptVar kk.succ -
            ∑ k' ∈ K, MvPolynomial.C (alphaC C i kk k') * genH C c k') =
          ∑ k' ∈ K, MvPolynomial.C (alphaC C i kk k') * genH C c k' := by
        simp [ptVar]
      rw [this]
      apply Ideal.sum_mem
      intro k' hk'
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k', hk', rfl⟩)
theorem torsion_of_pieces (J J' : Ideal (TPoly e))
    (hJ' : J'.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule ℂ (tw e))) (i : Fin e)
    (h : ∀ (s t u : ℕ) (f : TPoly e), f ∈ piece e s t u → f ∈ J' →
      ∃ N : ℕ, dirVar i ^ N * f ∈ J) :
    ∀ f ∈ J', ∃ N : ℕ, dirVar i ^ N * f ∈ J := by
  classical
  intro f hf
  let 𝒜 := MvPolynomial.weightedHomogeneousSubmodule ℂ (tw e)
  rw [← DirectSum.sum_support_decompose 𝒜 f]
  apply Finset.sum_induction _ (fun g => ∃ N : ℕ, dirVar i ^ N * g ∈ J)
  · rintro a b ⟨N1, h1⟩ ⟨N2, h2⟩
    refine ⟨N1 + N2, ?_⟩
    rw [mul_add, pow_add]
    apply J.add_mem
    · rw [mul_comm (dirVar i ^ N1), mul_assoc]
      exact J.mul_mem_left _ h1
    · rw [mul_assoc]
      exact J.mul_mem_left _ h2
  · exact ⟨0, by simp⟩
  · intro d _
    have hcomp : (DirectSum.decompose 𝒜 f d : TPoly e) ∈ J' :=
      (Ideal.IsHomogeneous.mem_iff 𝒜 hJ').mp hf d
    have hdeg : d = HilbertMulti.tripleDegree (d 0) (d 1) (d 2) := by
      apply Finsupp.ext; intro j; fin_cases j <;> simp [HilbertMulti.tripleDegree]
    have h𝒜 : 𝒜 d = piece e (d 0) (d 1) (d 2) := by
      show 𝒜 d = 𝒜 (HilbertMulti.tripleDegree (d 0) (d 1) (d 2))
      congr 1
    have hpiece : (DirectSum.decompose 𝒜 f d : TPoly e) ∈ piece e (d 0) (d 1) (d 2) :=
      h𝒜 ▸ (DirectSum.decompose 𝒜 f d).2
    exact h _ _ _ _ hpiece hcomp
theorem rho_kernel_le (i : Fin e) (g : TPoly e) (hg : g ∈ kernelIdeal C Γ H) :
    rhoHom C i g ∈ baseIdeal C Γ H := by
  rw [mem_baseIdeal_iff]
  intro b hb ξ
  obtain ⟨d, p, hd, hp, hB, rfl⟩ := hb
  have hpair : joinPoints d p ∈ pairRepresentatives (liftedParameterBase C Γ H) :=
    ⟨d, p, hd, hp, hB, rfl⟩
  change MvPolynomial.aeval (tj d p ξ) (rhoHom C i g) = 0
  rw [rho_eval]
  have hle : kernelIdeal C Γ H ≤ MvPolynomial.vanishingIdeal ℂ
      {w | ∃ ξ' : Point (skewDim e + 1), ξ' 0 = 0 ∧ (C.decode (Fin.tail ξ')).val d = 0 ∧
        w = tj d p ξ'} := by
    apply sup_le
    apply sup_le
    · intro g hg
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro _ ⟨ξ', _, _, rfl⟩
      exact (mem_baseIdeal_iff C Γ H g).mp hg _ hpair ξ'
    · rw [Ideal.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_iff]
      rintro _ ⟨ξ', h0, _, rfl⟩
      change MvPolynomial.aeval (tj d p ξ') (ptVar 0) = 0
      rw [eval_ptVar]
      exact h0
    · rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_iff]
      rintro _ ⟨ξ', _, hk, rfl⟩
      change MvPolynomial.aeval (tj d p ξ') (dForm C k) = 0
      rw [eval_dForm, hk]
      rfl
  have := MvPolynomial.mem_vanishingIdeal_iff.mp (hle hg) _
    ⟨rhoVec C i d ξ, by simp [rhoVec], rho_kernel C i d ξ, rfl⟩
  exact this
theorem torsion_JK_qsq' (c : Fin e → ℂ)
    (hc : ∀ g : Poly (e + (e + e)),
      (∑ k, MvPolynomial.C (c k) * MvPolynomial.X (Fin.castAdd (e + e) k)) * g ∈
        MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)) →
      g ∈ MvPolynomial.vanishingIdeal ℂ
        (pairRepresentatives (liftedParameterBase C Γ H)))
    (f : TPoly e) (hf : f ∈ (kernelIdeal C Γ H).colon {genQ (e := e) c ^ 2}) (i : Fin e) :
    ∃ N : ℕ, dirVar (e := e) i ^ N * f ∈ kernelIdeal C Γ H := by
  refine torsion_of_pieces _ _ (HilbertMulti.homogeneous_colon (tw e) _
    (kernelIdeal_hom C Γ H) (genQ_sq_hom (e := e) c)) i ?_ f hf
  intro s t u f hpiece hf
  refine ⟨u, ?_⟩
  rw [← scaleHom_eq i f s t u hpiece]
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
  have h1 := rho_kernel_le C Γ H i _ hf
  rw [map_mul, map_pow, fix_genQ _ (rho_fix C i) c] at h1
  have hρ : rhoHom C i f ∈ baseIdeal C Γ H := by
    have hcol : rhoHom C i f ∈ (baseIdeal C Γ H).colon {genQ (e := e) c ^ 2} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      exact h1
    rwa [base_colon_qsq_eq C Γ H c hc] at hcol
  have hsplit : scaleHom i f = (scaleHom i f - rhoHom C i f) + rhoHom C i f := by ring
  rw [hsplit]
  apply Ideal.add_mem
  · have hle : Ideal.span {ptVar (e := e) 0} ⊔ Ideal.span (Set.range (dForm C)) ≤
        kernelIdeal C Γ H := sup_le (le_sup_of_le_left le_sup_right) le_sup_right
    exact hle (scale_sub_rho_mem C i f)
  · exact Ideal.mem_sup_left (Ideal.mem_sup_left hρ)
theorem span_genH_le_Jh2 (c : Fin e → ℂ) (K : Finset (Fin e)) :
    Ideal.span (genH C c '' (K : Set (Fin e))) ≤ defJh2 C Γ H c := by
  rw [Ideal.span_le]
  rintro _ ⟨k, _, rfl⟩
  exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩))
theorem torsion_finish_Jh2 (c : Fin e → ℂ) (i : Fin e) (f : TPoly e) (s t u : ℕ)
    (hpiece : f ∈ piece e s t u)
    (h : dirVar i * psiHom C c i Finset.univ f ∈ defJh2 C Γ H c) :
    dirVar i ^ (u + 1) * f ∈ defJh2 C Γ H c := by
  have hsub : scaleHom i f - psiHom C c i Finset.univ f ∈ defJh2 C Γ H c :=
    span_genH_le_Jh2 C Γ H c Finset.univ (psi_scale_sub_mem C c i Finset.univ f)
  have heq : dirVar i ^ (u + 1) * f = dirVar i * (scaleHom i f - psiHom C c i Finset.univ f) +
      dirVar i * psiHom C c i Finset.univ f := by
    rw [scaleHom_eq i f s t u hpiece]
    ring
  rw [heq]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hsub) h
theorem torsion_Jh_colon_x0' (c : Fin e → ℂ) (f : TPoly e)
    (hf : f ∈ (defJh C Γ H c).colon {ptVar (e := e) 0}) (i : Fin e) :
    ∃ N : ℕ, dirVar (e := e) i ^ N * f ∈ defJh2 C Γ H c := by
  refine torsion_of_pieces _ _ (HilbertMulti.homogeneous_colon (tw e) _
    (defJh_hom C Γ H c) (ptVar_hom (e := e) 0)) i ?_ f hf
  intro s t u f hpiece hf
  refine ⟨u + 1, torsion_finish_Jh2 C Γ H c i f s t u hpiece ?_⟩
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
  have hle : defJh C Γ H c ≤ (baseIdeal C Γ H ⊔
      Ideal.span {ptVar (e := e) 0 * genQ (e := e) c ^ 2}).comap (psiHom C c i Finset.univ) := by
    apply sup_le
    · intro g hg
      exact Ideal.mem_sup_left (base_mem_of_fix C Γ H _ (psi_fix C c i _) g hg)
    · rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      by_cases hk : k = i
      · subst hk
        rw [psi_genH_univ_self]
        exact neg_mem (Ideal.mem_sup_right (Ideal.subset_span rfl))
      · rw [psi_genH_ne C c i _ k hk, if_pos (Finset.mem_univ k)]
        exact zero_mem _
  have hx := hle hf
  rw [Ideal.mem_comap, map_mul, psi_x0] at hx
  obtain ⟨B, hB, G', hG', hsum⟩ := Submodule.mem_sup.mp hx
  obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton'.mp hG'
  have hx0 : ptVar (e := e) 0 * (dirVar i * psiHom C c i Finset.univ f - G * genQ (e := e) c ^ 2) ∈
      baseIdeal C Γ H := by
    have : ptVar (e := e) 0 * (dirVar i * psiHom C c i Finset.univ f - G * genQ (e := e) c ^ 2) =
        B := by linear_combination -hsum
    rw [this]
    exact hB
  have hmem : dirVar i * psiHom C c i Finset.univ f - G * genQ (e := e) c ^ 2 ∈
      baseIdeal C Γ H :=
    X_mul_mem (MvPolynomial.vanishingIdeal ℂ (pairRepresentatives (liftedParameterBase C Γ H)))
      (0 : Fin (skewDim e + 1)) _ hx0
  have heq : dirVar i * psiHom C c i Finset.univ f =
      (dirVar i * psiHom C c i Finset.univ f - G * genQ (e := e) c ^ 2) +
        G * genQ (e := e) c ^ 2 := by ring
  rw [heq]
  apply Ideal.add_mem
  · exact Ideal.mem_sup_left (Ideal.mem_sup_left hmem)
  · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
theorem torsion_Jh2_colon_x0' (c : Fin e → ℂ) (f : TPoly e)
    (hf : f ∈ (defJh2 C Γ H c).colon {ptVar (e := e) 0}) (i : Fin e) :
    ∃ N : ℕ, dirVar (e := e) i ^ N * f ∈ defJh2 C Γ H c := by
  refine torsion_of_pieces _ _ (HilbertMulti.homogeneous_colon (tw e) _
    (defJh2_hom C Γ H c) (ptVar_hom (e := e) 0)) i ?_ f hf
  intro s t u f hpiece hf
  refine ⟨u + 1, torsion_finish_Jh2 C Γ H c i f s t u hpiece ?_⟩
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
  have hbase2 : baseIdeal C Γ H ⊔ Ideal.span {genQ (e := e) c ^ 2} =
      Ideal.map (MvPolynomial.rename (Fin.castAdd (skewDim e + 1)))
        (MvPolynomial.vanishingIdeal ℂ (pairRepresentatives (liftedParameterBase C Γ H)) ⊔
          Ideal.span {pairQ0 (e := e) c ^ 2}) := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_pow, rename_pairQ0]
    rfl
  have hle : defJh2 C Γ H c ≤ (baseIdeal C Γ H ⊔
      Ideal.span {genQ (e := e) c ^ 2}).comap (psiHom C c i Finset.univ) := by
    apply sup_le
    · apply sup_le
      · intro g hg
        exact Ideal.mem_sup_left (base_mem_of_fix C Γ H _ (psi_fix C c i _) g hg)
      · rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_comap]
        by_cases hk : k = i
        · subst hk
          rw [psi_genH_univ_self]
          exact neg_mem (Ideal.mem_sup_right
            (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
        · rw [psi_genH_ne C c i _ k hk, if_pos (Finset.mem_univ k)]
          exact zero_mem _
    · rw [Ideal.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, Ideal.mem_comap]
      rw [map_pow, fix_genQ _ (psi_fix C c i _) c]
      exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hx := hle hf
  rw [Ideal.mem_comap, map_mul, psi_x0, hbase2] at hx
  have hx0 : ptVar (e := e) 0 * (dirVar i * psiHom C c i Finset.univ f) ∈
      Ideal.map (MvPolynomial.rename (Fin.castAdd (skewDim e + 1)))
        (MvPolynomial.vanishingIdeal ℂ (pairRepresentatives (liftedParameterBase C Γ H)) ⊔
          Ideal.span {pairQ0 (e := e) c ^ 2}) := by
    have : ptVar (e := e) 0 * (dirVar i * psiHom C c i Finset.univ f) =
        psiHom C c i Finset.univ f * (dirVar i * ptVar 0) := by ring
    rw [this]
    exact hx
  have hmem := X_mul_mem _ (0 : Fin (skewDim e + 1)) _ hx0
  rw [← hbase2] at hmem
  have hle2 : baseIdeal C Γ H ⊔ Ideal.span {genQ (e := e) c ^ 2} ≤ defJh2 C Γ H c :=
    sup_le (le_sup_of_le_left le_sup_left) le_sup_right
  exact hle2 hmem
theorem hval_cons (c : Fin e → ℂ) (d : Point e) (a : ℂ) (ω : alternatingForms (U := Point e))
    (k : Fin e) :
    hval C c d (Fin.cons a (C.decode.symm ω)) k =
      ω.val d (Pi.single k 1) - a * c k * ∑ j, c j * d j := by
  unfold hval
  simp [Fin.tail_cons]
theorem anchAlt_apply (i l : Fin e) (d : Point e) (k : Fin e) :
    (anchAlt (LinearMap.proj i) (LinearMap.proj l)).val d (Pi.single k 1) =
      d i * (if l = k then 1 else 0) - d l * (if i = k then 1 else 0) := by
  simp only [anchAlt, IncidenceLocal.anchoredForm, LinearMap.sub_apply,
    LinearMap.BilinForm.linMulLin_apply, LinearMap.proj_apply, Pi.single_apply]
theorem fiber_genH_ne (c : Fin e → ℂ) (i k : Fin e) (hk : k ≠ i) (d : Point e) (hdi : d i ≠ 0) :
    ∃ ξ : Point (skewDim e + 1), hval C c d ξ k ≠ 0 := by
  refine ⟨Fin.cons 0 (C.decode.symm (anchAlt (LinearMap.proj i) (LinearMap.proj k))), ?_⟩
  rw [hval_cons, anchAlt_apply]
  simp [Ne.symm hk, hdi]
theorem fiber_sum_genH (c : Fin e → ℂ) (i : Fin e) (K' : Finset (Fin e)) (hiK : i ∈ K')
    (d : Point e) (hdi : d i ≠ 0) (hq : (∑ j, c j * d j) ≠ 0) :
    ∃ ξ : Point (skewDim e + 1), (∑ l ∈ K', d l * hval C c d ξ l) ≠ 0 := by
  classical
  by_cases hout : ∃ l, l ∉ K' ∧ d l ≠ 0
  · obtain ⟨l, hlK, hdl⟩ := hout
    refine ⟨Fin.cons 0 (C.decode.symm (anchAlt (LinearMap.proj i) (LinearMap.proj l))), ?_⟩
    have hterm : ∀ j ∈ K', d j * hval C c d
        (Fin.cons 0 (C.decode.symm (anchAlt (LinearMap.proj i) (LinearMap.proj l)))) j =
        if i = j then -(d l * d i) else 0 := by
      intro j hj
      rw [hval_cons, anchAlt_apply]
      have hlj : ¬ l = j := fun h => hlK (h ▸ hj)
      by_cases hij : i = j
      · subst hij; simp [hlj]; ring
      · simp [hlj, hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq K' i (fun _ => -(d l * d i)), if_pos hiK]
    exact neg_ne_zero.mpr (mul_ne_zero hdl hdi)
  · push Not at hout
    refine ⟨Fin.cons 1 (C.decode.symm 0), ?_⟩
    have hterm : ∀ j ∈ K', d j * hval C c d (Fin.cons 1 (C.decode.symm 0)) j =
        -((∑ j, c j * d j) * (c j * d j)) := by
      intro j _
      rw [hval_cons]
      simp
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hfull : (∑ j ∈ K', c j * d j) = ∑ j, c j * d j := by
      rw [← Finset.sum_subset (Finset.subset_univ K')]
      intro j _ hj
      rw [hout j hj, mul_zero]
    rw [hfull]
    exact neg_ne_zero.mpr (mul_ne_zero hq hq)
theorem domain_step (c : Fin e → ℂ)
    (hc : ∀ g : Poly (e + (e + e)),
      (∑ k, MvPolynomial.C (c k) * MvPolynomial.X (Fin.castAdd (e + e) k)) * g ∈
        MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)) →
      g ∈ MvPolynomial.vanishingIdeal ℂ
        (pairRepresentatives (liftedParameterBase C Γ H)))
    (i : Fin e) (ℓ g : TPoly e)
    (hℓ : ∀ (d : Point e) (p : Point (e + e)), d i ≠ 0 → (∑ j, c j * d j) ≠ 0 →
      ∃ ξ : Point (skewDim e + 1), MvPolynomial.aeval (tj d p ξ) ℓ ≠ 0)
    (hg : ℓ * g ∈ baseIdeal C Γ H) : dirVar i * g ∈ baseIdeal C Γ H := by
  have hr : ∀ b : Point (e + (e + e)), ∀ ξ ξ' : Point (skewDim e + 1),
      MvPolynomial.aeval (joinPoints b ξ) (dirVar i * genQ (e := e) c) =
        MvPolynomial.aeval (joinPoints b ξ') (dirVar i * genQ (e := e) c) := by
    intro b ξ ξ'
    simp [dirVar, genQ, joinPoints]
  have h1 := domain_mem C Γ H ℓ g (dirVar i * genQ (e := e) c) ?_ hr hg
  · have h2 : genQ (e := e) c * (dirVar i * g) ∈ baseIdeal C Γ H := by
      have : genQ (e := e) c * (dirVar i * g) = dirVar i * genQ (e := e) c * g := by ring
      rw [this]
      exact h1
    exact base_nzd_genQ C Γ H c hc _ h2
  · intro b hb hne
    obtain ⟨d, p, hd, hp, hB, rfl⟩ := hb
    obtain ⟨ξ, hξ⟩ := hne
    change MvPolynomial.aeval (tj d p ξ) (dirVar i * genQ (e := e) c) ≠ 0 at hξ
    rw [map_mul, eval_dirVar, eval_genQ] at hξ
    obtain ⟨ξ', hξ'⟩ := hℓ d p (left_ne_zero_of_mul hξ) (right_ne_zero_of_mul hξ)
    intro h0
    exact hξ' ((fiberAt_eq_zero_iff (joinPoints d p) ℓ).mp h0 ξ')
theorem scale_genH (c : Fin e → ℂ) (i k : Fin e) :
    scaleHom i (genH C c k) = dirVar i * genH C c k := by
  have h := scaleHom_eq i (genH C c k) 1 0 1
    ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mpr (genH_hom C c k))
  rw [h, pow_one]
set_option maxHeartbeats 700000 in
theorem scale_psi_comm (c : Fin e → ℂ) (i : Fin e) (K : Finset (Fin e)) (g : TPoly e) :
    scaleHom i (psiHom C c i K g) = psiHom C c i K (scaleHom i g) := by
  have h : (scaleHom i).comp (psiHom C c i K) = (psiHom C c i K).comp (scaleHom i) := by
    apply MvPolynomial.algHom_ext
    intro a
    refine Fin.addCases (fun b => ?_) (fun k => ?_) a
    · simp [scaleHom, psiHom]
    · refine Fin.cases ?_ (fun kk => ?_) k
      · simp [scaleHom, psiHom, ptVar, dirVar]
      · simp only [AlgHom.comp_apply]
        have hs : ∀ y, scaleHom i y = MvPolynomial.aeval (fun a : Fin (e + (e + e) + (skewDim e + 1)) =>
            Fin.addCases (fun b => MvPolynomial.X (Fin.castAdd (skewDim e + 1) b))
              (fun k => dirVar i * MvPolynomial.X (Fin.natAdd (e + (e + e)) k)) a) y := fun _ => rfl
        have hp : ∀ y, psiHom C c i K y = MvPolynomial.aeval (fun a : Fin (e + (e + e) + (skewDim e + 1)) =>
            Fin.addCases (fun b => MvPolynomial.X (Fin.castAdd (skewDim e + 1) b))
              (fun k : Fin (skewDim e + 1) => Fin.cases (dirVar i * ptVar 0)
                (fun kk => dirVar i * ptVar (Fin.succ kk) -
                  ∑ k' ∈ K, MvPolynomial.C (alphaC C i kk k') * genH C c k') k) a) y :=
          fun _ => rfl
        rw [hp (MvPolynomial.X _), MvPolynomial.aeval_X, Fin.addCases_right, Fin.cases_succ]
        rw [hs (MvPolynomial.X _), MvPolynomial.aeval_X, Fin.addCases_right]
        rw [map_sub, map_mul, map_sum]
        have hdi : scaleHom i (dirVar i) = dirVar i := scale_fix i _
        have hpi : psiHom C c i K (dirVar i) = dirVar i := psi_fix C c i K _
        have hz : scaleHom i (ptVar (e := e) kk.succ) =
            dirVar i * MvPolynomial.X (Fin.natAdd (e + (e + e)) kk.succ) := by
          simp [scaleHom, ptVar]
        have hz' : psiHom C c i K (MvPolynomial.X (Fin.natAdd (e + (e + e)) kk.succ)) =
            dirVar i * ptVar kk.succ -
              ∑ k' ∈ K, MvPolynomial.C (alphaC C i kk k') * genH C c k' := by
          simp [psiHom]
        rw [hdi, hz, map_mul, hpi, hz']
        simp only [map_mul, MvPolynomial.algHom_C, scale_genH, ptVar]
        rw [mul_sub, Finset.mul_sum, sub_right_inj]
        apply Finset.sum_congr rfl
        intro k' _
        rw [MvPolynomial.algebraMap_eq]
        ring
  exact congrArg (fun χ : TPoly e →ₐ[ℂ] TPoly e => χ g) h
theorem scale_dirVar (i j : Fin e) : scaleHom i (dirVar (e := e) j) = dirVar j :=
  scale_fix i _
theorem psi_dirVar (c : Fin e → ℂ) (i : Fin e) (K : Finset (Fin e)) (j : Fin e) :
    psiHom C c i K (dirVar (e := e) j) = dirVar j :=
  psi_fix C c i K _
theorem kappa_ell0 (c : Fin e → ℂ) (i mm : Fin e) (S : Finset (Fin e)) (hiS : i ∈ S)
    (hmS : mm ∉ S) :
    psiHom C c i {mm} (∑ l ∈ S, dirVar l * genH C c l) =
      dirVar i * ∑ l ∈ insert mm S, dirVar l * genH C c l := by
  apply tpoly_ext
  intro d p ξ
  rw [psi_eval]
  simp only [map_sum, map_mul, eval_dirVar, eval_genH, hval_psiVec, Finset.sum_singleton]
  rw [Finset.sum_insert hmS]
  have hterm : ∀ l ∈ S, d l * (d i * hval C c d ξ l - hval C c d ξ mm *
      (d i * (if mm = l then 1 else 0) - d mm * (if i = l then 1 else 0))) =
      d i * (d l * hval C c d ξ l) + (if i = l then d i * (d mm * hval C c d ξ mm) else 0) := by
    intro l hl
    have hml : ¬ mm = l := fun h => hmS (h ▸ hl)
    by_cases hil : i = l
    · subst hil; simp [hml]; ring
    · simp [hml, hil]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq S i (fun _ => d i * (d mm * hval C c d ξ mm)), if_pos hiS]
  ring
theorem torsion_prefixNat' (c : Fin e → ℂ)
    (hc : ∀ g : Poly (e + (e + e)),
      (∑ k, MvPolynomial.C (c k) * MvPolynomial.X (Fin.castAdd (e + e) k)) * g ∈
        MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)) →
      g ∈ MvPolynomial.vanishingIdeal ℂ
        (pairRepresentatives (liftedParameterBase C Γ H)))
    (m : ℕ) (hm : m < e) (f : TPoly e)
    (hf : f ∈ (defJprefixNat C Γ H c m).colon {genH C c ⟨m, hm⟩}) (i : Fin e) :
    ∃ N : ℕ, dirVar (e := e) i ^ N * f ∈ defJprefixNat C Γ H c m := by
  classical
  refine torsion_of_pieces _ _ (HilbertMulti.homogeneous_colon (tw e) _
    (defJprefixNat_hom C Γ H c m) (genH_hom C c ⟨m, hm⟩)) i ?_ f hf
  intro s t u f hpiece hf
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
  set mm : Fin e := ⟨m, hm⟩ with hmm
  let S : Finset (Fin e) := Finset.univ.filter (fun k : Fin e => k.val < m)
  have hS : ((S : Finset (Fin e)) : Set (Fin e)) = {k : Fin e | k.val < m} := by
    ext k; simp [S]
  have hmS : mm ∉ S := by simp [S, mm]
  have hspanS : Ideal.span (genH C c '' (S : Set (Fin e))) ≤ defJprefixNat C Γ H c m := by
    rw [hS]; unfold defJprefixNat; exact le_sup_right
  have hbaseJ : baseIdeal C Γ H ≤ defJprefixNat C Γ H c m := by
    unfold defJprefixNat; exact le_sup_left
  have hscale : scaleHom i f = dirVar i ^ u * f := scaleHom_eq i f s t u hpiece
  have hsub : scaleHom i f - psiHom C c i S f ∈ defJprefixNat C Γ H c m :=
    hspanS (psi_scale_sub_mem C c i S f)
  by_cases hiS : i ∈ S
  · have hmi : mm ≠ i := fun h => hmS (h ▸ hiS)
    set ℓ0 := ∑ l ∈ S, dirVar (e := e) l * genH C c l with hℓ0
    have hψi : psiHom C c i S (genH C c i) = ℓ0 := by
      rw [psi_genH_self, Finset.insert_eq_of_mem hiS]
    have hℓ0J : ℓ0 ∈ defJprefixNat C Γ H c m := by
      apply Ideal.sum_mem
      intro l hl
      apply Ideal.mul_mem_left
      exact hspanS (Ideal.subset_span ⟨l, hl, rfl⟩)
    have hle : defJprefixNat C Γ H c m ≤
        (baseIdeal C Γ H ⊔ Ideal.span {ℓ0}).comap (psiHom C c i S) := by
      apply sup_le
      · intro g hg
        exact Ideal.mem_sup_left (base_mem_of_fix C Γ H _ (psi_fix C c i S) g hg)
      · rw [Ideal.span_le]
        rintro _ ⟨k, hk, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_comap]
        by_cases hki : k = i
        · subst hki
          rw [hψi]
          exact Ideal.mem_sup_right (Ideal.subset_span rfl)
        · have hkS : k ∈ S := by simpa [S] using hk
          rw [psi_genH_ne C c i S k hki, if_pos hkS]
          exact zero_mem _
    have hx := hle hf
    rw [Ideal.mem_comap, map_mul, psi_genH_ne C c i S mm hmi, if_neg hmS] at hx
    obtain ⟨B, hB, G', hG', hsum⟩ := Submodule.mem_sup.mp hx
    obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton'.mp hG'
    have hκm : psiHom C c i {mm} (genH C c mm) = 0 := by
      rw [psi_genH_ne C c i {mm} mm hmi, if_pos (Finset.mem_singleton_self mm)]
    have hκℓ0 : psiHom C c i {mm} ℓ0 =
        dirVar i * ∑ l ∈ insert mm S, dirVar l * genH C c l :=
      kappa_ell0 C c i mm S hiS hmS
    have hκ1 : psiHom C c i {mm} ℓ0 * psiHom C c i {mm} G ∈ baseIdeal C Γ H := by
      have h := congrArg (psiHom C c i {mm}) hsum
      rw [map_add, map_mul, map_mul, map_mul, hκm, mul_zero, mul_zero] at h
      have : psiHom C c i {mm} ℓ0 * psiHom C c i {mm} G = -psiHom C c i {mm} B := by
        linear_combination h
      rw [this]
      exact neg_mem (base_mem_of_fix C Γ H _ (psi_fix C c i {mm}) B hB)
    have hκG : dirVar i * psiHom C c i {mm} G ∈ baseIdeal C Γ H := by
      apply domain_step C Γ H c hc i (psiHom C c i {mm} ℓ0) (psiHom C c i {mm} G) _ hκ1
      intro d p hdi hq
      obtain ⟨ξ, hξ⟩ := fiber_sum_genH C c i (insert mm S) (Finset.mem_insert_of_mem hiS)
        d hdi hq
      refine ⟨ξ, ?_⟩
      rw [hκℓ0]
      simp only [map_mul, map_sum, eval_dirVar, eval_genH]
      exact mul_ne_zero hdi hξ
    have hscB : scaleHom i B ∈ baseIdeal C Γ H := base_mem_of_fix C Γ H _ (scale_fix i) B hB
    have hscℓ0 : scaleHom i ℓ0 = dirVar i * ℓ0 := by
      rw [hℓ0, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [map_mul, scale_dirVar, scale_genH]
      ring
    have hscψ : scaleHom i (psiHom C c i S f) = dirVar i ^ u * psiHom C c i S f := by
      rw [scale_psi_comm, hscale, map_mul, map_pow, psi_dirVar]
    have hscm : scaleHom i (genH C c mm) = dirVar i * genH C c mm := scale_genH C c i mm
    have hR : scaleHom i B + scaleHom i G * (dirVar i * ℓ0) =
        dirVar i ^ u * psiHom C c i S f * (dirVar i * (dirVar i * genH C c mm)) := by
      have h := congrArg (scaleHom i) hsum
      rw [map_add, map_mul, map_mul, map_mul, hscℓ0, hscψ, hscm, scale_dirVar] at h
      exact h
    have hGsub := psi_scale_sub_mem C c i {mm} G
    rw [Finset.coe_singleton, Set.image_singleton] at hGsub
    obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton'.mp hGsub
    have hkey : genH C c mm * (dirVar i ^ (u + 3) * psiHom C c i S f - dirVar i ^ 2 * Q * ℓ0) ∈
        baseIdeal C Γ H := by
      have : genH C c mm * (dirVar i ^ (u + 3) * psiHom C c i S f - dirVar i ^ 2 * Q * ℓ0) =
          dirVar i * scaleHom i B + (dirVar i * psiHom C c i {mm} G) * (dirVar i * ℓ0) := by
        linear_combination (-dirVar i) * hR + (-(dirVar i ^ 2 * ℓ0)) * hQ
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hscB) (Ideal.mul_mem_right _ _ hκG)
    have hdom : dirVar i * (dirVar i ^ (u + 3) * psiHom C c i S f - dirVar i ^ 2 * Q * ℓ0) ∈
        baseIdeal C Γ H := by
      apply domain_step C Γ H c hc i (genH C c mm) _ _ hkey
      intro d p hdi _
      obtain ⟨ξ, hξ⟩ := fiber_genH_ne C c i mm hmi d hdi
      exact ⟨ξ, by rw [eval_genH]; exact hξ⟩
    have hψJ : dirVar i ^ (u + 4) * psiHom C c i S f ∈ defJprefixNat C Γ H c m := by
      have : dirVar i ^ (u + 4) * psiHom C c i S f =
          dirVar i * (dirVar i ^ (u + 3) * psiHom C c i S f - dirVar i ^ 2 * Q * ℓ0) +
            dirVar i ^ 3 * Q * ℓ0 := by ring
      rw [this]
      exact Ideal.add_mem _ (hbaseJ hdom) (Ideal.mul_mem_left _ _ hℓ0J)
    refine ⟨u + (u + 4), ?_⟩
    have : dirVar i ^ (u + (u + 4)) * f =
        dirVar i ^ (u + 4) * (scaleHom i f - psiHom C c i S f) +
          dirVar i ^ (u + 4) * psiHom C c i S f := by
      rw [hscale]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hsub) hψJ
  · have hle : defJprefixNat C Γ H c m ≤ (baseIdeal C Γ H).comap (psiHom C c i S) := by
      apply sup_le
      · intro g hg
        exact base_mem_of_fix C Γ H _ (psi_fix C c i S) g hg
      · rw [Ideal.span_le]
        rintro _ ⟨k, hk, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_comap]
        have hkS : k ∈ S := by simpa [S] using hk
        have hki : k ≠ i := fun h => hiS (h ▸ hkS)
        rw [psi_genH_ne C c i S k hki, if_pos hkS]
        exact zero_mem _
    have hx := hle hf
    rw [Ideal.mem_comap, map_mul] at hx
    have hdom : dirVar i * psiHom C c i S f ∈ baseIdeal C Γ H := by
      apply domain_step C Γ H c hc i (psiHom C c i S (genH C c mm)) _ _
        (by rw [mul_comm]; exact hx)
      intro d p hdi hq
      by_cases hmi : mm = i
      · rw [hmi, psi_genH_self]
        obtain ⟨ξ, hξ⟩ := fiber_sum_genH C c i (insert i S) (Finset.mem_insert_self i S) d hdi hq
        refine ⟨ξ, ?_⟩
        simp only [map_sum, map_mul, eval_dirVar, eval_genH]
        exact hξ
      · rw [psi_genH_ne C c i S mm hmi, if_neg hmS]
        obtain ⟨ξ, hξ⟩ := fiber_genH_ne C c i mm hmi d hdi
        refine ⟨ξ, ?_⟩
        rw [map_mul, eval_dirVar, eval_genH]
        exact mul_ne_zero hdi hξ
    refine ⟨u + 1, ?_⟩
    have : dirVar i ^ (u + 1) * f =
        dirVar i * (scaleHom i f - psiHom C c i S f) + dirVar i * psiHom C c i S f := by
      rw [hscale]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hsub) (hbaseJ hdom)
end Chart
end
end TripleRankRoute
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.TripleRankKernelRanks
noncomputable section
namespace DistinctDistances.TrackB
namespace TripleRankRoute
noncomputable section
open scoped BigOperators
local instance ddLocal886x6z0 (R : Type*) {M : Type*} [CommSemiring R] {σ : Type*} (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
noncomputable local instance : AddRightCancelMonoid (Fin 3 →₀ ℕ) :=
  { (inferInstance : AddMonoid (Fin 3 →₀ ℕ)) with add_right_cancel := fun _ _ _ h => add_right_cancel h }
section KernelRanks
variable {e : ℕ} (C : SkewCoordinates e) (Γ : AffineVariety (skewDim e + e))
  (H : Poly (skewDim e))
theorem rank_T1 (c : Fin e → ℂ) :
    ∃ N : ℕ, ∀ s t u : ℕ, N ≤ s →
      secRank (defJh C Γ H c) s t (u + 1) =
        secRank (kernelIdeal C Γ H) s t (u + 1) + secRank (defJh2 C Γ H c) s t u := by
  obtain ⟨Ntor, htor⟩ := torsion_compare (defJh2 C Γ H c)
    ((defJh C Γ H c).colon {ptVar (e := e) 0}) (defJh2_hom C Γ H c)
    (defJh2_le_colon C Γ H c) (fun f hf i => torsion_Jh_colon_x0' C Γ H c f hf i)
  refine ⟨Ntor, fun s t u hs => ?_⟩
  have heq := triple_shift_x0 s t u
  have hstep := HilbertMulti.colon_rank_step (tw e) (defJh C Γ H c)
    (defJh_hom C Γ H c) (ptVar (e := e) 0) (ptVar_hom (e := e) 0)
    (HilbertMulti.tripleDegree s t u)
  rw [heq] at hstep
  have hJK : Ideal.span ({ptVar (e := e) 0} : Set (TPoly e)) ⊔ defJh C Γ H c =
      kernelIdeal C Γ H := by
    rw [sup_comm]
    exact defJh_add_x0_eq C Γ H c
  rw [hJK] at hstep
  have hcol := htor s t u hs
  simp only [secRank] at hstep hcol ⊢
  omega
theorem rank_T2 (c : Fin e → ℂ) :
    ∃ N : ℕ, ∀ s t u : ℕ, N ≤ s →
      secRank (defJh2 C Γ H c) s t (u + 1) =
        secRank (defJK2 C Γ H c) s t (u + 1) + secRank (defJh2 C Γ H c) s t u := by
  obtain ⟨Ntor, htor⟩ := torsion_compare (defJh2 C Γ H c)
    ((defJh2 C Γ H c).colon {ptVar (e := e) 0}) (defJh2_hom C Γ H c)
    (OAI.PiExponentJets.W64.ideal_le_colon_singleton _ _)
    (fun f hf i => torsion_Jh2_colon_x0' C Γ H c f hf i)
  refine ⟨Ntor, fun s t u hs => ?_⟩
  have heq := triple_shift_x0 s t u
  have hstep := HilbertMulti.colon_rank_step (tw e) (defJh2 C Γ H c)
    (defJh2_hom C Γ H c) (ptVar (e := e) 0) (ptVar_hom (e := e) 0)
    (HilbertMulti.tripleDegree s t u)
  rw [heq] at hstep
  have hJK : Ideal.span ({ptVar (e := e) 0} : Set (TPoly e)) ⊔ defJh2 C Γ H c =
      defJK2 C Γ H c := by
    rw [sup_comm]
    exact defJh2_add_x0_eq C Γ H c
  rw [hJK] at hstep
  have hcol := htor s t u hs
  simp only [secRank] at hstep hcol ⊢
  omega
theorem rank_T3 (c : Fin e → ℂ)
    (hc : ∀ g : Poly (e + (e + e)),
      (∑ k, MvPolynomial.C (c k) * MvPolynomial.X (Fin.castAdd (e + e) k)) * g ∈
        MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)) →
      g ∈ MvPolynomial.vanishingIdeal ℂ
        (pairRepresentatives (liftedParameterBase C Γ H))) :
    ∃ N : ℕ, ∀ s t u : ℕ, N ≤ s →
      secRank (kernelIdeal C Γ H) (s + 2) t u =
        secRank (defJK2 C Γ H c) (s + 2) t u + secRank (kernelIdeal C Γ H) s t u := by
  obtain ⟨Ntor, htor⟩ := torsion_compare (kernelIdeal C Γ H)
    ((kernelIdeal C Γ H).colon {genQ (e := e) c ^ 2}) (kernelIdeal_hom C Γ H)
    (OAI.PiExponentJets.W64.ideal_le_colon_singleton _ _)
    (fun f hf i => torsion_JK_qsq' C Γ H c hc f hf i)
  refine ⟨Ntor, fun s t u hs => ?_⟩
  have heq := triple_shift_qsq s t u
  have hstep := HilbertMulti.colon_rank_step (tw e) (kernelIdeal C Γ H)
    (kernelIdeal_hom C Γ H) ((genQ (e := e) c) ^ 2) (genQ_sq_hom (e := e) c)
    (HilbertMulti.tripleDegree s t u)
  rw [heq] at hstep
  have hJK : Ideal.span ({genQ (e := e) c ^ 2} : Set (TPoly e)) ⊔ kernelIdeal C Γ H =
      defJK2 C Γ H c := by
    rw [sup_comm]
    rfl
  rw [hJK] at hstep
  have hcol := htor s t u hs
  simp only [secRank] at hstep hcol ⊢
  omega
theorem prefix_rank (c : Fin e → ℂ)
    (hc : ∀ g : Poly (e + (e + e)),
      (∑ k, MvPolynomial.C (c k) * MvPolynomial.X (Fin.castAdd (e + e) k)) * g ∈
        MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)) →
      g ∈ MvPolynomial.vanishingIdeal ℂ
        (pairRepresentatives (liftedParameterBase C Γ H)))
    (m : ℕ) (hm : m ≤ e) :
    ∃ N : ℕ, ∀ s t u : ℕ, N ≤ s →
      (secRank (defJprefixNat C Γ H c m) s t u : ℤ) =
        ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (m.choose k : ℤ) *
          baseRankZ C Γ H (s - k) t ((u : ℤ) - k) := by
  induction m with
  | zero =>
    refine ⟨0, fun s t u _ => ?_⟩
    have hbase : defJprefixNat C Γ H c 0 = baseIdeal C Γ H := prefixNat_zero C Γ H c
    rw [hbase]
    rw [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    unfold baseRankZ
    simp only [sub_zero, Nat.cast_zero, sub_zero]
    have hneg : ¬ ((u : ℤ) < 0) := by omega
    rw [if_neg hneg]
    simp
  | succ m ih =>
    by_cases hm' : m + 1 ≤ e
    · have hm_le : m ≤ e := by omega
      obtain ⟨Nm, hNm⟩ := ih hm_le
      have hm_lt : m < e := by omega
      obtain ⟨Ntor, htor⟩ := torsion_compare (defJprefixNat C Γ H c m)
        ((defJprefixNat C Γ H c m).colon {genH C c ⟨m, hm_lt⟩})
        (defJprefixNat_hom C Γ H c m)
        (OAI.PiExponentJets.W64.ideal_le_colon_singleton _ _)
        (fun f hf i => torsion_prefixNat' C Γ H c hc m hm_lt f hf i)
      refine ⟨max (Nm + 1) (max (Ntor + 1) (max e 1)), fun s t u hs => ?_⟩
      rcases Nat.eq_zero_or_pos u with hu | hu
      · subst hu
        have hL : secRank (defJprefixNat C Γ H c (m + 1)) s t 0 =
            secRank (baseIdeal C Γ H) s t 0 :=
          prefixNat_degree_zero C Γ H c (m + 1) s t
        have hR : (∑ k ∈ Finset.range (m + 1 + 1), (-1 : ℤ) ^ k * ((m + 1).choose k : ℤ) *
            baseRankZ C Γ H (s - k) t (((0 : ℕ) : ℤ) - k)) =
            (secRank (baseIdeal C Γ H) s t 0 : ℤ) := by
          rw [Finset.sum_eq_single 0]
          · simp [baseRankZ]
          · intro k hk hne
            have hkpos : 1 ≤ k := by
              have hmem := Finset.mem_range.mp hk
              omega
            have hneg : ((0 : ℕ) : ℤ) - (k : ℤ) < 0 := by
              push_cast
              omega
            unfold baseRankZ
            rw [if_pos hneg]
            ring
          · intro hcon
            simp at hcon
        rw [hL, hR]
      · obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        have hsucc := prefixNat_succ C Γ H c m hm_lt
        have heq_shift := triple_shift_h s' t u'
        have hstep := HilbertMulti.colon_rank_step (tw e) (defJprefixNat C Γ H c m)
          (defJprefixNat_hom C Γ H c m) (genH C c ⟨m, hm_lt⟩) (genH_hom C c ⟨m, hm_lt⟩)
          (HilbertMulti.tripleDegree s' t u')
        rw [heq_shift] at hstep
        have hJK : Ideal.span ({genH C c ⟨m, hm_lt⟩} : Set (TPoly e)) ⊔
            defJprefixNat C Γ H c m =
            defJprefixNat C Γ H c (m + 1) := by
          rw [hsucc, sup_comm]
        rw [hJK] at hstep
        have hcol : secRank ((defJprefixNat C Γ H c m).colon
            {genH C c ⟨m, hm_lt⟩}) s' t u' =
            secRank (defJprefixNat C Γ H c m) s' t u' :=
          (htor s' t u' (by omega)).symm
        have hIH1 := hNm (s' + 1) t (u' + 1) (by omega)
        have hIH2 := hNm s' t u' (by omega)
        have hPascal : (∑ k ∈ Finset.range (m + 1 + 1), (-1 : ℤ) ^ k * ((m + 1).choose k : ℤ) *
              baseRankZ C Γ H (s' + 1 - k) t (((u' + 1 : ℕ) : ℤ) - k)) =
            (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (m.choose k : ℤ) *
              baseRankZ C Γ H (s' + 1 - k) t (((u' + 1 : ℕ) : ℤ) - k)) -
            (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (m.choose k : ℤ) *
              baseRankZ C Γ H (s' - k) t (((u' : ℕ) : ℤ) - k)) := by
          rw [alt_pascal (fun k => baseRankZ C Γ H (s' + 1 - k) t (((u' + 1 : ℕ) : ℤ) - k)) m]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          have hsk : s' + 1 - (k + 1) = s' - k := by omega
          have huk : (((u' + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) = ((u' : ℕ) : ℤ) - (k : ℤ) := by
            push_cast; ring
          simp only [hsk, huk]
        have hcast1 : ((secRank (defJprefixNat C Γ H c (m + 1)) (s' + 1) t (u' + 1) : ℕ) : ℤ) =
            ((secRank (defJprefixNat C Γ H c m) (s' + 1) t (u' + 1) : ℕ) : ℤ) -
            ((secRank (defJprefixNat C Γ H c m) s' t u' : ℕ) : ℤ) := by
          have hstepZ : ((secRank (defJprefixNat C Γ H c (m + 1)) (s' + 1) t (u' + 1) : ℕ) : ℤ) +
              ((secRank ((defJprefixNat C Γ H c m).colon
                {genH C c ⟨m, hm_lt⟩}) s' t u' : ℕ) : ℤ) =
              ((secRank (defJprefixNat C Γ H c m) (s' + 1) t (u' + 1) : ℕ) : ℤ) := by
            exact_mod_cast hstep
          have hcolZ : ((secRank ((defJprefixNat C Γ H c m).colon
              {genH C c ⟨m, hm_lt⟩}) s' t u' : ℕ) : ℤ) =
              ((secRank (defJprefixNat C Γ H c m) s' t u' : ℕ) : ℤ) := by
            exact_mod_cast hcol
          omega
        rw [hcast1, hIH1, hIH2, hPascal]
    · omega
theorem ci_Jh (c : Fin e → ℂ)
    (hc : ∀ g : Poly (e + (e + e)),
      (∑ k, MvPolynomial.C (c k) * MvPolynomial.X (Fin.castAdd (e + e) k)) * g ∈
        MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)) →
      g ∈ MvPolynomial.vanishingIdeal ℂ
        (pairRepresentatives (liftedParameterBase C Γ H))) :
    ∃ N : ℕ, ∀ s t u : ℕ, N ≤ s →
      (secRank (defJh C Γ H c) s t u : ℤ) =
        ∑ k ∈ Finset.range (e + 1), (-1 : ℤ) ^ k * (e.choose k : ℤ) *
          baseRankZ C Γ H (s - k) t ((u : ℤ) - k) := by
  obtain ⟨N, hN⟩ := prefix_rank C Γ H c hc e le_rfl
  refine ⟨N, fun s t u hs => ?_⟩
  have heq : defJprefixNat C Γ H c e = defJh C Γ H c := prefixNat_ge C Γ H c e le_rfl
  rw [heq] at hN
  exact hN s t u hs
theorem kernel_recursion_complete (c : Fin e → ℂ)
    (hc : ∀ g : Poly (e + (e + e)),
      (∑ k, MvPolynomial.C (c k) * MvPolynomial.X (Fin.castAdd (e + e) k)) * g ∈
        MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)) →
      g ∈ MvPolynomial.vanishingIdeal ℂ
        (pairRepresentatives (liftedParameterBase C Γ H))) :
    ∃ N : ℕ, ∀ s t u : ℕ, N ≤ s →
      (secRank (kernelIdeal C Γ H) (s + 2) t (u + 1) : ℤ) =
        secRank (kernelIdeal C Γ H) s t u +
          ∑ k ∈ Finset.range (e + 1), (-1 : ℤ) ^ k * (e.choose k : ℤ) *
            (baseRankZ C Γ H (s + 2 - k) t ((u : ℤ) + 1 - k) -
              baseRankZ C Γ H (s + 2 - k) t ((u : ℤ) - k)) := by
  obtain ⟨N1, h1⟩ := rank_T1 C Γ H c
  obtain ⟨N2, h2⟩ := rank_T2 C Γ H c
  obtain ⟨N3, h3⟩ := rank_T3 C Γ H c hc
  obtain ⟨N4, h4⟩ := ci_Jh C Γ H c hc
  refine ⟨N1 + N2 + N3 + N4, fun s t u hs => ?_⟩
  have hZ : ∀ u : ℕ, (secRank (kernelIdeal C Γ H) s t u : ℤ) =
      (secRank (defJh C Γ H c) (s + 2) t u : ℤ) - secRank (defJh2 C Γ H c) (s + 2) t u := by
    intro u
    rcases u with _ | u
    · have a := kernel_degree_zero' C Γ H s t
      have b := defJh_degree_zero C Γ H c (s + 2) t
      have c' := Jh2_degree_zero_eq C Γ H c hc (s + 2) t
      have d := base_add_qsq_rank C Γ H c hc s t 0
      omega
    · have a := h3 s t (u + 1) (by omega)
      have b := h1 (s + 2) t u (by omega)
      have d := h2 (s + 2) t u (by omega)
      omega
  have hT1 := h1 (s + 2) t u (by omega)
  have g1 := h4 (s + 2) t (u + 1) (by omega)
  have g0 := h4 (s + 2) t u (by omega)
  have hK : (secRank (kernelIdeal C Γ H) (s + 2) t (u + 1) : ℤ) =
      (secRank (defJh C Γ H c) (s + 2) t (u + 1) : ℤ) - secRank (defJh2 C Γ H c) (s + 2) t u := by
    omega
  rw [hK, hZ u, g1, g0]
  simp only [mul_sub, Finset.sum_sub_distrib]
  push_cast
  ring
end KernelRanks
end
end TripleRankRoute
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.TripleRankRoute
noncomputable section
namespace DistinctDistances.TrackB
namespace TripleRankRoute
noncomputable section
open scoped BigOperators
local instance ddLocal887x6z0 (R : Type*) {M : Type*} [CommSemiring R] {σ : Type*} (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
section Parts
variable {e : ℕ} (C : SkewCoordinates e) (Γ : AffineVariety (skewDim e + e))
  (H : Poly (skewDim e))
theorem triple_degree_zero (hres : ResolutionBase C Γ H) (s t : ℕ) :
    tripleHilbert (incidenceTriples C Γ H) s t 0 = secRank (baseIdeal C Γ H) s t 0 := by
  exact triple_degree_zero' C Γ H hres s t
theorem euler_step (s t u : ℕ) :
    secRank (eulerIdeal C Γ H) (s + 1) t (u + 1) +
        tripleHilbert (incidenceTriples C Γ H) s (t + 1) u =
      tripleHilbert (incidenceTriples C Γ H) (s + 1) t (u + 1) := by
  exact euler_step' C Γ H s t u
theorem euler_kernel_compare (hres : ResolutionBase C Γ H) :
    ∃ N : ℕ, ∀ s t u : ℕ, N ≤ s →
      secRank (eulerIdeal C Γ H) s t u = secRank (kernelIdeal C Γ H) s t u := by
  exact euler_kernel_compare' C Γ H hres
theorem kernel_degree_zero (s t : ℕ) :
    secRank (kernelIdeal C Γ H) s t 0 = secRank (baseIdeal C Γ H) s t 0 := by
  exact kernel_degree_zero' C Γ H s t
theorem kernel_recursion :
    ∃ N : ℕ, ∀ s t u : ℕ, N ≤ s →
      (secRank (kernelIdeal C Γ H) (s + 2) t (u + 1) : ℤ) =
        secRank (kernelIdeal C Γ H) s t u +
          ∑ k ∈ Finset.range (e + 1), (-1 : ℤ) ^ k * (e.choose k : ℤ) *
            (baseRankZ C Γ H (s + 2 - k) t ((u : ℤ) + 1 - k) -
              baseRankZ C Γ H (s + 2 - k) t ((u : ℤ) - k)) := by
  obtain ⟨c, hc⟩ := exists_generic_q (liftedParameterBase C Γ H)
  exact kernel_recursion_complete C Γ H c hc
end Parts
theorem koszul_truncation (e : ℕ) (P : BaseHilbertPolynomial) (hP : P.totalDegree + 1 ≤ e)
    (m : ℕ) (hm : e ≤ m) (s t : ℚ) :
    (∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
      ∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
        if δ + k + l + β = m then
          ((-1 : ℚ) ^ (l + β) * (e.choose k : ℚ)) *
            MvPolynomial.eval (Fin.cons (s - k - 2 * l - β) (fun _ : Fin 1 => t + β)) P
        else 0) = 0 :=
  TripleRankTrunc.truncation e P hP m hm s t
def zext (P : ℕ → ℕ → ℤ) (n s t : ℕ) (u : ℤ) : ℤ :=
  if u < 0 then 0 else P s t * (((u.toNat + n).choose n : ℕ) : ℤ)
def kz (e : ℕ) (P : ℕ → ℕ → ℤ) (m s t : ℕ) : ℤ :=
  ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1), ∑ l ∈ Finset.range (m + 1),
    if δ + k + l = m then ((-1 : ℤ) ^ l * (e.choose k : ℤ)) * P (s - k - 2 * l) t else 0
def kz0 (e : ℕ) (P : ℕ → ℕ → ℤ) (m s t : ℕ) : ℤ :=
  ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
    if δ + k = m then (e.choose k : ℤ) * P (s - k) t else 0
def kf (e : ℕ) (P : ℕ → ℕ → ℤ) (m s t : ℕ) : ℤ :=
  ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
    ∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
      if δ + k + l + β = m then
        ((-1 : ℤ) ^ (l + β) * (e.choose k : ℤ)) * P (s - k - 2 * l - β) (t + β)
      else 0
theorem kz_zero (e : ℕ) (P : ℕ → ℕ → ℤ) (s t : ℕ) : kz e P 0 s t = P s t := by
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he; simp [kz, Finset.sum_range_succ]
  · simp [kz, Finset.sum_range_succ, he, Nat.pos_iff_ne_zero.mp he]
theorem kz0_zero (e : ℕ) (P : ℕ → ℕ → ℤ) (s t : ℕ) : kz0 e P 0 s t = P s t := by
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he; simp [kz0, Finset.sum_range_succ]
  · simp [kz0, Finset.sum_range_succ, he, Nat.pos_iff_ne_zero.mp he]
theorem kz_succ (e : ℕ) (P : ℕ → ℕ → ℤ) (m s t : ℕ) :
    kz e P (m + 1) (s + 2) t = kz0 e P (m + 1) (s + 2) t - kz e P m s t := by
  unfold kz kz0
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro δ _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_range_succ']
  have h0 : (if δ + k + 0 = m + 1 then ((-1 : ℤ) ^ 0 * (e.choose k : ℤ)) * P (s + 2 - k - 2 * 0) t
      else 0) = if δ + k = m + 1 then (e.choose k : ℤ) * P (s + 2 - k) t else 0 := by
    simp
  have h1 : (∑ l ∈ Finset.range (m + 1), if δ + k + (l + 1) = m + 1 then
      ((-1 : ℤ) ^ (l + 1) * (e.choose k : ℤ)) * P (s + 2 - k - 2 * (l + 1)) t else 0) =
      -∑ l ∈ Finset.range (m + 1), if δ + k + l = m then
        ((-1 : ℤ) ^ l * (e.choose k : ℤ)) * P (s - k - 2 * l) t else 0 := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    have harg : s + 2 - k - 2 * (l + 1) = s - k - 2 * l := by omega
    rw [harg]
    by_cases h : δ + k + l = m
    · rw [if_pos (by omega), if_pos h]; ring
    · rw [if_neg (by omega), if_neg h]; ring
  rw [h0, h1]
  ring
theorem kz_step (e n : ℕ) (P : ℕ → ℕ → ℤ) (u s t : ℕ) :
    ∑ m ∈ Finset.range (u + 2), (-1 : ℤ) ^ m * kz e P m (s + 2) t *
        (((u + 1 - m + n).choose n : ℕ) : ℤ) =
      ∑ m ∈ Finset.range (u + 2), (-1 : ℤ) ^ m * kz0 e P m (s + 2) t *
        (((u + 1 - m + n).choose n : ℕ) : ℤ) +
      ∑ m ∈ Finset.range (u + 1), (-1 : ℤ) ^ m * kz e P m s t *
        (((u - m + n).choose n : ℕ) : ℤ) := by
  rw [Finset.sum_range_succ' _ (u + 1), Finset.sum_range_succ' _ (u + 1)]
  simp only [kz_zero, kz0_zero, kz_succ]
  have h : ∀ m ∈ Finset.range (u + 1),
      (-1 : ℤ) ^ (m + 1) * (kz0 e P (m + 1) (s + 2) t - kz e P m s t) *
          (((u + 1 - (m + 1) + n).choose n : ℕ) : ℤ) =
        (-1 : ℤ) ^ (m + 1) * kz0 e P (m + 1) (s + 2) t *
          (((u + 1 - (m + 1) + n).choose n : ℕ) : ℤ) +
        (-1 : ℤ) ^ m * kz e P m s t * (((u - m + n).choose n : ℕ) : ℤ) := by
    intro m _
    have : u + 1 - (m + 1) = u - m := by omega
    rw [this]; ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  ring
theorem kz0_sum (e n : ℕ) (P : ℕ → ℕ → ℤ) (u s t : ℕ) :
    ∑ m ∈ Finset.range (u + 2), (-1 : ℤ) ^ m * kz0 e P m (s + 2) t *
        (((u + 1 - m + n).choose n : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (e + 1), (-1 : ℤ) ^ k * (e.choose k : ℤ) *
        (zext P n (s + 2 - k) t ((u : ℤ) + 1 - k) - zext P n (s + 2 - k) t ((u : ℤ) - k)) := by
  unfold kz0
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [Finset.sum_comm]
  conv_lhs => enter [2]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  unfold zext
  by_cases h1 : k ≤ u
  · have hA : ¬ ((u : ℤ) + 1 - k < 0) := by omega
    have hB : ¬ ((u : ℤ) - k < 0) := by omega
    rw [if_pos (by omega), if_pos (by omega), if_neg hA, if_neg hB]
    have e1 : ((u : ℤ) + 1 - k).toNat = u + 1 - (0 + k) := by omega
    have e2 : ((u : ℤ) - k).toNat = u + 1 - (1 + k) := by omega
    rw [e1, e2]
    simp only [zero_add, pow_add, pow_one]
    ring
  · by_cases h2 : k = u + 1
    · subst h2
      have hA : ¬ ((u : ℤ) + 1 - ↑(u + 1) < 0) := by push_cast; omega
      have hB : ((u : ℤ) - ↑(u + 1) < 0) := by push_cast; omega
      rw [if_pos (by omega), if_neg (by omega), if_neg hA, if_pos hB]
      have e1 : ((u : ℤ) + 1 - ↑(u + 1)).toNat = u + 1 - (0 + (u + 1)) := by push_cast; omega
      rw [e1]
      simp only [zero_add]
      ring
    · have hA : ((u : ℤ) + 1 - k < 0) := by omega
      have hB : ((u : ℤ) - k < 0) := by omega
      rw [if_neg (by omega), if_neg (by omega), if_pos hA, if_pos hB]
      ring
theorem zk_closed (e n N : ℕ) (ZK : ℕ → ℕ → ℕ → ℤ) (P : ℕ → ℕ → ℤ)
    (hZ0 : ∀ s t, ZK s t 0 = P s t)
    (hZ : ∀ s t u, N ≤ s → ZK (s + 2) t (u + 1) = ZK s t u +
      ∑ k ∈ Finset.range (e + 1), (-1 : ℤ) ^ k * (e.choose k : ℤ) *
        (zext P n (s + 2 - k) t ((u : ℤ) + 1 - k) - zext P n (s + 2 - k) t ((u : ℤ) - k))) :
    ∀ u s t : ℕ, N + 2 * u ≤ s →
      ZK s t u = ∑ m ∈ Finset.range (u + 1), (-1 : ℤ) ^ m * kz e P m s t *
        (((u - m + n).choose n : ℕ) : ℤ) := by
  intro u
  induction u with
  | zero =>
    intro s t _
    simp [hZ0, kz_zero]
  | succ u ih =>
    intro s t hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
    rw [hZ s' t u (by omega), ih s' t (by omega), kz_step, kz0_sum]
    ring
theorem tr_diag (N : ℕ) (Tr ZK : ℕ → ℕ → ℕ → ℤ) (P : ℕ → ℕ → ℤ)
    (hT0 : ∀ s t, Tr s t 0 = P s t)
    (hT : ∀ s t u, N ≤ s → Tr (s + 1) t (u + 1) = Tr s (t + 1) u + ZK (s + 1) t (u + 1))
    (hZ0 : ∀ s t, ZK s t 0 = P s t) :
    ∀ u s t : ℕ, N + u ≤ s →
      Tr s t u = ∑ β ∈ Finset.range (u + 1), ZK (s - β) (t + β) (u - β) := by
  intro u
  induction u with
  | zero =>
    intro s t _
    simp [hT0, hZ0]
  | succ u ih =>
    intro s t hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [hT s' t u (by omega), ih s' (t + 1) (by omega), Finset.sum_range_succ' _ (u + 1)]
    simp only [Nat.sub_zero, add_zero]
    have hsum : ∑ β ∈ Finset.range (u + 1), ZK (s' - β) (t + 1 + β) (u - β) =
        ∑ β ∈ Finset.range (u + 1), ZK (s' + 1 - (β + 1)) (t + (β + 1)) (u + 1 - (β + 1)) := by
      apply Finset.sum_congr rfl
      intro β _
      have h1 : s' + 1 - (β + 1) = s' - β := by omega
      have h2 : t + 1 + β = t + (β + 1) := by omega
      have h3 : u + 1 - (β + 1) = u - β := by omega
      rw [h1, h2, h3]
    rw [hsum]
theorem kf_eq (e : ℕ) (P : ℕ → ℕ → ℤ) (m s t : ℕ) :
    kf e P m s t = ∑ β ∈ Finset.range (m + 1), (-1 : ℤ) ^ β * kz e P (m - β) (s - β) (t + β) := by
  unfold kf kz
  have hA : ∀ β ∈ Finset.range (m + 1), ∀ δ k : ℕ,
      (∑ l ∈ Finset.range (m - β + 1), (-1 : ℤ) ^ β *
        (if δ + k + l = m - β then ((-1 : ℤ) ^ l * (e.choose k : ℤ)) *
          P (s - β - k - 2 * l) (t + β) else 0)) =
      ∑ l ∈ Finset.range (m + 1), (if δ + k + l + β = m then
        ((-1 : ℤ) ^ (l + β) * (e.choose k : ℤ)) * P (s - k - 2 * l - β) (t + β) else 0) := by
    intro β hβ δ k
    have hβm : β ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ)
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : m - β + 1 ≤ m + 1))]
    · apply Finset.sum_congr rfl
      intro l _
      have harg : s - β - k - 2 * l = s - k - 2 * l - β := by omega
      rw [harg]
      by_cases h : δ + k + l = m - β
      · rw [if_pos h, if_pos (by omega)]; ring
      · rw [if_neg h, if_neg (by omega)]; ring
    · intro l _ hl
      have : ¬ (δ + k + l + β = m) := by
        intro h; apply hl; rw [Finset.mem_range]; omega
      rw [if_neg this]
  symm
  simp only [Finset.mul_sum]
  calc ∑ β ∈ Finset.range (m + 1), ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
        ∑ l ∈ Finset.range (m - β + 1), (-1 : ℤ) ^ β *
          (if δ + k + l = m - β then ((-1 : ℤ) ^ l * (e.choose k : ℤ)) *
            P (s - β - k - 2 * l) (t + β) else 0)
      = ∑ β ∈ Finset.range (m + 1), ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
        ∑ l ∈ Finset.range (m + 1), (if δ + k + l + β = m then
          ((-1 : ℤ) ^ (l + β) * (e.choose k : ℤ)) * P (s - k - 2 * l - β) (t + β) else 0) := by
        apply Finset.sum_congr rfl
        intro β hβ
        apply Finset.sum_congr rfl
        intro δ _
        apply Finset.sum_congr rfl
        intro k _
        exact hA β hβ δ k
    _ = ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
        ∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1), (if δ + k + l + β = m then
          ((-1 : ℤ) ^ (l + β) * (e.choose k : ℤ)) * P (s - k - 2 * l - β) (t + β) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro δ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
theorem assembly_core (e n N : ℕ) (Tr ZK : ℕ → ℕ → ℕ → ℤ) (P : ℕ → ℕ → ℤ)
    (hT0 : ∀ s t, Tr s t 0 = P s t)
    (hT : ∀ s t u, N ≤ s → Tr (s + 1) t (u + 1) = Tr s (t + 1) u + ZK (s + 1) t (u + 1))
    (hZ0 : ∀ s t, ZK s t 0 = P s t)
    (hZ : ∀ s t u, N ≤ s → ZK (s + 2) t (u + 1) = ZK s t u +
      ∑ k ∈ Finset.range (e + 1), (-1 : ℤ) ^ k * (e.choose k : ℤ) *
        (zext P n (s + 2 - k) t ((u : ℤ) + 1 - k) - zext P n (s + 2 - k) t ((u : ℤ) - k))) :
    ∀ u s t : ℕ, N + 3 * u + 2 * e + 2 ≤ s →
      Tr s t u = ∑ m ∈ Finset.range (u + 1), (-1 : ℤ) ^ m *
        (∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
          ∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
            if δ + k + l + β = m then
              ((-1 : ℤ) ^ (l + β) * (e.choose k : ℤ)) * P (s - k - 2 * l - β) (t + β)
            else 0) *
        (((u - m + n).choose n : ℕ) : ℤ) := by
  intro u s t hs
  rw [tr_diag N Tr ZK P hT0 hT hZ0 u s t (by omega)]
  have hZc : ∀ β ∈ Finset.range (u + 1), ZK (s - β) (t + β) (u - β) =
      ∑ m' ∈ Finset.range (u - β + 1), (-1 : ℤ) ^ m' * kz e P m' (s - β) (t + β) *
        (((u - β - m' + n).choose n : ℕ) : ℤ) := by
    intro β hβ
    have hβu : β ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ)
    exact zk_closed e n N ZK P hZ0 hZ (u - β) (s - β) (t + β) (by omega)
  rw [Finset.sum_congr rfl hZc]
  have hflip := Finset.sum_range_diag_flip (u + 1) (fun β m' => (-1 : ℤ) ^ m' *
    kz e P m' (s - β) (t + β) * (((u - β - m' + n).choose n : ℕ) : ℤ))
  have hrange : ∀ β ∈ Finset.range (u + 1), u - β + 1 = u + 1 - β := by
    intro β hβ
    have := Finset.mem_range.mp hβ
    omega
  rw [Finset.sum_congr rfl (fun β hβ => by rw [hrange β hβ]), ← hflip]
  apply Finset.sum_congr rfl
  intro m hm
  have hmu : m ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  change _ = (-1 : ℤ) ^ m * kf e P m s t * _
  rw [kf_eq, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro β hβ
  have hβm : β ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ)
  have h1 : u - β - (m - β) = u - m := by omega
  rw [h1]
  have h2 : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m - β) * (-1 : ℤ) ^ β := by
    rw [← pow_add, Nat.sub_add_cancel hβm]
  have h3 : (-1 : ℤ) ^ β * (-1 : ℤ) ^ β = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [h2]
  linear_combination (-((-1 : ℤ) ^ (m - β) * kz e P (m - β) (s - β) (t + β) *
    (((u - m + n).choose n : ℕ) : ℤ))) * h3
open MvPolynomial in
theorem polynomial_eq_of_cone (F G : MvPolynomial (Fin 3) ℚ) (U a b c : ℕ)
    (h : ∀ s t u : ℕ, U ≤ u → a + b * u ≤ s → c ≤ t →
      MvPolynomial.eval (Fin.cons (s : ℚ) (Fin.cons (t : ℚ) (fun _ : Fin 1 => (u : ℚ)))) F =
        MvPolynomial.eval (Fin.cons (s : ℚ) (Fin.cons (t : ℚ) (fun _ : Fin 1 => (u : ℚ)))) G) :
    F = G := by
  classical
  let φ : Fin 3 → MvPolynomial (Fin 3) ℚ := ![C ((a : ℚ) + b * U) + C (b : ℚ) * X 2 + X 0,
    C (c : ℚ) + X 1, C (U : ℚ) + X 2]
  let ψ : Fin 3 → MvPolynomial (Fin 3) ℚ := ![X 0 - C (b : ℚ) * X 2 - C (a : ℚ),
    X 1 - C (c : ℚ), X 2 - C (U : ℚ)]
  have hinv : ∀ P : MvPolynomial (Fin 3) ℚ, bind₁ ψ (bind₁ φ P) = P := by
    intro P
    rw [bind₁_bind₁]
    have hid : (fun i => bind₁ ψ (φ i)) = (X : Fin 3 → MvPolynomial (Fin 3) ℚ) := by
      funext i
      fin_cases i <;> simp [φ, ψ] <;> ring
    rw [hid, bind₁_X_left]
    rfl
  have hφ : bind₁ φ F = bind₁ φ G := by
    let S : Set ℚ := Set.range (fun n : ℕ => (n : ℚ))
    have hS : S.Infinite := Set.infinite_range_of_injective Nat.cast_injective
    apply MvPolynomial.funext_set (fun _ : Fin 3 => S) (fun _ => hS)
    intro x hx
    have hex (i : Fin 3) : ∃ n : ℕ, (n : ℚ) = x i := hx i (Set.mem_univ i)
    choose d hd using hex
    have key := h (a + b * U + b * d 2 + d 0) (c + d 1) (U + d 2) (Nat.le_add_right _ _)
      (by nlinarith) (Nat.le_add_right _ _)
    have hev : ∀ P : MvPolynomial (Fin 3) ℚ, eval x (bind₁ φ P) =
        eval (Fin.cons (((a + b * U + b * d 2 + d 0 : ℕ)) : ℚ)
          (Fin.cons ((c + d 1 : ℕ) : ℚ) (fun _ : Fin 1 => ((U + d 2 : ℕ) : ℚ)))) P := by
      intro P
      have h1 := MvPolynomial.aeval_bind₁ (R := ℚ) (S := ℚ) x φ P
      simp only [MvPolynomial.aeval_eq_eval] at h1
      rw [h1]
      have hpt : (fun i => eval x (φ i)) = (Fin.cons (((a + b * U + b * d 2 + d 0 : ℕ)) : ℚ)
          (Fin.cons ((c + d 1 : ℕ) : ℚ) (fun _ : Fin 1 => ((U + d 2 : ℕ) : ℚ))) : Fin 3 → ℚ) := by
        funext i
        fin_cases i
        · simp [φ, ← hd]
        · simp [φ, ← hd]
        · simp [φ, ← hd] <;> rfl
      rw [hpt]
    rw [hev, hev]
    exact key
  rw [← hinv F, ← hinv G, hφ]
def frozenRHS {e : ℕ} (C : SkewCoordinates e) (Γ : AffineVariety (skewDim e + e))
    (H : Poly (skewDim e)) (s t u : ℕ) : ℚ :=
  ∑ m ∈ Finset.range e, (-1 : ℚ) ^ m *
    (∑ delta ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
      ∑ l ∈ Finset.range (m + 1), ∑ beta ∈ Finset.range (m + 1),
        if delta + k + l + beta = m then
          ((-1 : ℚ) ^ (l + beta) * (e.choose k : ℚ)) *
            ((pairHilbert (liftedParameterBase C Γ H) (s - k - 2 * l - beta) (t + beta) : ℕ) : ℚ)
        else 0) *
    ((Nat.choose (u - m + e.choose 2) (e.choose 2) : ℕ) : ℚ)
theorem triple_rank_of_parts {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e))
    (hdeg : (parameterBaseHilbert C Γ H).totalDegree + 1 ≤ e)
    (hres : ResolutionBase C Γ H)
    (hpull : ∀ s t u : ℕ, secRank (baseIdeal C Γ H) s t u =
      pairHilbert (liftedParameterBase C Γ H) s t * (skewDim e + 1).multichoose u)
    (hkos : ∀ NP : ℕ, (∀ a b : ℕ, NP ≤ a → NP ≤ b →
        MvPolynomial.eval (Fin.cons (a : ℚ) (fun _ : Fin 1 => (b : ℚ)))
          (parameterBaseHilbert C Γ H) = ((pairHilbert (liftedParameterBase C Γ H) a b : ℕ) : ℚ)) →
      ∀ s t u : ℕ, NP + 2 * e ≤ s → NP ≤ t → e ≤ u →
        MvPolynomial.eval (Fin.cons (s : ℚ) (Fin.cons (t : ℚ) (fun _ : Fin 1 => (u : ℚ))))
          (koszulIncidenceHilbert e (parameterBaseHilbert C Γ H)) = frozenRHS C Γ H s t u) :
    ∃ N : ℕ, ∀ s t u : ℕ, N ≤ s → N ≤ t → N ≤ u →
      ((tripleHilbert (incidenceTriples C Γ H) s t u : ℕ) : ℚ) = frozenRHS C Γ H s t u := by
  classical
  obtain ⟨NP, hP⟩ := (parameterBaseHilbert_eventually_polynomial C Γ H).choose_spec
  obtain ⟨NC, hC0⟩ := (compactIncidenceHilbert_eventually_polynomial C Γ H).choose_spec
  have hC : ∀ s t u : ℕ, NC ≤ s → NC ≤ t → NC ≤ u →
      MvPolynomial.eval (Fin.cons (s : ℚ) (Fin.cons (t : ℚ) (fun _ : Fin 1 => (u : ℚ))))
        (compactIncidenceHilbert C Γ H) = (tripleHilbert (incidenceTriples C Γ H) s t u : ℚ) :=
    hC0
  obtain ⟨N2, h2⟩ := euler_kernel_compare C Γ H hres
  obtain ⟨N3, h3⟩ := kernel_recursion C Γ H
  have hPq : ∀ a b : ℕ, NP ≤ a → NP ≤ b →
      MvPolynomial.eval (Fin.cons (a : ℚ) (fun _ : Fin 1 => (b : ℚ)))
        (parameterBaseHilbert C Γ H) = ((pairHilbert (liftedParameterBase C Γ H) a b : ℕ) : ℚ) :=
    fun a b ha hb => hP a b ha hb
  let n := skewDim e
  let P : ℕ → ℕ → ℤ := fun s t => (pairHilbert (liftedParameterBase C Γ H) s t : ℤ)
  let Tr : ℕ → ℕ → ℕ → ℤ := fun s t u => (tripleHilbert (incidenceTriples C Γ H) s t u : ℤ)
  let ZK : ℕ → ℕ → ℕ → ℤ := fun s t u => (secRank (kernelIdeal C Γ H) s t u : ℤ)
  have hmc : ∀ u : ℕ, (n + 1).multichoose u = (u + n).choose n := by
    intro u
    rw [Nat.multichoose_eq, show n + 1 + u - 1 = u + n by omega]
    exact Nat.choose_symm_add
  have hbaseZ : ∀ (s t : ℕ) (u : ℤ), baseRankZ C Γ H s t u = zext P n s t u := by
    intro s t u
    unfold baseRankZ zext
    split_ifs with hu
    · rfl
    · rw [hpull, hmc]
      push_cast
      rfl
  have hT0 : ∀ s t, Tr s t 0 = P s t := by
    intro s t
    simp only [Tr, P]
    rw [triple_degree_zero C Γ H hres, hpull]
    simp
  have hT : ∀ s t u, max N2 N3 ≤ s →
      Tr (s + 1) t (u + 1) = Tr s (t + 1) u + ZK (s + 1) t (u + 1) := by
    intro s t u hs
    have e1 := euler_step C Γ H s t u
    have e2 := h2 (s + 1) t (u + 1) (by omega)
    simp only [Tr, ZK]
    rw [← e1, e2]
    push_cast
    ring
  have hZ0 : ∀ s t, ZK s t 0 = P s t := by
    intro s t
    simp only [ZK, P]
    rw [kernel_degree_zero, hpull]
    simp
  have hZ : ∀ s t u, max N2 N3 ≤ s → ZK (s + 2) t (u + 1) = ZK s t u +
      ∑ k ∈ Finset.range (e + 1), (-1 : ℤ) ^ k * (e.choose k : ℤ) *
        (zext P n (s + 2 - k) t ((u : ℤ) + 1 - k) - zext P n (s + 2 - k) t ((u : ℤ) - k)) := by
    intro s t u hs
    have := h3 s t u (by omega)
    simp only [hbaseZ] at this
    exact this
  have hcore := assembly_core e n (max N2 N3) Tr ZK P hT0 hT hZ0 hZ
  let A := max N2 N3 + 2 * e + 2 + NP + e + NC
  have hregion : ∀ s t u : ℕ, max e NC ≤ u → A + 3 * u ≤ s → max NP NC ≤ t →
      MvPolynomial.eval (Fin.cons (s : ℚ) (Fin.cons (t : ℚ) (fun _ : Fin 1 => (u : ℚ))))
          (compactIncidenceHilbert C Γ H) =
        MvPolynomial.eval (Fin.cons (s : ℚ) (Fin.cons (t : ℚ) (fun _ : Fin 1 => (u : ℚ))))
          (koszulIncidenceHilbert e (parameterBaseHilbert C Γ H)) := by
    intro s t u hu hs ht
    have hue : e ≤ u := le_trans (le_max_left _ _) hu
    rw [hC s t u (by omega) (by omega) (le_trans (le_max_right _ _) hu),
      hkos NP hPq s t u (by omega) (le_trans (le_max_left _ _) ht) hue]
    have h1 := hcore u s t (by omega)
    have h1q : ((tripleHilbert (incidenceTriples C Γ H) s t u : ℕ) : ℚ) =
        ((∑ m ∈ Finset.range (u + 1), (-1 : ℤ) ^ m * kf e P m s t *
          (((u - m + n).choose n : ℕ) : ℤ) : ℤ) : ℚ) := by
      have : (Tr s t u : ℚ) = _ := congrArg (Int.cast : ℤ → ℚ) h1
      simpa [Tr, kf] using this
    rw [h1q, ← Finset.sum_range_add_sum_Ico _ (show e ≤ u + 1 by omega)]
    have hzero : ∀ m ∈ Finset.Ico e (u + 1), kf e P m s t = 0 := by
      intro m hm
      obtain ⟨hem, hmu⟩ := Finset.mem_Ico.mp hm
      have hq := koszul_truncation e (parameterBaseHilbert C Γ H) hdeg m hem (s : ℚ) (t : ℚ)
      have hcast : (kf e P m s t : ℚ) = 0 := by
        rw [← hq]
        unfold kf
        push_cast
        apply Finset.sum_congr rfl; intro δ _
        apply Finset.sum_congr rfl; intro k hk
        apply Finset.sum_congr rfl; intro l hl
        apply Finset.sum_congr rfl; intro β hβ
        have hk' : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hβ' : β ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ)
        split_ifs with hc
        · congr 1
          have hle : k + 2 * l + β ≤ s := by omega
          have hval := hPq (s - k - 2 * l - β) (t + β) (by omega) (by omega)
          simp only [P]
          push_cast
          rw [← hval]
          have hpt : (Fin.cons (((s - k - 2 * l - β : ℕ)) : ℚ)
              (fun _ : Fin 1 => ((t + β : ℕ) : ℚ)) : Fin 2 → ℚ) =
              Fin.cons ((s : ℚ) - k - 2 * l - β) (fun _ : Fin 1 => (t : ℚ) + β) := by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp only [Fin.cons_zero]
              rw [show s - k - 2 * l - β = s - (k + 2 * l + β) by omega, Nat.cast_sub hle]
              push_cast
              ring
            · simp only [Fin.cons_succ]
              push_cast
              ring
          rw [hpt]
        · rfl
      exact_mod_cast hcast
    rw [Finset.sum_eq_zero (s := Finset.Ico e (u + 1)) (fun m hm => by rw [hzero m hm]; ring),
      (add_zero)]
    unfold frozenRHS
    push_cast
    apply Finset.sum_congr rfl
    intro m _
    simp only [kf, P, n, skewDim]
    push_cast
    rfl
  have hpoly := polynomial_eq_of_cone (compactIncidenceHilbert C Γ H)
    (koszulIncidenceHilbert e (parameterBaseHilbert C Γ H)) (max e NC) A 3 (max NP NC)
    (fun s t u hu hs ht => hregion s t u hu (by omega) ht)
  refine ⟨max NC (NP + 2 * e) + e, ?_⟩
  intro s t u hs ht hu
  rw [← hC s t u (by omega) (by omega) (by omega), hpoly]
  exact hkos NP hPq s t u (by omega) (by omega) (by omega)
end
end TripleRankRoute
end DistinctDistances.TrackB
end
