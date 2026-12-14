import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev001
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev004
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.AdjoinRoot

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.FracMult -/
section
open Real Finset

namespace Matveev

def intLattice (ι : Type*) : AddSubgroup (ι → ℝ) :=
  { add_mem' := by
      intro a b ha hb j
      obtain ⟨k₁, h₁⟩ := ha j
      obtain ⟨k₂, h₂⟩ := hb j
      exact ⟨k₁ + k₂, by simp [h₁, h₂]⟩
    carrier := {l | ∀ j, ∃ k : ℤ, l j = k}
    zero_mem' := fun j ↦ ⟨0, by simp⟩
    neg_mem' := by
      intro a ha j
      obtain ⟨k, h⟩ := ha j
      exact ⟨-k, by simp [h]⟩ }

variable {K : Type*} [Field K]

def fracMult (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ) :
    AddSubgroup (ι → ℝ) :=
  { add_mem' := by
      rintro a b ⟨γ, hγ, he, hv⟩ ⟨γ', hγ', he', hv'⟩
      refine ⟨γ * γ', mul_ne_zero hγ hγ', ?_, fun v ↦ ?_⟩
      · simp only [Pi.add_apply, Complex.ofReal_add, add_mul, sum_add_distrib, Complex.exp_add,
          he, he', map_mul]
      · rw [map_mul, Real.log_mul (by simpa using hγ) (by simpa using hγ'), hv, hv']
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
    carrier := {l | ∃ γ : K, γ ≠ 0 ∧ Complex.exp (∑ j, (l j : ℂ) * ℓ j) = σ γ ∧
      ∀ v : AbsoluteValue K ℝ, Real.log (v γ) = ∑ j, l j * Real.log (v (α j))}
    zero_mem' := ⟨1, one_ne_zero, by simp, by simp⟩
    neg_mem' := by
      rintro a ⟨γ, hγ, he, hv⟩
      refine ⟨γ⁻¹, inv_ne_zero hγ, ?_, fun v ↦ ?_⟩
      · simp only [Pi.neg_apply, Complex.ofReal_neg, neg_mul, sum_neg_distrib, Complex.exp_neg,
          he, map_inv₀]
      · rw [map_inv₀, Real.log_inv, hv]
        simp only [Pi.neg_apply, neg_mul, sum_neg_distrib] }

theorem intLattice_le_fracMult (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) : intLattice ι ≤ fracMult σ α ℓ := by
  intro l hl
  choose k hk using hl
  have hα0 : ∀ j, α j ≠ 0 := fun j h ↦ by
    have := hℓ j; rw [h, map_zero] at this; exact Complex.exp_ne_zero _ this
  refine ⟨∏ j, α j ^ k j, prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (hα0 j), ?_, fun v ↦ ?_⟩
  · rw [Complex.exp_sum, map_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [hk j, Complex.ofReal_intCast, Complex.exp_int_mul, hℓ j, map_zpow₀]
  · rw [map_prod, Real.log_prod (fun j _ ↦ by
      rw [map_zpow₀]; exact zpow_ne_zero _ ((AbsoluteValue.ne_zero_iff v).mpr (hα0 j)))]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_zpow₀, Real.log_zpow, hk j]

end Matveev
end

/- Matveev.MahlerDet -/
section
open NumberField Module Matrix Finset Polynomial

namespace Matveev.MahlerDet

open DiscHeight

section Algebra

variable {K : Type*} [Field K] [NumberField K]

lemma aeval_pow_mem {p : ℕ} (hp : p.Prime) (x : 𝓞 K) (f : ℤ[X]) (hf : aeval x f = 0) :
    aeval (x ^ p) f ∈ Ideal.span {(p : 𝓞 K)} := by
  have := Fact.mk hp
  have hmod : (expand ℤ p f - f ^ p).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_expand, ZMod.expand_card, sub_self]
  obtain ⟨g, hg⟩ : C (p : ℤ) ∣ expand ℤ p f - f ^ p := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have h := congrArg (fun q ↦ q.coeff i) hmod
    simp only [coeff_map, coeff_zero, eq_intCast] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
  have h1 : aeval (x ^ p) f = aeval x (expand ℤ p f - f ^ p) := by
    rw [map_sub, map_pow, hf, zero_pow hp.ne_zero, sub_zero, expand_aeval]
  rw [h1, hg, map_mul, aeval_C]
  refine Ideal.mul_mem_right _ _ ?_
  simp

lemma pow_eq_one_of_aeval_pow {x : K} (hx : IntermediateField.adjoin ℚ {x} = ⊤) (hx0 : x ≠ 0) {p : ℕ}
    (hp : 2 ≤ p) (h : aeval (x ^ p) (minpoly ℚ x) = 0) : ∃ n, 0 < n ∧ x ^ n = 1 := by
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  
  let pb := IntermediateField.adjoin.powerBasis hint
  let e : IntermediateField.adjoin ℚ {x} ≃ₐ[ℚ] K :=
    (IntermediateField.equivOfEq hx).trans IntermediateField.topEquiv
  have hlift : aeval (x ^ p) (minpoly ℚ pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]; exact h
  let φ : K →ₐ[ℚ] K := (pb.lift (x ^ p) hlift).comp
      (e.symm : K →ₐ[ℚ] IntermediateField.adjoin ℚ {x})
  have hφ : φ x = x ^ p := by
    have he : e.symm x = IntermediateField.AdjoinSimple.gen ℚ x := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    change pb.lift (x ^ p) hlift (e.symm x) = _
    rw [he, ← IntermediateField.adjoin.powerBasis_gen hint]
    exact pb.lift_gen _ _
  have hiter : ∀ k, (φ^[k]) x = x ^ p ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, hφ, ← pow_mul, pow_succ, mul_comm]
  
  have hroot : ∀ k, (φ^[k]) x ∈ (minpoly ℚ x).rootSet K := by
    intro k
    rw [mem_rootSet]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := congrArg φ ih
      rwa [map_zero, ← Polynomial.aeval_algHom_apply] at this
  obtain ⟨k, l, hkl, heq⟩ : ∃ k l : ℕ, k ≠ l ∧ (φ^[k]) x = (φ^[l]) x := by
    by_contra! hcon
    have hinj : Function.Injective fun k ↦ (⟨(φ^[k]) x, hroot k⟩ : (minpoly ℚ x).rootSet K) :=
      fun k l hkl ↦ by
        by_contra hne
        exact hcon k l hne (congrArg Subtype.val hkl)
    exact not_injective_infinite_finite _ hinj
  rw [hiter, hiter] at heq
  wlog hlt : k < l generalizing k l
  · exact this l k hkl.symm heq.symm (by omega)
  have hlt' : p ^ k < p ^ l := Nat.pow_lt_pow_right (by omega) hlt
  refine ⟨p ^ l - p ^ k, by omega, ?_⟩
  have h1 : x ^ p ^ k * x ^ (p ^ l - p ^ k) = x ^ p ^ k * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hlt'.le, mul_one, heq]
  exact mul_left_cancel₀ (pow_ne_zero _ hx0) h1

lemma adjoin_pow_eq_top {x : K} (hx : IntermediateField.adjoin ℚ {x} = ⊤) (hx0 : x ≠ 0) {p : ℕ}
    (hp : p.Prime) (hpd : finrank ℚ K + 1 < p) : IntermediateField.adjoin ℚ {x ^ p} = ⊤ := by
  set F := IntermediateField.adjoin ℚ {x ^ p} with hF
  let β : F := ⟨x ^ p, IntermediateField.mem_adjoin_simple_self ℚ (x ^ p)⟩
  
  suffices hxF : x ∈ F by
    rw [eq_top_iff, ← hx, IntermediateField.adjoin_simple_le_iff]
    exact hxF
  by_cases hβ : ∃ b : F, b ^ p = β
  · obtain ⟨b, hb⟩ := hβ
    have hb' : (b : K) ^ p = x ^ p := congrArg Subtype.val hb
    have hb0 : (b : K) ≠ 0 := fun h ↦ by
      rw [h, zero_pow hp.ne_zero] at hb'
      exact pow_ne_zero p hx0 hb'.symm
    by_cases h1 : x / b = 1
    · rw [div_eq_one_iff_eq hb0] at h1
      rw [h1]
      exact b.2
    · exfalso
      have hζ : IsPrimitiveRoot (x / (b : K)) p := by
        have hpow : (x / (b : K)) ^ p = 1 := by
          rw [div_pow, hb', div_self (pow_ne_zero p hx0)]
        rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
        · exact absurd (orderOf_eq_one_iff.mp h) h1
        · rw [← h]; exact IsPrimitiveRoot.orderOf _
      have hdeg : (p - 1) ≤ finrank ℚ K := by
        have h2 : (minpoly ℚ (x / (b : K))).natDegree ≤ finrank ℚ K :=
          minpoly.natDegree_le _
        rw [← cyclotomic_eq_minpoly_rat hζ hp.pos, natDegree_cyclotomic,
          Nat.totient_prime hp] at h2
        exact h2
      omega
  · exfalso
    push Not at hβ
    have hirr : Irreducible (X ^ p - C β) := irreducible_X_pow_sub_C_of_prime hp hβ
    have hmin : minpoly F x = X ^ p - C β := by
      refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C β hp.ne_zero)).symm
      simp [β, IntermediateField.algebraMap_apply]
    have h2 : (minpoly F x).natDegree ≤ finrank F K := minpoly.natDegree_le x
    rw [hmin, natDegree_X_pow_sub_C] at h2
    have h3 : finrank ℚ F * finrank F K = finrank ℚ K := finrank_mul_finrank ℚ F K
    have h4 : 0 < finrank ℚ F := finrank_pos
    have h5 : finrank F K ≤ finrank ℚ K := by
      rw [← h3]; exact Nat.le_mul_of_pos_left _ h4
    omega

lemma linearIndependent_power_basis_of_generator {x : K} (hx : IntermediateField.adjoin ℚ {x} = ⊤) :
    LinearIndependent ℚ fun i : Fin (finrank ℚ K) ↦ x ^ (i : ℕ) := by
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hdeg : (minpoly ℚ x).natDegree = finrank ℚ K := by
    rw [← IntermediateField.adjoin.finrank hint, hx, IntermediateField.finrank_top']
  have := linearIndependent_pow (K := ℚ) x
  rwa [hdeg] at this

end Algebra

section Det

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
 
theorem det_ineq (x : 𝓞 K) (f : ℤ[X]) (hf : f.Monic) (hfd : f.natDegree = finrank ℚ K)
    (hfx : aeval x f = 0) {p : ℕ} (hp : p.Prime) (hfp : aeval (x ^ p) f ≠ 0)
    (hli : LinearIndependent ℚ fun i : Fin (finrank ℚ K) ↦ (x : K) ^ (i : ℕ))
    (hlip : LinearIndependent ℚ fun i : Fin (finrank ℚ K) ↦ ((x : K) ^ p) ^ (i : ℕ)) :
    |(discr K : ℝ)| ^ 2 * (p : ℝ) ^ (2 * finrank ℚ K) ≤
      ((2 * finrank ℚ K : ℕ) : ℝ) ^ (2 * finrank ℚ K) *
        (∏ σ : K →+* ℂ, max ‖σ x‖ 1) ^ (2 * (2 * finrank ℚ K - 1) * (p + 1)) := by
  set d := finrank ℚ K with hd
  have hcard : Fintype.card (K →+* ℂ) = d := Embeddings.card K ℂ
  let e : Fin d ≃ (K →+* ℂ) := (Fintype.equivFinOfCardEq hcard).symm
  
  let v : Fin (d + d) → ℂ := Fin.addCases (fun i ↦ e i x) (fun i ↦ e i x ^ p)
  let P : Fin (d + d) → ℂ[X] := Fin.addCases (fun j ↦ X ^ (j : ℕ))
    (fun j ↦ X ^ (j : ℕ) * f.map (Int.castRingHom ℂ))
  have hfm : (f.map (Int.castRingHom ℂ)).Monic := hf.map _
  have hfmd : (f.map (Int.castRingHom ℂ)).natDegree = d := by rw [hf.natDegree_map, hfd]
  have hPd : ∀ i, (P i).natDegree = i := by
    intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp [P]
    · simp only [P, Fin.addCases_right]
      rw [(monic_X_pow _).natDegree_mul hfm, natDegree_X_pow, hfmd, Fin.val_natAdd, add_comm]
  have hPm : ∀ i, (P i).Monic := by
    intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [P, Fin.addCases_left]; exact monic_X_pow _
    · simp only [P, Fin.addCases_right]; exact (monic_X_pow _).mul hfm
  have hV : (of fun i j ↦ (P j).eval (v i)).det = (vandermonde v).det :=
    (det_eval_matrixOfPolynomials_eq_det_vandermonde v P hPd hPm).symm
  
  have heval : ∀ (σ : K →+* ℂ) (y : 𝓞 K), (f.map (Int.castRingHom ℂ)).eval (σ (y : K)) =
      σ ((aeval y f : 𝓞 K) : K) := by
    intro σ y
    have h := hom_eval₂ f (algebraMap ℤ (𝓞 K)) (σ.comp (algebraMap (𝓞 K) K)) y
    rw [eval_map, aeval_def]
    refine (Eq.trans ?_ h.symm)
    congr 1
    exact RingHom.ext_int _ _
  
  let wA : (K →+* ℂ) → 𝓞 K := fun τ ↦ x ^ ((e.symm τ : Fin d) : ℕ)
  let wB : (K →+* ℂ) → 𝓞 K := fun τ ↦ aeval (x ^ p) f * (x ^ p) ^ ((e.symm τ : Fin d) : ℕ)
  let EA := emb fun τ ↦ (wA τ : K)
  let EB := emb fun τ ↦ (wB τ : K)
  have hblock : (of fun i j ↦ (P j).eval (v i)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (EA.submatrix e e) 0
        (of fun i j : Fin d ↦ (e i (x : K) ^ p) ^ (j : ℕ)) (EB.submatrix e e) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [P, v, EA, wA, emb]
    · simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, of_apply,
        P, v, Fin.addCases_left, Fin.addCases_right, fromBlocks_apply₁₂, Matrix.zero_apply,
        eval_mul, heval, hfx]
      simp
    · simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, of_apply,
        P, v, Fin.addCases_left, Fin.addCases_right, fromBlocks_apply₂₁, eval_pow, eval_X]
    · simp only [submatrix_apply, finSumFinEquiv_apply_right, of_apply,
        P, v, Fin.addCases_right, fromBlocks_apply₂₂, eval_mul, eval_pow, eval_X, EB, wB, emb,
        Equiv.symm_apply_apply]
      have h1 := heval (e i) (x ^ p)
      have h2 : (e i) (((x ^ p : 𝓞 K) : K)) = (e i) (x : K) ^ p := by
        rw [← map_pow]; rfl
      rw [h2] at h1
      rw [h1, ← map_pow, ← map_pow, ← map_mul]
      congr 1
      rw [mul_comm]
      rfl
  have hdet : (vandermonde v).det = EA.det * EB.det := by
    rw [← hV, ← det_submatrix_equiv_self finSumFinEquiv, hblock, det_fromBlocks_zero₁₂,
      det_submatrix_equiv_self, det_submatrix_equiv_self]
  
  have hA0 : EA.det ≠ 0 := by
    refine det_emb_ne_zero _ ?_
    have := hli.comp e.symm e.symm.injective
    convert this using 1
    funext τ
    simp [wA]
  have hfK : ((aeval (x ^ p) f : 𝓞 K) : K) ≠ 0 := by
    simpa using hfp
  have hB0 : EB.det ≠ 0 := by
    refine det_emb_ne_zero _ ?_
    have h1 := hlip.comp e.symm e.symm.injective
    have h2 := h1.map' (LinearMap.mulLeft ℚ ((aeval (x ^ p) f : 𝓞 K) : K))
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hfK))
    convert h2 using 1
    funext τ
    simp [wB]
  have hA := discr_mul_absNorm_sq_le (⊤ : Ideal (𝓞 K)) wA (fun _ ↦ trivial) hA0
  have hB := discr_mul_absNorm_sq_le (Ideal.span {(p : 𝓞 K)}) wB
    (fun τ ↦ Ideal.mul_mem_right _ _ (aeval_pow_mem hp x f hfx)) hB0
  rw [Ideal.absNorm_top, Nat.cast_one, one_pow, mul_one] at hA
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hB
  push_cast at hB
  
  set M := ∏ σ : K →+* ℂ, max ‖σ x‖ 1 with hM
  have hH := norm_det_sq_le (vandermonde v) (fun i ↦ max ‖v i‖ 1 ^ (2 * d - 1))
    (fun i ↦ by positivity) (fun i j ↦ by
      rw [vandermonde_apply, norm_pow]
      calc ‖v i‖ ^ (j : ℕ) ≤ max ‖v i‖ 1 ^ (j : ℕ) := by gcongr; exact le_max_left _ _
        _ ≤ max ‖v i‖ 1 ^ (2 * d - 1) := by
            refine pow_le_pow_right₀ (le_max_right _ _) ?_
            have := j.2
            omega)
  have hmaxp : ∀ r : ℝ, 0 ≤ r → max (r ^ p) 1 = max r 1 ^ p := fun r hr ↦ by
    rcases le_total r 1 with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_one₀ hr h), one_pow]
    · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]
  have hprodv : ∏ i, max ‖v i‖ 1 = M ^ (p + 1) := by
    rw [Fin.prod_univ_add]
    simp only [v, Fin.addCases_left, Fin.addCases_right, norm_pow, hmaxp _ (norm_nonneg _)]
    rw [prod_pow, e.prod_comp (fun σ : K →+* ℂ ↦ max ‖σ x‖ 1), ← hM, pow_succ, mul_comm]
  rw [prod_pow, hprodv, Fintype.card_fin] at hH
  have hcomb : |(discr K : ℝ)| ^ 2 * (p : ℝ) ^ (2 * d) ≤ ‖(vandermonde v).det‖ ^ 2 := by
    rw [hdet, norm_mul, mul_pow]
    calc |(discr K : ℝ)| ^ 2 * (p : ℝ) ^ (2 * d) =
          |(discr K : ℝ)| * (|(discr K : ℝ)| * ((p : ℝ) ^ d) ^ 2) := by
            rw [← pow_mul, mul_comm d 2]; ring
      _ ≤ _ := mul_le_mul hA hB (by positivity) (by positivity)
  refine hcomb.trans (hH.trans_eq ?_)
  rw [two_mul d, ← pow_mul, ← pow_mul]
  congr 2
  ring

end Det

section Main

variable {K : Type*} [Field K] [NumberField K]

theorem discr_sq_mul_le (x : 𝓞 K) (hx : IntermediateField.adjoin ℚ {(x : K)} = ⊤) (hx0 : x ≠ 0)
    (hroot : ∀ n, 0 < n → (x : K) ^ n ≠ 1) {p : ℕ} (hp : p.Prime) (hpd : finrank ℚ K + 1 < p) :
    |(discr K : ℝ)| ^ 2 * (p : ℝ) ^ (2 * finrank ℚ K) ≤
      ((2 * finrank ℚ K : ℕ) : ℝ) ^ (2 * finrank ℚ K) *
        (∏ σ : K →+* ℂ, max ‖σ x‖ 1) ^ (2 * (2 * finrank ℚ K - 1) * (p + 1)) := by
  have hxK : (x : K) ≠ 0 := by simpa using hx0
  have hint : IsIntegral ℤ (x : K) := x.isIntegral_coe
  have hintQ : IsIntegral ℚ (x : K) := Algebra.IsIntegral.isIntegral _
  set f := minpoly ℤ (x : K) with hf
  have hmap : minpoly ℚ (x : K) = f.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hmonic : f.Monic := minpoly.monic hint
  have hdeg : f.natDegree = finrank ℚ K := by
    rw [← hmonic.natDegree_map (algebraMap ℤ ℚ), ← hmap, ← IntermediateField.adjoin.finrank hintQ, hx,
      IntermediateField.finrank_top']
  have hcoe : ∀ (y : 𝓞 K) (g : ℤ[X]), ((aeval y g : 𝓞 K) : K) = aeval (y : K) g := fun y g ↦
    (aeval_algebraMap_apply K y g).symm
  have hfx : aeval x f = 0 := by
    have h := (hcoe x f).trans (minpoly.aeval ℤ (x : K))
    exact RingOfIntegers.coe_eq_zero_iff.mp h
  have hfp : aeval (x ^ p) f ≠ 0 := fun h ↦ by
    have h1 : aeval ((x : K) ^ p) f = 0 := by
      have h2 := hcoe (x ^ p) f
      rw [h] at h2
      have h3 : ((x ^ p : 𝓞 K) : K) = (x : K) ^ p := map_pow _ _ _
      rw [h3] at h2
      rw [← h2]
      rfl
    have h4 : aeval ((x : K) ^ p) (minpoly ℚ (x : K)) = 0 := by
      rw [hmap, aeval_map_algebraMap]; exact h1
    obtain ⟨n, hn, hxn⟩ := pow_eq_one_of_aeval_pow hx hxK hp.two_le h4
    exact hroot n hn hxn
  exact det_ineq x f hmonic hdeg hfx hp hfp (linearIndependent_power_basis_of_generator hx)
    (linearIndependent_power_basis_of_generator (adjoin_pow_eq_top hx hxK hp hpd))

end Main

end Matveev.MahlerDet
end

/- Matveev.MixedField -/
section
open Polynomial NumberField Height

namespace Matveev

universe u

lemma irreducible_X_sq_add_one {E : Type*} [Field E] (τ : E →+* ℂ) (hτ : ∀ x, (τ x).im = 0) :
    Irreducible (X ^ 2 + 1 : E[X]) := by
  have hdeg : (X ^ 2 + 1 : E[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x hx ↦ ?_
  have hx' : x ^ 2 + 1 = 0 := by simpa using hx
  have h : τ x ^ 2 + 1 = 0 := by rw [← map_pow, ← map_one τ, ← map_add, hx', map_zero]
  have hre := congrArg Complex.re h
  simp only [sq, Complex.add_re, Complex.mul_re, hτ x, Complex.one_re, Complex.zero_re,
    mul_zero, sub_zero] at hre
  nlinarith [mul_self_nonneg (τ x).re]

theorem exists_imag_ext {E : Type u} [Field E] [NumberField E] (τ : E →+* ℂ)
    (hτ : ∀ x, (τ x).im = 0) :
    ∃ (F : Type u) (_ : Field F) (_ : NumberField F) (g : E →+* F) (τ' : F →+* ℂ) (ii : F),
      τ'.comp g = τ ∧ τ' ii = Complex.I ∧ logHeight₁ ii = 0 ∧
      Module.finrank ℚ F = 2 * Module.finrank ℚ E ∧
      ∀ {ι : Type*} (α : ι → E), IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
        IntermediateField.adjoin ℚ (Set.range (fun o : Option ι ↦ o.elim ii (fun j ↦ g (α j))))
          = ⊤ := by
  set f : E[X] := X ^ 2 + 1 with hf
  have : Fact (Irreducible f) := ⟨irreducible_X_sq_add_one τ hτ⟩
  have hf0 : f ≠ 0 := Irreducible.ne_zero Fact.out
  have hdeg : f.natDegree = 2 := by rw [hf]; compute_degree!
  have : Module.Finite E (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
  have : NumberField (AdjoinRoot f) := NumberField.of_module_finite E (AdjoinRoot f)
  have hroot : AdjoinRoot.root f ^ 2 + 1 = 0 := by
    have := AdjoinRoot.mk_self (f := f)
    rw [hf, map_add, map_pow, AdjoinRoot.mk_X, map_one] at this
    exact this
  have hI : f.eval₂ τ Complex.I = 0 := by
    rw [hf]; simp [Complex.I_sq]
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, AdjoinRoot.of f,
    AdjoinRoot.lift τ Complex.I hI, AdjoinRoot.root f, ?_, AdjoinRoot.lift_root hI, ?_, ?_, ?_⟩
  · ext x
    simp
  · 
    have h4 : AdjoinRoot.root f ^ 4 = 1 := by
      have h2 : AdjoinRoot.root f ^ 2 = -1 := eq_neg_of_add_eq_zero_left hroot
      calc AdjoinRoot.root f ^ 4 = (AdjoinRoot.root f ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h2]; ring
    have := logHeight₁_pow (AdjoinRoot.root f) 4
    rw [h4, logHeight₁_one] at this
    push_cast at this
    linarith
  · have h := Module.finrank_mul_finrank ℚ E (AdjoinRoot f)
    have h2 : Module.finrank E (AdjoinRoot f) = 2 := by
      rw [← hdeg]; exact finrank_quotient_span_eq_natDegree
    rw [h2] at h
    rw [← h]; ring
  · intro ι α hK
    set M := IntermediateField.adjoin ℚ
      (Set.range (fun o : Option ι ↦ o.elim (AdjoinRoot.root f) (fun j ↦ AdjoinRoot.of f (α j))))
      with hM
    have hrootM : AdjoinRoot.root f ∈ M := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    have hg : ∀ x : E, AdjoinRoot.of f x ∈ M := by
      intro x
      have hx : x ∈ IntermediateField.adjoin ℚ (Set.range α) := by rw [hK]; trivial
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact IntermediateField.subset_adjoin ℚ _ ⟨some j, rfl⟩
      | algebraMap r =>
        have : AdjoinRoot.of f (algebraMap ℚ E r) = algebraMap ℚ (AdjoinRoot f) r :=
          (IsScalarTower.algebraMap_apply ℚ E (AdjoinRoot f) r).symm
        rw [this]
        exact IntermediateField.algebraMap_mem M r
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    rw [eq_top_iff]
    rintro x -
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
        exact mul_mem (hg a) (pow_mem hrootM n)

end Matveev
end

/- Matveev.PeriodCheck -/
section
open Finset

namespace Matveev

namespace PackedCheck

def geo (w M d : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul (Nat.succ w) M)) 1)
    (Nat.sub (Nat.pow 2 (Nat.mul (Nat.succ w) d)) 1)

def geoSum (w M : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  l.foldr (fun t r ↦ Nat.add (Nat.mul t.2 (geo w M t.1)) r) 0

def quotSum (M : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  l.foldr (fun t r ↦ Nat.add (Nat.mul t.2 (Nat.div M t.1)) r) 0

def valSum (l : List (ℕ × ℕ)) : ℕ := l.foldr (fun t r ↦ Nat.add t.2 r) 0

def divs (M : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  l.foldr (fun t r ↦ and (and (Nat.ble 1 t.1) (Nat.beq (Nat.mod M t.1) 0)) r) true

def top (w M : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul (Nat.succ w) M)) 1

def hi (w M : ℕ) : ℕ := Nat.mul (Nat.pow 2 w) (geo w M 1)

def ind (w K c : ℕ) : ℕ := Nat.mul c (Nat.sub (geo w K 1) 1)

def packed (w M K c : ℕ) (neg pos : List (ℕ × ℕ)) : ℕ :=
  Nat.sub (Nat.add (Nat.div (Nat.sub
    (Nat.add (geoSum w M neg) (Nat.mul (valSum neg) (top w M)))
    (Nat.add (geoSum w M pos) (Nat.mul (valSum pos) (top w M))))
      (Nat.sub (Nat.pow 2 (Nat.succ w)) 1)) (hi w M)) (ind w K c)

def checkAt (w M K c : ℕ) (neg pos : List (ℕ × ℕ)) (X : ℕ) : Bool :=
  and (and (and (divs M neg) (divs M pos)) (and (Nat.beq (quotSum M neg) (quotSum M pos))
    (and (Nat.ble (Nat.succ (Nat.add (Nat.add (valSum neg) (valSum pos)) c)) (Nat.pow 2 w))
      (and (Nat.ble 1 K) (Nat.ble K M)))))
  (and (Nat.beq
    (Nat.add (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ w)) 1) (Nat.add X (ind w K c)))
      (Nat.add (geoSum w M pos) (Nat.mul (valSum pos) (top w M))))
    (Nat.add (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ w)) 1) (hi w M))
      (Nat.add (geoSum w M neg) (Nat.mul (valSum neg) (top w M)))))
  (Nat.beq (Nat.land X (hi w M)) (hi w M)))

def check (w M K c : ℕ) (neg pos : List (ℕ × ℕ)) : Bool :=
  checkAt w M K c neg pos (packed w M K c neg pos)

def weights (neg pos : List (ℕ × ℕ)) : List (ℕ × ℤ) :=
  neg.map (fun t ↦ (t.1, -(t.2 : ℤ))) ++ pos.map fun t ↦ (t.1, (t.2 : ℤ))

lemma geo_eq (w : ℕ) {M d : ℕ} (hd : 0 < d) (h : d ∣ M) :
    geo w M d = ∑ j ∈ range (M / d), (2 ^ (w + 1)) ^ (d * j) := by
  obtain ⟨q, rfl⟩ := h
  have h2 : 2 ≤ (2 ^ (w + 1)) ^ d := by
    rw [← pow_mul]
    exact le_self_pow₀ (by norm_num) (Nat.mul_pos (Nat.succ_pos w) hd).ne'
  have e := Nat.geomSum_eq h2 q
  rw [Nat.mul_div_cancel_left q hd]
  simp only [pow_mul]
  rw [e]
  change (2 ^ ((w + 1) * (d * q)) - 1) / (2 ^ ((w + 1) * d) - 1) = _
  rw [pow_mul, pow_mul, pow_mul]

lemma divs_iff {M : ℕ} {l : List (ℕ × ℕ)} (h : divs M l = true) :
    ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [divs, List.foldr_cons, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨Nat.le_of_ble_eq_true h1, Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2)⟩
    · exact ih h3 s hs

lemma geoSum_eq (w : ℕ) {M : ℕ} {l : List (ℕ × ℕ)} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M) :
    ((geoSum w M l : ℕ) : ℤ) = (l.map fun t ↦
      (t.2 : ℤ) * ∑ j ∈ range (M / t.1), ((2 : ℤ) ^ (w + 1)) ^ (t.1 * j)).sum := by
  induction l with
  | nil => simp [geoSum]
  | cons t l ih =>
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    obtain ⟨hd, hdvd⟩ := hl t List.mem_cons_self
    have e : geoSum w M (t :: l) = t.2 * geo w M t.1 + geoSum w M l := rfl
    rw [e, Nat.cast_add, Nat.cast_mul, h1, geo_eq w hd hdvd]
    simp

lemma quotSum_eq (M : ℕ) (l : List (ℕ × ℕ)) :
    ((quotSum M l : ℕ) : ℤ) = (l.map fun t ↦ (t.2 : ℤ) * ((M / t.1 : ℕ) : ℤ)).sum := by
  induction l with
  | nil => simp [quotSum]
  | cons t l ih =>
    have e : quotSum M (t :: l) = t.2 * (M / t.1) + quotSum M l := rfl
    rw [e, Nat.cast_add, Nat.cast_mul, ih]
    simp

lemma valSum_eq (l : List (ℕ × ℕ)) : ((valSum l : ℕ) : ℤ) = (l.map fun t ↦ (t.2 : ℤ)).sum := by
  induction l with
  | nil => simp [valSum]
  | cons t l ih =>
    have e : valSum (t :: l) = t.2 + valSum l := rfl
    rw [e, Nat.cast_add, ih]
    simp

lemma sum_map_neg' {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map fun t ↦ -f t).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma sum_weights (neg pos : List (ℕ × ℕ)) (g : ℕ → ℤ) :
    ((weights neg pos).map fun t ↦ t.2 * g t.1).sum =
      (pos.map fun t ↦ (t.2 : ℤ) * g t.1).sum - (neg.map fun t ↦ (t.2 : ℤ) * g t.1).sum := by
  rw [weights, List.map_append, List.sum_append, List.map_map, List.map_map]
  have e : (neg.map ((fun t : ℕ × ℤ ↦ t.2 * g t.1) ∘ fun t ↦ (t.1, -(t.2 : ℤ)))).sum =
      -(neg.map fun t ↦ (t.2 : ℤ) * g t.1).sum := by
    rw [← sum_map_neg']
    congr 2
    funext t
    simp
  rw [e]
  simp only [Function.comp_def]
  ring

lemma checkAt_sound {w M K c : ℕ} {neg pos : List (ℕ × ℕ)} {X : ℕ}
    (h : checkAt w M K c neg pos X = true) :
    (∀ t ∈ weights neg pos, 0 < t.1 ∧ t.1 ∣ M) ∧
      ((weights neg pos).map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0 ∧ 0 < M ∧
      ∀ n < M, ((if 1 ≤ n ∧ n < K then c else 0 : ℕ) : ℤ) ≤ E (weights neg pos) n := by
  simp only [checkAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hn, hp⟩, hbal, hsize, hK1, hKM⟩, hX, hland⟩ := h
  replace hn := divs_iff hn
  replace hp := divs_iff hp
  replace hbal := Nat.eq_of_beq_eq_true hbal
  replace hsize := Nat.le_of_ble_eq_true hsize
  replace hK1 := Nat.le_of_ble_eq_true hK1
  replace hKM := Nat.le_of_ble_eq_true hKM
  replace hX := Nat.eq_of_beq_eq_true hX
  replace hland := Nat.eq_of_beq_eq_true hland
  have hM : 0 < M := by omega
  have hl : ∀ t ∈ weights neg pos, 0 < t.1 ∧ t.1 ∣ M := by
    intro t ht
    rw [weights, List.mem_append, List.mem_map, List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact hn s hs
    · exact hp s hs
  have hbal' : ((weights neg pos).map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0 := by
    rw [sum_weights neg pos fun d ↦ ((M / d : ℕ) : ℤ), ← quotSum_eq, ← quotSum_eq, hbal, sub_self]
  refine ⟨hl, hbal', hM, fun n hn' ↦ ?_⟩
  
  have habs : ((weights neg pos).map fun t ↦ |t.2|).sum = (valSum neg + valSum pos : ℕ) := by
    rw [weights, List.map_append, List.sum_append, List.map_map, List.map_map, Nat.cast_add,
      valSum_eq, valSum_eq]
    congr 1
    · congr 2; funext t; simp
    · congr 2; funext t; simp
  have hsum : ((weights neg pos).map Prod.snd).sum = (valSum pos : ℤ) - valSum neg := by
    have e := sum_weights neg pos fun _ ↦ 1
    simp only [mul_one] at e
    rw [valSum_eq, valSum_eq, ← e]
  set b : ℕ → ℕ := fun n ↦ if 1 ≤ n ∧ n < K then c else 0 with hb
  
  have hB : 2 ≤ 2 ^ (w + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero w)
  have hgeo : ∀ N, geo w N 1 = ∑ j ∈ range N, (2 ^ (w + 1)) ^ j := fun N ↦ by
    have := geo_eq w one_pos (one_dvd N)
    simpa using this
  have hhi : hi w M = pack (2 ^ (w + 1)) M fun _ ↦ 2 ^ w := by
    change 2 ^ w * geo w M 1 = _
    rw [hgeo, pack, mul_sum]
  have hind : ind w K c = pack (2 ^ (w + 1)) M b := by
    change c * (geo w K 1 - 1) = _
    have h1 : pack (2 ^ (w + 1)) M b = ∑ n ∈ range K, b n * (2 ^ (w + 1)) ^ n := by
      rw [pack]
      refine (sum_subset (range_subset_range.mpr hKM) fun n _ hn ↦ ?_).symm
      have : ¬(1 ≤ n ∧ n < K) := fun h ↦ hn (mem_range.mpr h.2)
      simp [hb, this]
    rw [h1, hgeo]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hK1
    have e0 : b 0 = 0 := by simp [hb]
    rw [hk, sum_range_succ', sum_range_succ', pow_zero, Nat.add_sub_cancel, mul_sum, e0, zero_mul, add_zero]
    refine sum_congr rfl fun i hi ↦ ?_
    have : 1 ≤ i + 1 ∧ i + 1 < K := by have := mem_range.mp hi; omega
    simp only [hb]
    rw [ite_eq_left this]
  refine packed_sound (w := w) hM hl hbal' b (c := c) (fun n ↦ ?_) ?_ (X := X) ?_ ?_ hn'
  · simp only [hb]; split_ifs <;> omega
  · rw [habs]
    have hs : valSum neg + valSum pos + c < 2 ^ w := hsize
    exact_mod_cast hs
  · have h1 : (2 ^ (w + 1) - 1) * (X + ind w K c) + (geoSum w M pos + valSum pos * top w M) =
        (2 ^ (w + 1) - 1) * hi w M + (geoSum w M neg + valSum neg * top w M) := hX
    have ht : ((top w M : ℕ) : ℤ) = ((2 : ℤ) ^ (w + 1)) ^ M - 1 := by
      change ((2 ^ ((w + 1) * M) - 1 : ℕ) : ℤ) = _
      rw [Nat.cast_sub Nat.one_le_two_pow, ← pow_mul]
      push_cast
      ring
    have hZ := congrArg (fun x : ℕ ↦ (x : ℤ)) h1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ (w + 1)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, ht] at hZ
    have hS := sum_weights neg pos fun d ↦ ∑ j ∈ range (M / d), ((2 : ℤ) ^ (w + 1)) ^ (d * j)
    rw [← geoSum_eq w hn, ← geoSum_eq w hp] at hS
    rw [hS, hsum, ← hind, ← hhi]
    linear_combination hZ
  · rw [← hhi]; exact hland

theorem check_sound {w M K c : ℕ} {neg pos : List (ℕ × ℕ)} (h : check w M K c neg pos = true)
    {n : ℕ} (hn : n < M) :
    ((if 1 ≤ n ∧ n < K then c else 0 : ℕ) : ℤ) ≤ E (weights neg pos) n :=
  (checkAt_sound h).2.2.2 n hn

lemma E_mod {l : List (ℕ × ℤ)} {M : ℕ} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M)
    (hbal : (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0) (n : ℕ) :
    E l n = E l (n % M) := by
  have key : ∀ l : List (ℕ × ℤ), (∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M) → E l n =
      E l (n % M) + (n / M : ℕ) * (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum := by
    intro l
    induction l with
    | nil => simp [E]
    | cons t l ih =>
      intro hl
      have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
      obtain ⟨hd, q, hq⟩ := hl t List.mem_cons_self
      have hMd : M / t.1 = q := by rw [hq]; exact Nat.mul_div_cancel_left q hd
      have e : n / t.1 = n % M / t.1 + n / M * q := by
        conv_lhs => rw [← Nat.mod_add_div n M]
        rw [show n % M + M * (n / M) = n % M + t.1 * (n / M * q) by
          conv_lhs => rw [show M * (n / M) = t.1 * q * (n / M) by rw [← hq]]
          ring]
        exact Nat.add_mul_div_left _ _ hd
      simp only [E, List.map_cons, List.sum_cons] at h1 ⊢
      rw [h1, hMd, e]
      push_cast
      ring
  rw [key l hl, hbal, mul_zero, add_zero]

theorem check_nonneg {w M K c : ℕ} {neg pos : List (ℕ × ℕ)} (h : check w M K c neg pos = true)
    (n : ℕ) : 0 ≤ E (weights neg pos) n := by
  obtain ⟨hl, hbal, hM, hE⟩ := checkAt_sound h
  rw [E_mod hl hbal]
  exact (Int.natCast_nonneg _).trans (hE _ (Nat.mod_lt n hM))

end PackedCheck

end Matveev
end
