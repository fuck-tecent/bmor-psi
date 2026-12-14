import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.KummerField -/
section
open NumberField IntermediateField Module Polynomial
open scoped IntermediateField

namespace Matveev

theorem one_le_norm_mul_house_pow {F : Type*} [Field F] [NumberField F] (τ : F →+* ℂ) {x : F}
    (hx : IsIntegral ℤ x) (hx0 : x ≠ 0) :
    1 ≤ ‖τ x‖ * house x ^ (finrank ℚ F - 1) := by
  refine le_trans ?_ (norm_norm_le_norm_mul_house_pow x τ)
  set y : 𝓞 F := ⟨x, hx⟩
  have hy : y ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  have hc : ((Algebra.norm ℚ x : ℚ) : ℝ) = ((Algebra.norm ℤ y : ℤ) : ℝ) := by
    rw [show Algebra.norm ℚ x = Algebra.norm ℚ (y : F) from rfl, ← Algebra.coe_norm_int,
      Rat.cast_intCast]
  rw [← Rat.norm_cast_real, Real.norm_eq_abs, hc, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hy)

lemma house_le_of {F : Type*} [Field F] [NumberField F] {x : F} {G : ℝ} (hG : 0 ≤ G)
    (h : ∀ τ : F →+* ℂ, ‖τ x‖ ≤ G) : house x ≤ G := by
  rw [house_eq_sup']
  have : (Finset.univ.sup' Finset.univ_nonempty fun φ : F →+* ℂ ↦ ‖φ x‖₊) ≤ G.toNNReal :=
    Finset.sup'_le _ _ fun τ _ ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hG]; exact h τ
  exact (NNReal.coe_le_coe.mpr this).trans_eq (Real.coe_toNNReal _ hG)

theorem finrank_finset_sup_le {ι : Type*} (s : Finset ι)
    (E : ι → IntermediateField ℚ ℂ) {b : ℕ} (hE : ∀ i, finrank ℚ (E i) ≤ b) :
    finrank ℚ ((s.sup E : IntermediateField ℚ ℂ)) ≤ b ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul (hE i) ih)

variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) {r : ℕ} (ω : Fin r → ℂ)

noncomputable def supRoots : IntermediateField ℚ ℂ :=
  (Finset.univ : Finset (Fin r)).sup fun i ↦ ℚ⟮ω i⟯

noncomputable def rootField : IntermediateField ℚ ℂ :=
  σ.toRatAlgHom.fieldRange ⊔ supRoots ω

lemma mem_rootField_σ (x : K) : σ x ∈ rootField σ ω :=
  (le_sup_left : σ.toRatAlgHom.fieldRange ≤ rootField σ ω) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)

lemma mem_rootField_ω (i : Fin r) : ω i ∈ rootField σ ω :=
  (le_sup_right : supRoots ω ≤ rootField σ ω)
    ((Finset.le_sup (f := fun i ↦ (ℚ⟮ω i⟯ : IntermediateField ℚ ℂ)) (Finset.mem_univ i) :
      ℚ⟮ω i⟯ ≤ supRoots ω) (mem_adjoin_simple_self ℚ (ω i)))

noncomputable def rootFieldι : K →+* rootField σ ω :=
  σ.codRestrict (rootField σ ω) (mem_rootField_σ σ ω)

@[simp] lemma rootFieldι_coe (x : K) : ((rootFieldι σ ω x : rootField σ ω) : ℂ) = σ x := rfl

noncomputable def rootFieldω (i : Fin r) : rootField σ ω := ⟨ω i, mem_rootField_ω σ ω i⟩

variable {k : ℕ} (hk : 0 < k) {α : Fin r → K} (hω : ∀ i, ω i ^ k = σ (α i))
include hk hω

lemma isIntegral_ω (i : Fin r) : IsIntegral ℚ (ω i) := by
  refine IsIntegral.of_pow hk ?_
  rw [hω i]
  exact (Algebra.IsIntegral.isIntegral (R := ℚ) (α i)).map σ.toRatAlgHom

lemma finrank_adjoin_ω_le (i : Fin r) : finrank ℚ ℚ⟮ω i⟯ ≤ k * finrank ℚ K := by
  have hint := isIntegral_ω σ ω hk hω i
  rw [adjoin.finrank hint]
  set P := minpoly ℚ (α i)
  have hP : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (α i))
  have hXk : (X ^ k : ℚ[X]).Monic := monic_X_pow k
  have hQ : (P.comp (X ^ k)).Monic :=
    hP.comp hXk (by rw [natDegree_X_pow]; exact hk.ne')
  have hroot : aeval (ω i) (P.comp (X ^ k)) = 0 := by
    rw [aeval_comp, map_pow, aeval_X, hω i]
    change aeval (σ.toRatAlgHom (α i)) P = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hdeg := minpoly.degree_le_of_ne_zero ℚ (ω i) hQ.ne_zero hroot
  have hnat := natDegree_le_natDegree hdeg
  rw [natDegree_comp, natDegree_X_pow] at hnat
  have hPD : P.natDegree ≤ finrank ℚ K := minpoly.natDegree_le (α i)
  calc (minpoly ℚ (ω i)).natDegree ≤ P.natDegree * k := hnat
    _ ≤ finrank ℚ K * k := Nat.mul_le_mul_right k hPD
    _ = k * finrank ℚ K := mul_comm _ _

theorem finrank_rootField_le : finrank ℚ (rootField σ ω) ≤ finrank ℚ K * (k * finrank ℚ K) ^ r := by
  classical
  have h1 : finrank ℚ σ.toRatAlgHom.fieldRange = finrank ℚ K :=
    (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finrank_eq.symm
  have h2 := finrank_finset_sup_le Finset.univ (fun i ↦ ℚ⟮ω i⟯) (finrank_adjoin_ω_le σ ω hk hω)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  change finrank ℚ (supRoots ω) ≤ _ at h2
  calc finrank ℚ (rootField σ ω) ≤ _ := finrank_sup_le _ _
    _ ≤ finrank ℚ K * (k * finrank ℚ K) ^ r := by rw [h1]; exact Nat.mul_le_mul_left _ h2

lemma finiteDimensional_rootField : FiniteDimensional ℚ (rootField σ ω) := by
  classical
  have : FiniteDimensional ℚ σ.toRatAlgHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv
  have : ∀ i, FiniteDimensional ℚ ℚ⟮ω i⟯ := fun i ↦ adjoin.finiteDimensional
    (isIntegral_ω σ ω hk hω i)
  have : FiniteDimensional ℚ (supRoots ω) := by
    have : ∀ s : Finset (Fin r),
        FiniteDimensional ℚ ((s.sup fun i ↦ ℚ⟮ω i⟯ : IntermediateField ℚ ℂ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sup_empty]
        infer_instance
      | insert i s hi ih =>
        rw [Finset.sup_insert]
        infer_instance
    exact this _
  unfold rootField
  infer_instance

lemma numberField_rootField : NumberField (rootField σ ω) where
  to_finiteDimensional := finiteDimensional_rootField σ ω hk hω

omit hk in
lemma rootFieldω_pow (i : Fin r) : rootFieldω σ ω i ^ k = rootFieldι σ ω (α i) := by
  apply Subtype.ext
  change ω i ^ k = σ (α i)
  exact hω i

lemma isIntegral_δω {δ : ℕ} {i : Fin r} (hδα : IsIntegral ℤ ((δ : K) * α i)) :
    IsIntegral ℤ ((δ : rootField σ ω) * rootFieldω σ ω i) := by
  refine IsIntegral.of_pow hk ?_
  have e : ((δ : rootField σ ω) * rootFieldω σ ω i) ^ k =
      (δ : rootField σ ω) ^ (k - 1) * rootFieldι σ ω ((δ : K) * α i) := by
    rw [mul_pow, rootFieldω_pow σ ω hω, map_mul, map_natCast, ← mul_assoc, ← pow_succ]
    congr 2; omega
  rw [e]
  exact (isIntegral_algebraMap.pow _).mul (hδα.map (rootFieldι σ ω).toIntAlgHom)

variable [NumberField (rootField σ ω)]

omit hk hω in
 
lemma house_ι_le (β : K) : house (rootFieldι σ ω β) ≤ house β :=
  house_le_of (house_nonneg β) fun τ ↦ norm_embedding_le_house β (τ.comp (rootFieldι σ ω))

lemma house_δω_le {δ : ℕ} {G : ℝ} {i : Fin r} (hδG : (δ : ℝ) ≤ G)
    (hG : house ((δ : K) * α i) ≤ G) :
    house ((δ : rootField σ ω) * rootFieldω σ ω i) ≤ G := by
  have hG0 : 0 ≤ G := (Nat.cast_nonneg δ).trans hδG
  refine house_le_of hG0 fun τ ↦ ?_
  have e : τ ((δ : rootField σ ω) * rootFieldω σ ω i) ^ k =
      (δ : ℂ) ^ (k - 1) * (τ.comp (rootFieldι σ ω)) ((δ : K) * α i) := by
    rw [← map_pow, mul_pow, rootFieldω_pow σ ω hω, RingHom.comp_apply]
    simp only [map_mul, map_pow, map_natCast]
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  have hb : ‖τ ((δ : rootField σ ω) * rootFieldω σ ω i)‖ ^ k ≤ G ^ k := by
    rw [← norm_pow, e, norm_mul, norm_pow, Complex.norm_natCast]
    calc (δ : ℝ) ^ (k - 1) * ‖(τ.comp (rootFieldι σ ω)) ((δ : K) * α i)‖
        ≤ G ^ (k - 1) * G := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg δ) hδG _)
          ((norm_embedding_le_house _ _).trans hG) (norm_nonneg _) (pow_nonneg hG0 _)
      _ = G ^ k := by rw [← pow_succ]; congr 1; omega
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hG0 hk.ne').mp hb

end Matveev
end

/- Matveev.KummerProof -/
section
open Finset Polynomial

namespace Matveev

namespace KummerProof

lemma exists_conj_neg {K A : Type*} [Field K] [Field A] [Algebra K A] [Normal K A] {u : A} {a : K}
    (hu2 : u ^ 2 = algebraMap K A a) (hu : ∀ x : K, u ≠ algebraMap K A x) :
    ∃ σ : A ≃ₐ[K] A, σ u = -u := by
  have hmonic : (X ^ 2 - C a : K[X]).Monic := monic_X_pow_sub_C a two_ne_zero
  have hirr : Irreducible (X ^ 2 - C a : K[X]) := by
    have hdeg : (X ^ 2 - C a : K[X]).natDegree = 2 := natDegree_X_pow_sub_C _
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    have hx2 : x ^ 2 = a := by
      have := (mem_roots hmonic.ne_zero).mp hx
      simpa [IsRoot, sub_eq_zero] using this
    have h : u ^ 2 = algebraMap K A x ^ 2 := by rw [hu2, ← hx2, map_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact hu x h
    · exact hu (-x) (by rw [h, map_neg])
  have hmin : minpoly K u = X ^ 2 - C a :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hu2]) hmonic).symm
  exact minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic u)
    (by rw [hmin]; simp [hu2])

lemma sqrt_indep {K A : Type*} [Field K] [Field A] [Algebra K A] [Normal K A]
    (h2 : (2 : K) ≠ 0) {ι : Type*} [DecidableEq ι] (β : ι → A) (hβ0 : ∀ c, β c ≠ 0)
    (hsq : ∀ c, ∃ a : K, β c ^ 2 = algebraMap K A a)
    (hdist : ∀ c c', c ≠ c' → ∀ a : K, β c ≠ algebraMap K A a * β c') :
    ∀ (S : Finset ι) (a : ι → K), ∑ c ∈ S, algebraMap K A (a c) * β c = 0 → ∀ c ∈ S, a c = 0 := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro a hrel c' hc'
    by_cases hS : ∃ c ∈ S, c ≠ c'
    · obtain ⟨c, hc, hcc'⟩ := hS
      obtain ⟨p, hp⟩ := hsq c
      obtain ⟨q, hq⟩ := hsq c'
      obtain ⟨σ, hσ⟩ := exists_conj_neg (u := β c / β c') (a := p / q)
        (by rw [div_pow, hp, hq, map_div₀])
        (fun x hx ↦ hdist c c' hcc' x ((div_eq_iff (hβ0 c')).mp hx))
      
      have hsign : ∀ d, ∃ e : K, (e = 1 ∨ e = -1) ∧ σ (β d) = algebraMap K A e * β d := by
        intro d
        obtain ⟨r, hr⟩ := hsq d
        have h : σ (β d) ^ 2 = β d ^ 2 := by rw [← map_pow, hr, AlgEquiv.commutes]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
        · exact ⟨1, Or.inl rfl, by simp [h]⟩
        · exact ⟨-1, Or.inr rfl, by simp [h]⟩
      choose e he hσe using hsign
      have hec : e c = -e c' := by
        have h : σ (β c) = -(β c / β c') * σ (β c') := by
          rw [← hσ, ← map_mul, div_mul_cancel₀ _ (hβ0 c')]
        rw [hσe, hσe] at h
        have h' : algebraMap K A (e c) * β c = algebraMap K A (-e c') * β c := by
          rw [h, map_neg]
          field_simp [hβ0 c']
        exact (algebraMap K A).injective (mul_right_cancel₀ (hβ0 c) h')
      have hee : ∀ d, e d * e d = 1 := fun d ↦ by rcases he d with h | h <;> simp [h]
      
      have hσrel : ∑ d ∈ S, algebraMap K A (a d * e d) * β d = 0 := by
        have h := congrArg σ hrel
        rw [map_sum, map_zero] at h
        rw [← h]
        refine sum_congr rfl fun d _ ↦ ?_
        rw [map_mul σ, AlgEquiv.commutes, hσe, map_mul, mul_assoc]
      have hnew : ∑ d ∈ S, algebraMap K A (a d * (1 + e c' * e d)) * β d = 0 := by
        have h : ∑ d ∈ S, algebraMap K A (a d * (1 + e c' * e d)) * β d =
            ∑ d ∈ S, algebraMap K A (a d) * β d +
              algebraMap K A (e c') * ∑ d ∈ S, algebraMap K A (a d * e d) * β d := by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun d _ ↦ ?_
          simp only [map_mul, map_add, map_one]
          ring
        rw [h, hrel, hσrel, mul_zero, add_zero]
      have hc0 : algebraMap K A (a c * (1 + e c' * e c)) * β c = 0 := by
        rw [hec, mul_neg, hee, add_neg_cancel, mul_zero, map_zero, zero_mul]
      rw [← add_sum_erase S _ hc, hc0, zero_add] at hnew
      have h := ih (S.erase c) (erase_ssubset hc) _ hnew c' (mem_erase.mpr ⟨hcc'.symm, hc'⟩)
      rw [hee, one_add_one_eq_two] at h
      exact (mul_eq_zero.mp h).resolve_right h2
    · have hS' : S = {c'} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨hc', fun d hd ↦ ?_⟩
        by_contra hne
        exact hS ⟨d, hd, hne⟩
      rw [hS', sum_singleton] at hrel
      exact (map_eq_zero _).mp ((mul_eq_zero.mp hrel).resolve_right (hβ0 c'))

theorem kummer_sqrt_indep' {K F : Type*} [Field K] [Field F] [CharZero F] (f : K →+* F)
    {ι : Type*} [DecidableEq ι] (β : ι → F) (hβ0 : ∀ c, β c ≠ 0)
    (hsq : ∀ c, ∃ a : K, β c ^ 2 = f a)
    (hdist : ∀ c c', c ≠ c' → ∀ a : K, β c ≠ f a * β c')
    (S : Finset ι) (a : ι → K) (hrel : ∑ c ∈ S, f (a c) * β c = 0) :
    ∀ c ∈ S, a c = 0 := by
  let _ : Algebra K F := f.toAlgebra
  have hf : ∀ x, algebraMap K F x = f x := fun _ ↦ rfl
  have h2 : (2 : K) ≠ 0 := fun h ↦ by
    have : (2 : F) = 0 := by rw [← map_ofNat f 2, h, map_zero]
    exact two_ne_zero this
  
  let Ω := AlgebraicClosure F
  let A := algebraicClosure K Ω
  let g : F →+* Ω := algebraMap F Ω
  have hg : ∀ x : K, algebraMap K Ω x = g (f x) := fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K F Ω, hf]
  have : IsAlgClosure K A := algebraicClosure.isAlgClosure K Ω
  have : Normal K A := inferInstance
  have hmem : ∀ c, g (β c) ∈ A := fun c ↦ by
    obtain ⟨r, hr⟩ := hsq c
    refine mem_algebraicClosure_iff.mpr ⟨X ^ 2 - C r, (monic_X_pow_sub_C r two_ne_zero).ne_zero, ?_⟩
    rw [map_sub, map_pow, aeval_X, aeval_C, hg, ← map_pow, hr, sub_self]
  let γ : ι → A := fun c ↦ ⟨g (β c), hmem c⟩
  have hA : ∀ x : K, ((algebraMap K A x : A) : Ω) = g (f x) := fun x ↦ hg x
  refine sqrt_indep h2 γ (fun c h ↦ hβ0 c ?_) (fun c ↦ ?_) (fun c c' hcc' x h ↦ ?_) S a ?_
  · exact (map_eq_zero g).mp (congrArg Subtype.val h)
  · obtain ⟨r, hr⟩ := hsq c
    exact ⟨r, Subtype.ext (by
      change g (β c) ^ 2 = ((algebraMap K A r : A) : Ω)
      rw [hA, ← map_pow, hr])⟩
  · refine hdist c c' hcc' x (g.injective ?_)
    have h' : g (β c) = ((algebraMap K A x : A) : Ω) * g (β c') := congrArg Subtype.val h
    rw [h', hA, map_mul]
  · refine Subtype.ext ?_
    have h := congrArg g hrel
    rw [map_sum, map_zero] at h
    refine (map_sum A.val _ _).trans (Eq.trans (sum_congr rfl fun d _ ↦ ?_) h)
    change ((algebraMap K A (a d) : A) : Ω) * g (β d) = _
    rw [hA, map_mul]

end KummerProof

end Matveev
end

/- Matveev.Lemma161 -/
section
open Finset

namespace Matveev

noncomputable def apPt (X : ℕ) (δ : ℝ) (k : ℕ) : ℝ := ((k : ℝ) - ((X : ℝ) - 1) / 2) * δ

noncomputable def apP (X : ℕ) (δ w : ℝ) : ℝ := ∏ k ∈ range X, (w - apPt X δ k)

noncomputable def apPc (X : ℕ) (δ : ℝ) (ζ : ℂ) : ℂ := ∏ k ∈ range X, (ζ - (apPt X δ k : ℂ))

lemma apPt_reflect (X : ℕ) (δ : ℝ) {k : ℕ} (hk : k < X) :
    apPt X δ (X - 1 - k) = -apPt X δ k := by
  unfold apPt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

lemma apPt_le_max (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : k < X) :
    apPt X δ k ≤ ((X : ℝ) - 1) / 2 * δ := by
  unfold apPt
  have : (k : ℝ) ≤ X - 1 := by
    have : (k : ℝ) + 1 ≤ X := by exact_mod_cast hk
    linarith
  nlinarith

lemma prod_add_eq_apP (X : ℕ) (δ w : ℝ) :
    ∏ k ∈ range X, (w + apPt X δ k) = apP X δ w := by
  unfold apP
  rw [← prod_range_reflect (fun k ↦ w - apPt X δ k) X]
  refine prod_congr rfl fun k hk ↦ ?_
  rw [apPt_reflect X δ (mem_range.mp hk)]; ring

lemma apP_mul_apP_neg_sq (X : ℕ) (δ w : ℝ) :
    apP X δ w * apP X δ w = ∏ k ∈ range X, (w ^ 2 - apPt X δ k ^ 2) := by
  calc apP X δ w * apP X δ w = (∏ k ∈ range X, (w + apPt X δ k)) * apP X δ w := by
        rw [prod_add_eq_apP]
    _ = _ := by
      unfold apP
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun k _ ↦ ?_
      ring

lemma apP_le_norm (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {ζ : ℂ} (hζ : (X : ℝ) / 2 * δ ≤ ‖ζ‖) :
    apP X δ ‖ζ‖ ≤ ‖apPc X δ ζ‖ := by
  set t := ‖ζ‖
  have hpos : ∀ k ∈ range X, 0 ≤ t - apPt X δ k := fun k hk ↦ by
    have := apPt_le_max X hδ (mem_range.mp hk); nlinarith
  have hP0 : 0 ≤ apP X δ t := prod_nonneg hpos
  
  have hsq : apP X δ t * apP X δ t ≤ ‖apPc X δ ζ‖ * ‖apPc X δ ζ‖ := by
    rw [apP_mul_apP_neg_sq]
    have hc : ‖apPc X δ ζ‖ * ‖apPc X δ ζ‖ =
        ∏ k ∈ range X, ‖ζ ^ 2 - ((apPt X δ k : ℝ) : ℂ) ^ 2‖ := by
      have hrefl : ∏ k ∈ range X, ‖ζ + (apPt X δ k : ℂ)‖ = ‖apPc X δ ζ‖ := by
        unfold apPc
        rw [norm_prod, ← prod_range_reflect (fun k ↦ ‖ζ - (apPt X δ k : ℂ)‖) X]
        refine prod_congr rfl fun k hk ↦ ?_
        rw [apPt_reflect X δ (mem_range.mp hk)]; push_cast; ring_nf
      calc ‖apPc X δ ζ‖ * ‖apPc X δ ζ‖ =
          (∏ k ∈ range X, ‖ζ + (apPt X δ k : ℂ)‖) * ‖apPc X δ ζ‖ := by rw [hrefl]
        _ = _ := by
          unfold apPc
          rw [norm_prod, ← prod_mul_distrib]
          refine prod_congr rfl fun k _ ↦ ?_
          rw [← norm_mul]; congr 1; ring
    rw [hc]
    refine prod_le_prod₀ (fun k hk ↦ ?_) fun k hk ↦ ?_
    · have := apPt_le_max X hδ (mem_range.mp hk)
      have h2 : apPt X δ k ^ 2 ≤ t ^ 2 := by
        have h3 : -(((X : ℝ) - 1) / 2 * δ) ≤ apPt X δ k := by
          have := apPt_le_max X hδ (show X - 1 - k < X by have := mem_range.mp hk; omega)
          rw [apPt_reflect X δ (mem_range.mp hk)] at this; linarith
        nlinarith
      linarith
    · calc t ^ 2 - apPt X δ k ^ 2 = ‖ζ ^ 2‖ - ‖((apPt X δ k : ℝ) : ℂ) ^ 2‖ := by
            rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        _ ≤ ‖ζ ^ 2 - ((apPt X δ k : ℝ) : ℂ) ^ 2‖ := norm_sub_norm_le _ _
  exact (mul_self_le_mul_self_iff hP0 (norm_nonneg _)).mpr hsq

lemma apPt_succ (X : ℕ) (δ : ℝ) (k : ℕ) : apPt X δ (k + 1) = apPt X δ k + δ := by
  unfold apPt; push_cast; ring

lemma neg_le_apPt (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : k < X) :
    -(((X : ℝ) - 1) / 2 * δ) ≤ apPt X δ k := by
  have := apPt_le_max X hδ (show X - 1 - k < X by omega)
  rw [apPt_reflect X δ hk] at this; linarith

lemma abs_apP_neg (X : ℕ) (δ w : ℝ) : |apP X δ (-w)| = |apP X δ w| := by
  have h : apP X δ (-w) = (-1) ^ X * ∏ k ∈ range X, (w + apPt X δ k) := by
    unfold apP
    rw [show (-1 : ℝ) ^ X = ∏ _k ∈ range X, (-1 : ℝ) by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ ↦ ?_; ring
  rw [h, prod_add_eq_apP, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

lemma apP_div_mono (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {t₁ t₂ : ℝ} (h₁ : (X : ℝ) / 2 * δ ≤ t₁)
    (h₁₂ : t₁ ≤ t₂) : apP X δ t₁ * t₂ ^ X ≤ apP X δ t₂ * t₁ ^ X := by
  have hpos : ∀ t, (X : ℝ) / 2 * δ ≤ t → 0 ≤ apP X δ t := fun t ht ↦
    prod_nonneg fun k hk ↦ by have := apPt_le_max X hδ (mem_range.mp hk); nlinarith
  have ht₁ : 0 ≤ t₁ := le_trans (by positivity) h₁
  have h0₁ := hpos t₁ h₁
  have h0₂ := hpos t₂ (h₁.trans h₁₂)
  have hL : 0 ≤ apP X δ t₁ * t₂ ^ X := mul_nonneg h0₁ (pow_nonneg (ht₁.trans h₁₂) _)
  have hR : 0 ≤ apP X δ t₂ * t₁ ^ X := mul_nonneg h0₂ (pow_nonneg ht₁ _)
  refine (mul_self_le_mul_self_iff hL hR).mpr ?_
  have e : ∀ a b : ℝ, (apP X δ a * b ^ X) * (apP X δ a * b ^ X) =
      ∏ k ∈ range X, ((a ^ 2 - apPt X δ k ^ 2) * b ^ 2) := by
    intro a b
    rw [prod_mul_distrib, ← apP_mul_apP_neg_sq, prod_const, card_range]; ring
  rw [e, e]
  refine prod_le_prod₀ (fun k hk ↦ ?_) fun k hk ↦ ?_
  · have h1 := apPt_le_max X hδ (mem_range.mp hk)
    have h2 := neg_le_apPt X hδ (mem_range.mp hk)
    have : apPt X δ k ^ 2 ≤ t₁ ^ 2 := by nlinarith
    nlinarith
  · have : 0 ≤ apPt X δ k ^ 2 := sq_nonneg _
    have : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith
    nlinarith

lemma abs_apP_le_shift (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {w : ℝ} (hw : -(δ / 2) ≤ w) :
    |apP X δ w| ≤ |apP X δ (w + δ)| := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp [apP]
  obtain ⟨m, rfl⟩ : ∃ m, X = m + 1 := ⟨X - 1, by omega⟩
  set A := ∏ k ∈ range m, (w - apPt (m + 1) δ k)
  have h1 : apP (m + 1) δ w = A * (w - apPt (m + 1) δ m) := by
    unfold apP; rw [prod_range_succ]
  have h2 : apP (m + 1) δ (w + δ) = A * (w + δ - apPt (m + 1) δ 0) := by
    unfold apP; rw [prod_range_succ']
    congr 1
    refine prod_congr rfl fun k _ ↦ ?_
    rw [apPt_succ]; ring
  have hc : apPt (m + 1) δ 0 = -apPt (m + 1) δ m := by
    have := apPt_reflect (m + 1) δ (k := 0) (by omega)
    simp only [Nat.add_sub_cancel, Nat.sub_zero] at this
    linarith
  have hcm : 0 ≤ apPt (m + 1) δ m := by unfold apPt; push_cast; nlinarith
  rw [h1, h2, abs_mul, abs_mul, hc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_of_nonneg (by linarith : 0 ≤ w + δ - -apPt (m + 1) δ m)]
  rw [abs_le]; constructor <;> linarith

lemma abs_apP_le_of_near (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {w z₀ : ℝ} (hz₀ : (X : ℝ) / 2 * δ ≤ z₀)
    (hw : ((X : ℝ) - 1) / 2 * δ - δ / 2 ≤ w) (hwz : w ≤ z₀) : |apP X δ w| ≤ apP X δ z₀ := by
  unfold apP
  rw [abs_prod]
  refine prod_le_prod₀ (fun k _ ↦ abs_nonneg _) fun k hk ↦ ?_
  have hk' := mem_range.mp hk
  rw [abs_le]
  constructor
  · 
    have := apPt_le_max X hδ hk'
    linarith
  · linarith

lemma abs_apP_le (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {w z₀ : ℝ} (hz₀ : (X : ℝ) / 2 * δ ≤ z₀)
    (hw : |w| ≤ z₀) : |apP X δ w| ≤ apP X δ z₀ := by
  
  have key : ∀ j : ℕ, ∀ w, z₀ - (j + 1) * δ < w → w ≤ z₀ → -(δ / 2) ≤ w →
      |apP X δ w| ≤ apP X δ z₀ := by
    intro j
    induction j with
    | zero =>
      intro w h1 h2 _
      exact abs_apP_le_of_near X hδ hz₀ (by push_cast at h1; nlinarith) h2
    | succ j ih =>
      intro w h1 h2 h3
      by_cases hw' : z₀ - ((j : ℝ) + 1) * δ < w
      · exact ih w hw' h2 h3
      · push Not at hw'
        refine (abs_apP_le_shift X hδ h3).trans (ih (w + δ) ?_ ?_ ?_)
        · push_cast at h1; linarith
        · nlinarith
        · linarith
  have hgen : ∀ w, -(δ / 2) ≤ w → w ≤ z₀ → |apP X δ w| ≤ apP X δ z₀ := by
    intro w h3 h2
    obtain ⟨j, hj⟩ := exists_nat_gt ((z₀ - w) / δ)
    refine key j w ?_ h2 h3
    rw [div_lt_iff₀ hδ] at hj
    nlinarith
  rcases le_or_gt (-(δ / 2)) w with h | h
  · exact hgen w h (le_of_abs_le hw)
  · rw [← abs_apP_neg]
    refine hgen (-w) (by linarith) ?_
    have := neg_abs_le w; linarith [abs_le.mp hw]

theorem norm_apP_le (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {z z₀ : ℝ} (hz : |z| ≤ z₀)
    (hz₀ : (X : ℝ) / 2 * δ ≤ z₀) {ζ : ℂ} (hζ : z₀ ≤ ‖ζ‖) (hz₀0 : 0 < z₀) :
    ‖apPc X δ (z : ℂ)‖ ≤ (z₀ / ‖ζ‖) ^ X * ‖apPc X δ ζ‖ := by
  have hreal : ‖apPc X δ (z : ℂ)‖ = |apP X δ z| := by
    unfold apPc apP
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast; rfl
  rw [hreal]
  have ht0 : 0 < ‖ζ‖ := lt_of_lt_of_le hz₀0 hζ
  have h1 := abs_apP_le X hδ hz₀ hz
  have h2 := apP_div_mono X hδ hz₀ hζ
  have h3 := apP_le_norm X hδ (hz₀.trans hζ)
  have hpz : (z₀ / ‖ζ‖) ^ X = z₀ ^ X / ‖ζ‖ ^ X := div_pow _ _ _
  rw [hpz]
  have hpow : 0 < ‖ζ‖ ^ X := pow_pos ht0 _
  calc |apP X δ z| ≤ apP X δ z₀ := h1
    _ ≤ z₀ ^ X / ‖ζ‖ ^ X * apP X δ ‖ζ‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpow]; linarith
    _ ≤ z₀ ^ X / ‖ζ‖ ^ X * ‖apPc X δ ζ‖ := by gcongr

end Matveev
end

/- Matveev.LinearForms -/
section
open MeasureTheory Set Module

namespace Matveev

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exists_int_vec_lt [Nonempty n] (A : Matrix n n ℝ) (hA : A.det ≠ 0) (c : n → ℝ)
    (hc : ∀ i, 0 < c i) (hlt : |A.det| < ∏ i, c i) :
    ∃ x : n → ℤ, x ≠ 0 ∧ ∀ i, |∑ j, A i j * x j| < c i := by
  let b : Basis n ℝ (n → ℝ) := Pi.basisFun ℝ n
  let s : Set (n → ℝ) := Matrix.toLin' A ⁻¹' Set.univ.pi fun i ↦ Ioo (-c i) (c i)
  have hs : ∀ x, x ∈ s ↔ ∀ i, |∑ j, A i j * x j| < c i := fun x ↦ by
    simp [s, Matrix.mulVec, dotProduct, abs_lt, Set.mem_pi]
  have hsymm : ∀ x ∈ s, -x ∈ s := fun x hx ↦ by
    rw [hs] at hx ⊢
    intro i
    have : ∑ j, A i j * (-x) j = -∑ j, A i j * x j := by simp
    rw [this, abs_neg]
    exact hx i
  have hconv : Convex ℝ s :=
    (convex_pi fun i _ ↦ convex_Ioo (-c i) (c i)).linear_preimage (Matrix.toLin' A)
  have hvol : volume s = ENNReal.ofReal (|A.det|⁻¹ * (2 ^ Fintype.card n * ∏ i, c i)) := by
    have hdet : LinearMap.det (Matrix.toLin' A) ≠ 0 := by rwa [LinearMap.det_toLin']
    rw [Measure.addHaar_preimage_linearMap _ hdet, LinearMap.det_toLin', Real.volume_pi_Ioo,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by linarith [hc i]),
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv]
    congr 2
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  have hF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.measure_fundamentalDomain b, ZSpan.fundamentalDomain_pi_basisFun]
    have hm : (Pi.basisFun ℝ n).det b = 1 := (Pi.basisFun ℝ n).det_self
    rw [hm]
    simp [Real.volume_pi_Ico]
  have hlt' : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (n → ℝ) < volume s := by
    rw [hF, one_mul, hvol, finrank_fintype_fun_eq_card,
      show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_pow (by norm_num)]
    have hpos : 0 < |A.det| := abs_pos.mpr hA
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
    rw [← div_eq_inv_mul, lt_div_iff₀ hpos]
    exact mul_lt_mul_of_pos_left hlt (by positivity)
  have hcount : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hsymm hconv hlt'
  have hxL : (x : n → ℝ) ∈ Submodule.span ℤ (Set.range b) := x.2
  rw [b.mem_span_iff_repr_mem ℤ] at hxL
  choose y hy using hxL
  have hxy : (x : n → ℝ) = fun i ↦ (y i : ℝ) := by
    funext i
    have := hy i
    simpa [b] using this.symm
  refine ⟨y, ?_, fun i ↦ ?_⟩
  · rintro rfl
    apply hx0
    ext i
    simp [hxy]
  · have := (hs _).mp hxs i
    rwa [hxy] at this

end Matveev
end
