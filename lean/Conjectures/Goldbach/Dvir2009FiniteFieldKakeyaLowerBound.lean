import Mathlib

namespace DvirKakeya

open Polynomial in
theorem line_prod {R : Type*} [CommRing R] {n : ℕ} (y d : Fin n → R) (s : Fin n → ℕ)
    (T : Finset (Fin n)) :
    (∏ i ∈ T, (C (y i) + X * C (d i)) ^ s i).natDegree ≤ ∑ i ∈ T, s i ∧
    (∏ i ∈ T, (C (y i) + X * C (d i)) ^ s i).coeff (∑ i ∈ T, s i) = ∏ i ∈ T, d i ^ s i := by
  classical
  have h1 : ∀ i, (C (y i) + X * C (d i)).natDegree ≤ 1 := fun i => by compute_degree
  have h2 : ∀ i, ((C (y i) + X * C (d i)) ^ s i).natDegree ≤ s i := fun i => by
    simpa using Polynomial.natDegree_pow_le_of_le (s i) (h1 i)
  have h3 : ∀ i, ((C (y i) + X * C (d i)) ^ s i).coeff (s i) = d i ^ s i := fun i => by
    have := Polynomial.coeff_pow_of_natDegree_le (m := s i) (h1 i)
    simpa using this
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨Polynomial.natDegree_mul_le_of_le (h2 a) ih.1, ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (h2 a) ih.1, h3, ih.2]

open Polynomial in
theorem coeff_line {R : Type*} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin n) R)
    (y d : Fin n → R) (D : ℕ) (hD : f.totalDegree ≤ D) :
    (MvPolynomial.aeval (fun i => C (y i) + X * C (d i)) f).coeff D
      = MvPolynomial.eval d (MvPolynomial.homogeneousComponent D f) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.homogeneousComponent_apply,
    map_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsD : ∑ i, s i ≤ D := by
    have := MvPolynomial.le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    omega
  obtain ⟨h1, h2⟩ := line_prod y d s Finset.univ
  rw [Finsupp.degree_eq_sum, ← Polynomial.C_eq_algebraMap, Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, h2, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

open Polynomial in
theorem eval_line {R : Type*} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin n) R)
    (y d : Fin n → R) (a : R) :
    (MvPolynomial.aeval (fun i => C (y i) + X * C (d i)) f).eval a
      = MvPolynomial.eval (fun i => y i + a * d i) f := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq',
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, ← Polynomial.C_eq_algebraMap]

open Polynomial in
theorem natDegree_line {R : Type*} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin n) R)
    (y d : Fin n → R) :
    (MvPolynomial.aeval (fun i => C (y i) + X * C (d i)) f).natDegree ≤ f.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  have hsD : ∑ i, s i ≤ f.totalDegree := by
    have := MvPolynomial.le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    omega
  rw [← Polynomial.C_eq_algebraMap]
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((line_prod y d s Finset.univ).1.trans hsD)

open Polynomial in
theorem main (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Finset (Fin n → ZMod p))
    (hK : ∀ d : Fin n → ZMod p, ∃ y : Fin n → ZMod p,
      ∀ a : ZMod p, (fun i : Fin n => y i + a * d i) ∈ K) :
    Nat.choose (p + n - 1) n ≤ K.card := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hp := (Fact.out : p.Prime)
  have hpos := hp.pos
  set S : Finset (Option (Fin n) →₀ ℕ) :=
    (Finset.univ : Finset (Option (Fin n))).finsuppAntidiag (p - 1) with hS
  have hScard : S.card = Nat.choose (p + n - 1) n := by
    rw [hS, Finset.card_finsuppAntidiag_nat_eq_choose]
    simp only [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
    have h1 : n + 1 + (p - 1) - 1 = p + n - 1 := by omega
    rw [h1, ← Nat.choose_symm (by omega)]
    congr 1
    omega
  let ψ : (S → ZMod p) →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
    ∑ t : S, (MvPolynomial.monomial t.1.some) ∘ₗ (LinearMap.proj t)
  let E : MvPolynomial (Fin n) (ZMod p) →ₗ[ZMod p] (K → ZMod p) :=
    LinearMap.pi fun x => (MvPolynomial.aeval (x.1 : Fin n → ZMod p)).toLinearMap
  have hker : LinearMap.ker (E ∘ₗ ψ) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa [hScard] using hlt
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  set f := ψ c with hf
  have hfsum : f = ∑ t : S, MvPolynomial.monomial t.1.some (c t) := by
    simp [hf, ψ]
  have hfK : ∀ x ∈ K, MvPolynomial.eval x f = 0 := by
    intro x hx
    have := congrFun (LinearMap.mem_ker.1 hc) ⟨x, hx⟩
    simpa [E, MvPolynomial.aeval_eq_eval] using this
  have hinj : ∀ t ∈ S, ∀ t' ∈ S, t.some = t'.some → t = t' := by
    intro t ht t' ht' h
    rw [hS, Finset.mem_finsuppAntidiag] at ht ht'
    have hsome : ∀ i, t (some i) = t' (some i) := fun i => by
      simpa using DFunLike.congr_fun h i
    ext o
    cases o with
    | some i => exact hsome i
    | none =>
      have e1 := ht.1
      have e2 := ht'.1
      rw [Fintype.sum_option] at e1 e2
      simp only [hsome] at e1
      omega
  have hf0 : f ≠ 0 := by
    intro h0
    apply hc0
    ext t
    have : f.coeff t.1.some = 0 := by rw [h0]; simp
    rw [hfsum, MvPolynomial.coeff_sum] at this
    simp only [MvPolynomial.coeff_monomial] at this
    rw [Finset.sum_eq_single t] at this
    · simpa using this
    · intro t' _ hne
      rw [ite_eq_right]
      intro h
      exact hne (Subtype.ext (hinj _ t'.2 _ t.2 h))
    · simp
  have hdeg : f.totalDegree ≤ p - 1 := by
    rw [hfsum]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro t _
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have ht : t.1 ∈ (Finset.univ : Finset (Option (Fin n))).finsuppAntidiag (p - 1) := t.2
    rw [Finset.mem_finsuppAntidiag] at ht
    have e1 := ht.1
    rw [Fintype.sum_option] at e1
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.some_apply, id]
    omega
  set D := f.totalDegree with hDdef
  set h := MvPolynomial.homogeneousComponent D f with hh
  have hh0 : h ≠ 0 := by
    obtain ⟨s, hs, hsD⟩ := Finset.exists_mem_eq_sup f.support
      (MvPolynomial.support_nonempty.2 hf0) (fun s => s.sum fun _ e => e)
    intro h0
    have : h.coeff s = 0 := by rw [h0]; simp
    rw [hh, MvPolynomial.coeff_homogeneousComponent, ite_eq_left] at this
    · exact (MvPolynomial.mem_support_iff.1 hs) (by simpa using this)
    · rw [hDdef, MvPolynomial.totalDegree, hsD]
      rfl
  apply hh0
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset h (fun _ => Finset.univ)
  · intro i
    calc h.degreeOf i ≤ h.totalDegree := MvPolynomial.degreeOf_le_totalDegree _ _
      _ ≤ D := (MvPolynomial.homogeneousComponent_isHomogeneous D f).totalDegree_le
      _ < p := by omega
      _ = (Finset.univ : Finset (ZMod p)).card := by simp [ZMod.card]
  · intro d _
    obtain ⟨y, hy⟩ := hK d
    have hg : MvPolynomial.aeval (fun i => C (y i) + X * C (d i)) f = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Finset.univ
      · intro a _
        rw [eval_line]
        exact hfK _ (hy a)
      · calc _ ≤ D := natDegree_line f y d
          _ < p := by omega
          _ = (Finset.univ : Finset (ZMod p)).card := by simp [ZMod.card]
    rw [← coeff_line f y d D le_rfl, hg, Polynomial.coeff_zero]

end DvirKakeya
theorem Conjectures.Goldbach.Dvir2009FiniteFieldKakeyaLowerBound : (letI := Classical.propDecidable;
∀ (p : ℕ) (hp : Nat.Prime p),
  haveI : Fact (Nat.Prime p) := ⟨hp⟩;
  ∀ (n : ℕ) (K : Finset (Fin n → ZMod p)), 1 ≤ n →
    (∀ d : Fin n → ZMod p, ∃ y : Fin n → ZMod p,
      ∀ a : ZMod p, (fun i : Fin n => y i + a * d i) ∈ K) →
    Nat.choose (p + n - 1) n ≤ K.card) := by
  intro p hp
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro n K _ hK
  exact DvirKakeya.main p n K hK
