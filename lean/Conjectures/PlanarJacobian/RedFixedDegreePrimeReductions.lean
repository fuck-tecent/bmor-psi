import Mathlib
import Conjectures.PlanarJacobian.GaloisCase
import Conjectures.PlanarJacobian.GenericDegreeAtLeastThree
import Conjectures.PlanarJacobian.CollisionNormalization

noncomputable section

namespace Conjectures.PlanarJacobian.RedFixedDegreePrimeReductionsAux

open MvPolynomial

/-! ### 1. Universal integer polynomial system for normalized degree-`D` charts -/

private abbrev Plane (R : Type*) [CommSemiring R] := MvPolynomial (Fin 2) R

private abbrev Indices (D : ℕ) :=
  {e : Fin (D + 1) × Fin (D + 1) // 2 ≤ e.1.val + e.2.val ∧ e.1.val + e.2.val ≤ D}

private abbrev Var (D : ℕ) := Fin 2 × Indices D
private abbrev Rℤ (D : ℕ) := MvPolynomial (Var D) ℤ
private abbrev Rℚ (D : ℕ) := MvPolynomial (Var D) ℚ

private def exponent {D : ℕ} (e : Indices D) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e.val.1.val + Finsupp.single 1 e.val.2.val

private lemma exponent_zero {D : ℕ} (e : Indices D) : exponent e 0 = e.val.1.val := by
  simp [exponent, show (0 : Fin 2) ≠ 1 by decide]

private lemma exponent_one {D : ℕ} (e : Indices D) : exponent e 1 = e.val.2.val := by
  simp [exponent, show (1 : Fin 2) ≠ 0 by decide]

private lemma exponent_injective (D : ℕ) : Function.Injective (@exponent D) := by
  intro e f h
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    simpa only [exponent_zero] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  · apply Fin.ext
    simpa only [exponent_one] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h

private lemma sum_two (d : Fin 2 →₀ ℕ) : d.sum (fun _ n => n) = d 0 + d 1 := by
  classical
  simp [Finsupp.sum_of_support_subset d (Finset.subset_univ d.support)]

private lemma exponent_surj {D : ℕ} (d : Fin 2 →₀ ℕ) (h : 2 ≤ d 0 + d 1 ∧ d 0 + d 1 ≤ D) :
    ∃ e : Indices D, exponent e = d := by
  let e : Indices D := ⟨(⟨d 0, by omega⟩, ⟨d 1, by omega⟩), h⟩
  refine ⟨e, ?_⟩
  ext i
  fin_cases i
  · exact exponent_zero e
  · exact exponent_one e

private def tail {R : Type*} [CommSemiring R] {D : ℕ} (c : Indices D → R) : Plane R :=
  ∑ e : Indices D, monomial (exponent e) (c e)

private lemma coeff_tail_at {R : Type*} [CommSemiring R] {D : ℕ}
    (c : Indices D → R) (e : Indices D) : (tail c).coeff (exponent e) = c e := by
  classical
  rw [tail, coeff_sum, Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
  · simp
  · intro f _ hfe
    simp [((exponent_injective D).ne hfe)]

private lemma coeff_tail_outside {R : Type*} [CommSemiring R] {D : ℕ}
    (c : Indices D → R) (d : Fin 2 →₀ ℕ) (h : ¬ (2 ≤ d 0 + d 1 ∧ d 0 + d 1 ≤ D)) :
    (tail c).coeff d = 0 := by
  classical
  rw [tail, coeff_sum]
  apply Finset.sum_eq_zero
  intro e _
  rw [coeff_monomial, ite_eq_right]
  intro he
  apply h
  rw [← he, exponent_zero, exponent_one]
  exact e.property

private def jac {R : Type*} [CommRing R] (P Q : Plane R) : Plane R :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

private lemma jac_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P Q : Plane R) :
    map f (jac P Q) = jac (map f P) (map f Q) := by
  simp [jac, pderiv_map]

private lemma coeff_linear {R : Type*} [CommRing R] (i j : Fin 2) :
    (X i : Plane R).coeff (Finsupp.single j 1) = if i = j then 1 else 0 := by
  classical
  rw [coeff_X]
  have heq : Finsupp.single i 1 = Finsupp.single j (1 : ℕ) ↔ i = j := by
    constructor
    · intro h
      by_contra hne
      have hv := congrArg (fun d : Fin 2 →₀ ℕ => d i) h
      simp [hne] at hv
    · rintro rfl; rfl
  simp [heq]

private lemma coeff_grad {R : Type*} [CommRing R] (p : Plane R) (j : Fin 2) :
    constantCoeff (pderiv j p) = p.coeff (Finsupp.single j 1) := by
  simp [constantCoeff_eq, coeff_pderiv]

private lemma normal_shape {R : Type*} [CommRing R] {D : ℕ} (c : Fin 2 → Indices D → R) :
    (∀ i, constantCoeff (X i + tail (c i)) = 0) ∧
    (∀ i j, constantCoeff (pderiv j (X i + tail (c i))) = if i = j then 1 else 0) := by
  classical
  constructor
  · intro i
    rw [map_add, constantCoeff_X, zero_add, constantCoeff_eq]
    exact coeff_tail_outside _ _ (by simp)
  · intro i j
    have hz : (tail (c i)).coeff (Finsupp.single j 1) = 0 := by
      apply coeff_tail_outside
      fin_cases j <;> simp
    rw [coeff_grad, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_linear, hz, add_zero]

private lemma degree_shape {R : Type*} [CommRing R] [Nontrivial R] {D : ℕ} (hD : 1 ≤ D)
    (c : Indices D → R) (i : Fin 2) : (X i + tail c).totalDegree ≤ D := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · simpa using hD
  · apply totalDegree_finsetSum_le
    intro e _
    refine (totalDegree_monomial_le _ _).trans ?_
    simpa [Function.id_def, sum_two, exponent_zero, exponent_one] using e.property.2

private lemma normalized_expansion {R : Type*} [CommRing R] [Nontrivial R] {D : ℕ}
    (hD : 1 ≤ D) (G : Fin 2 → Plane R)
    (hdeg : ∀ i, (G i).totalDegree ≤ D)
    (h0 : ∀ i, constantCoeff (G i) = 0)
    (h1 : ∀ i j, constantCoeff (pderiv j (G i)) = if i = j then 1 else 0)
    (i : Fin 2) : X i + tail (fun e : Indices D => (G i - X i).coeff (exponent e)) = G i := by
  classical
  let P : Plane R := G i - X i
  have hP : P.totalDegree ≤ D := (totalDegree_sub _ _).trans (max_le (hdeg i) (by simpa using hD))
  have heq : tail (fun e : Indices D => P.coeff (exponent e)) = P := by
    ext d
    by_cases hd : 2 ≤ d 0 + d 1 ∧ d 0 + d 1 ≤ D
    · obtain ⟨e, rfl⟩ := exponent_surj d hd
      exact coeff_tail_at _ _
    · rw [coeff_tail_outside _ _ hd]
      symm
      by_cases hdegree : d 0 + d 1 ≤ D
      · have hcases : d = 0 ∨ d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := by
          rcases (show d 0 = 0 ∧ d 1 = 0 ∨ d 0 = 1 ∧ d 1 = 0 ∨ d 0 = 0 ∧ d 1 = 1 by omega)
            with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; ext j; fin_cases j <;> assumption
          · right; left; ext j; fin_cases j <;> simp [ha, hb]
          · right; right; ext j; fin_cases j <;> simp [ha, hb]
        rcases hcases with rfl | rfl | rfl
        · change constantCoeff (G i - X i) = 0; simp [h0 i]
        · rw [show P = G i - X i from rfl, coeff_sub, ← coeff_grad, h1, coeff_linear, sub_self]
        · rw [show P = G i - X i from rfl, coeff_sub, ← coeff_grad, h1, coeff_linear, sub_self]
      · apply coeff_eq_zero_of_totalDegree_lt
        change P.totalDegree < d.sum (fun _ n => n)
        rw [sum_two]; omega
  change X i + tail (fun e : Indices D => P.coeff (exponent e)) = G i
  rw [heq]; simp [P]

private def FUniv (D : ℕ) : Fin 2 → Plane (Rℤ D) :=
  fun i => X i + tail (fun e : Indices D => (X (i, e) : Rℤ D))

private def Sℤ (D : ℕ) : Set (Rℤ D) :=
  ({eval (![1, 0] : Fin 2 → Rℤ D) (FUniv D 0),
    eval (![1, 0] : Fin 2 → Rℤ D) (FUniv D 1)} : Set (Rℤ D)) ∪
  Set.range (fun a : Fin 2 →₀ ℕ => (jac (FUniv D 0) (FUniv D 1) - 1).coeff a)

private def Iℚ (D : ℕ) : Ideal (Rℚ D) :=
  Ideal.span ((map (Int.castRingHom ℚ)) '' (Sℤ D))

private def IsChart (D : ℕ) (K : Type) [CommRing K] : Prop :=
  ∃ G : Fin 2 → Plane K,
    (∀ i, (G i).totalDegree ≤ D ∧ constantCoeff (G i) = 0 ∧
      eval (![1, 0] : Fin 2 → K) (G i) = 0) ∧
    (∀ i j, constantCoeff (pderiv j (G i)) = if i = j then 1 else 0) ∧
    jac (G 0) (G 1) = 1

private lemma map_FUniv {D : ℕ} {K : Type*} [CommRing K] (φ : Rℤ D →+* K) (i : Fin 2) :
    map φ (FUniv D i) = X i + tail (fun e : Indices D => φ (X (i, e))) := by
  simp [FUniv, tail]

private lemma chart_iff_hom_vanishes {D : ℕ} (hD : 1 ≤ D) (K : Type) [CommRing K] [Nontrivial K] :
    IsChart D K ↔ ∃ φ : Rℤ D →+* K, ∀ P ∈ Sℤ D, φ P = 0 := by
  have hspec : ∀ φ : Rℤ D →+* K,
      (∀ P ∈ Sℤ D, φ P = 0) ↔
        (∀ i, eval (![1, 0] : Fin 2 → K) (map φ (FUniv D i)) = 0) ∧
        jac (map φ (FUniv D 0)) (map φ (FUniv D 1)) = 1 := by
    intro φ
    have he : ∀ p : Plane (Rℤ D), φ (eval (![1, 0] : Fin 2 → Rℤ D) p) =
        eval (![1, 0] : Fin 2 → K) (map φ p) := by
      intro p
      have hv : (φ ∘ (![1, 0] : Fin 2 → Rℤ D)) = (![1, 0] : Fin 2 → K) := by
        funext i; fin_cases i <;> simp
      rw [map_eval, hv]
    have hc : ∀ a : Fin 2 →₀ ℕ, φ ((jac (FUniv D 0) (FUniv D 1) - 1).coeff a) =
        (jac (map φ (FUniv D 0)) (map φ (FUniv D 1)) - 1).coeff a := by
      intro a
      rw [← coeff_map, map_sub, map_one, jac_map]
    constructor
    · intro h
      refine ⟨fun i => ?_, sub_eq_zero.mp ?_⟩
      · rw [← he]
        apply h
        apply Or.inl
        fin_cases i <;> simp
      · ext a
        rw [AddMonoidAlgebra.coeff_zero, ← hc]
        exact h _ (Or.inr ⟨a, rfl⟩)
    · rintro ⟨hcoll, hjac⟩ P hP
      rcases hP with hpair | ⟨a, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
        rcases hpair with rfl | rfl
        · rw [he]; exact hcoll 0
        · rw [he]; exact hcoll 1
      · rw [hc, hjac, sub_self]; rfl
  constructor
  · rintro ⟨G, hG, hgrad, hjac⟩
    let c : Var D → K := fun ij => (G ij.1 - X ij.1).coeff (exponent ij.2)
    let φ : Rℤ D →+* K := eval₂Hom (Int.castRingHom K) c
    have hmap : ∀ i, map φ (FUniv D i) = G i := by
      intro i
      rw [map_FUniv]
      have hc : (fun e : Indices D => φ (X (i, e))) = fun e => (G i - X i).coeff (exponent e) := by
        funext e; simp [φ, c]
      rw [hc]
      exact normalized_expansion hD G (fun j => (hG j).1) (fun j => (hG j).2.1) hgrad i
    refine ⟨φ, (hspec φ).mpr ⟨fun i => by rw [hmap i]; exact (hG i).2.2, by rw [hmap 0, hmap 1]; exact hjac⟩⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨hcoll, hjac⟩ := (hspec φ).mp hφ
    let G : Fin 2 → Plane K := fun i => map φ (FUniv D i)
    have hG_eq : G = fun i => X i + tail (fun e : Indices D => φ (X (i, e))) := funext (map_FUniv φ)
    have hnorm := normal_shape (fun i e => φ (X (i, e)))
    refine ⟨G, fun i => ⟨?_, ?_, hcoll i⟩, ?_, hjac⟩
    · rw [hG_eq]; exact degree_shape hD _ i
    · rw [hG_eq]; exact hnorm.1 i
    · rw [hG_eq]; exact hnorm.2

/-! ### 2. Clearing denominators and integer Nullstellensatz obstruction -/

private lemma clear_denom_mvpoly {σ : Type*} (p : MvPolynomial σ ℚ) :
    ∃ (N : ℕ) (q : MvPolynomial σ ℤ), 0 < N ∧
      map (Int.castRingHom ℚ) q = C (N : ℚ) * p := by
  classical
  let N : ℕ := ∏ m ∈ p.support, (p.coeff m).den
  have hN_pos : 0 < N := Finset.prod_pos fun m _ => (p.coeff m).pos
  let q : MvPolynomial σ ℤ :=
    ∑ m ∈ p.support, monomial m (((N / (p.coeff m).den : ℕ) : ℤ) * (p.coeff m).num)
  refine ⟨N, q, hN_pos, ?_⟩
  rw [map_sum]
  conv_rhs => rw [p.as_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_monomial, C_mul_monomial]
  congr 1
  have hdvd : (p.coeff m).den ∣ N := Finset.dvd_prod_of_mem _ hm
  have hden_ne : ((p.coeff m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff m).den_nz
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
  rw [Nat.cast_div hdvd hden_ne, div_mul_eq_mul_div, mul_div_assoc, Rat.num_div_den]

private lemma exists_nat_obstruction_of_one_mem {D : ℕ} (h1 : (1 : Rℚ D) ∈ Iℚ D) :
    ∃ N : ℕ, 0 < N ∧ ∀ (K : Type) [CommRing K] (φ : Rℤ D →+* K),
      (∀ P ∈ Sℤ D, φ P = 0) → (N : K) = 0 := by
  classical
  have hlin : (1 : Rℚ D) ∈ Submodule.span (Rℚ D) ((map (Int.castRingHom ℚ)) '' (Sℤ D)) := h1
  rw [Finsupp.mem_span_image_iff_linearCombination] at hlin
  obtain ⟨l, hl_supp, hl_eq⟩ := hlin
  have hl_sum : ∑ P ∈ l.support, l P * map (Int.castRingHom ℚ) P = 1 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hl_eq
  choose N_fn c_fn hN_pos hc_eq using fun P : Rℤ D => clear_denom_mvpoly (l P)
  let N : ℕ := ∏ P ∈ l.support, N_fn P
  have hN_gt : 0 < N := Finset.prod_pos fun P _ => hN_pos P
  let c' : Rℤ D → Rℤ D := fun P => C ((N / N_fn P : ℕ) : ℤ) * c_fn P
  have hmap_sum : map (Int.castRingHom ℚ) (∑ P ∈ l.support, c' P * P) =
      map (Int.castRingHom ℚ) (N : Rℤ D) := by
    rw [map_sum, map_natCast]
    have hterm : ∀ P ∈ l.support,
        map (Int.castRingHom ℚ) (c' P * P) =
        C (N : ℚ) * (l P * map (Int.castRingHom ℚ) P) := by
      intro P hP
      have hdvd : N_fn P ∣ N := Finset.dvd_prod_of_mem _ hP
      have hne : (N_fn P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hN_pos P).ne'
      simp only [c', map_mul, map_C, hc_eq P, Int.coe_castRingHom, Int.cast_natCast]
      rw [← mul_assoc, ← mul_assoc, ← map_mul, Nat.cast_div hdvd hne, div_mul_cancel₀ _ hne]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hl_sum, mul_one, C_eq_natCast]
  have hint_eq : ∑ P ∈ l.support, c' P * P = (N : Rℤ D) :=
    MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap_sum
  refine ⟨N, hN_gt, fun K _ φ hφ => ?_⟩
  have h0 : φ (N : Rℤ D) = 0 := by
    rw [← hint_eq, map_sum]
    apply Finset.sum_eq_zero
    intro P hP
    rw [map_mul, hφ P (hl_supp hP), mul_zero]
  simpa using h0

/-! ### 3. Number-field model from `1 ∉ Iℚ D` and monic integer polynomial reduction -/

private lemma poly_eval₂_sum {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (x : S) (s : Finset ι) (p : ι → Polynomial R) :
    Polynomial.eval₂ φ x (∑ i ∈ s, p i) = ∑ i ∈ s, Polynomial.eval₂ φ x (p i) :=
  map_sum (Polynomial.eval₂RingHom φ x) p s

private lemma poly_eval₂_prod {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (x : S) (s : Finset ι) (p : ι → Polynomial R) :
    Polynomial.eval₂ φ x (∏ i ∈ s, p i) = ∏ i ∈ s, Polynomial.eval₂ φ x (p i) :=
  map_prod (Polynomial.eval₂RingHom φ x) p s

private lemma clear_denom_poly_monic (g : Polynomial ℚ) (hg : g.Monic) (_hdeg : 1 ≤ g.natDegree) :
    ∃ (N : ℕ) (f : Polynomial ℤ), 0 < N ∧ f.Monic ∧ f.natDegree = g.natDegree ∧
      ∀ {L : Type*} [Field L] [Algebra ℚ L] (α : L),
        Polynomial.aeval α g = 0 →
        Polynomial.eval₂ (Int.castRingHom L) ((N : L) * α) f = 0 := by
  classical
  let d := g.natDegree
  let N : ℕ := ∏ i ∈ Finset.range d, (g.coeff i).den
  have hN_pos : 0 < N := Finset.prod_pos fun i _ => (g.coeff i).pos
  let f : Polynomial ℤ :=
    Polynomial.X ^ d +
      ∑ i ∈ Finset.range d,
        Polynomial.C (((N ^ (d - i) / (g.coeff i).den : ℕ) : ℤ) * (g.coeff i).num) *
          Polynomial.X ^ i
  have htail_deg : (∑ i ∈ Finset.range d,
      Polynomial.C (((N ^ (d - i) / (g.coeff i).den : ℕ) : ℤ) * (g.coeff i).num) *
        Polynomial.X ^ i).degree < (Polynomial.X ^ d : Polynomial ℤ).degree := by
    rw [Polynomial.degree_X_pow]
    apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi => ?_
    have hilt : i < d := Finset.mem_range.mp hi
    calc (Polynomial.C (((N ^ (d - i) / (g.coeff i).den : ℕ) : ℤ) * (g.coeff i).num) *
            Polynomial.X ^ i).degree
        ≤ (Polynomial.C (((N ^ (d - i) / (g.coeff i).den : ℕ) : ℤ) * (g.coeff i).num)).degree +
            (Polynomial.X ^ i).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (i : WithBot ℕ) := by
            rw [Polynomial.degree_X_pow]
            exact add_le_add Polynomial.degree_C_le le_rfl
      _ < (d : WithBot ℕ) := by rw [zero_add]; exact_mod_cast hilt
  have hf_mon : f.Monic := (Polynomial.monic_X_pow d).add_of_left htail_deg
  have hf_deg : f.natDegree = d := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt htail_deg, Polynomial.natDegree_X_pow]
  refine ⟨N, f, hN_pos, hf_mon, hf_deg, fun {L} _ _ α hα => ?_⟩
  have hterm : ∀ i ∈ Finset.range d,
      (Int.castRingHom L) (((N ^ (d - i) / (g.coeff i).den : ℕ) : ℤ) * (g.coeff i).num) *
        ((N : L) * α) ^ i =
      (N : L) ^ d * (algebraMap ℚ L (g.coeff i) * α ^ i) := by
    intro i hi
    have hilt : i < d := Finset.mem_range.mp hi
    have hdvd1 : (g.coeff i).den ∣ N := Finset.dvd_prod_of_mem _ hi
    have hdvd : (g.coeff i).den ∣ N ^ (d - i) :=
      dvd_trans hdvd1 (dvd_pow_self N (by omega))
    have hden_ne : ((g.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g.coeff i).den_nz
    have hq : (((((N ^ (d - i) / (g.coeff i).den : ℕ) : ℤ) * (g.coeff i).num) : ℤ) : ℚ) =
        (N : ℚ) ^ (d - i) * g.coeff i := by
      simp only [Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_div hdvd hden_ne, Nat.cast_pow, div_mul_eq_mul_div, mul_div_assoc, Rat.num_div_den]
    have hcast : (Int.castRingHom L) (((N ^ (d - i) / (g.coeff i).den : ℕ) : ℤ) * (g.coeff i).num) =
        algebraMap ℚ L ((N : ℚ) ^ (d - i) * g.coeff i) := by
      rw [← hq, Int.coe_castRingHom]
      exact (map_intCast (algebraMap ℚ L) _).symm
    rw [hcast, map_mul, map_pow, map_natCast, mul_pow]
    have hpow : (N : L) ^ (d - i) * (N : L) ^ i = (N : L) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hilt)]
    calc (N : L) ^ (d - i) * algebraMap ℚ L (g.coeff i) * ((N : L) ^ i * α ^ i)
        = ((N : L) ^ (d - i) * (N : L) ^ i) * (algebraMap ℚ L (g.coeff i) * α ^ i) := by ring
      _ = (N : L) ^ d * (algebraMap ℚ L (g.coeff i) * α ^ i) := by rw [hpow]
  have hev : Polynomial.eval₂ (Int.castRingHom L) ((N : L) * α) f =
      (N : L) ^ d * Polynomial.aeval α g := by
    simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_X_pow]
    rw [poly_eval₂_sum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_pow]
    have hg_sum : Polynomial.aeval α g =
        α ^ d + ∑ i ∈ Finset.range d, algebraMap ℚ L (g.coeff i) * α ^ i := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
      simp only [d, Algebra.smul_def]
      congr 1
      have hlc : g.coeff g.natDegree = 1 := hg.leadingCoeff
      rw [hlc, map_one, one_mul]
    rw [hg_sum]; ring
  rw [hev, hα, mul_zero]

private lemma clear_denom_poly_rat {ι : Type*} [Fintype ι] (p : ι → Polynomial ℚ) :
    ∃ (M₀ : ℕ) (h : ι → Polynomial ℤ), 0 < M₀ ∧
      ∀ u : ι, (h u).map (Int.castRingHom ℚ) = Polynomial.C (M₀ : ℚ) * p u := by
  classical
  let M₀ : ℕ := ∏ u : ι, ∏ i ∈ Finset.range ((p u).natDegree + 1), ((p u).coeff i).den
  have hM₀_pos : 0 < M₀ :=
    Finset.prod_pos fun u _ => Finset.prod_pos fun i _ => ((p u).coeff i).pos
  let h : ι → Polynomial ℤ := fun u =>
    ∑ i ∈ Finset.range ((p u).natDegree + 1),
      Polynomial.C (((M₀ / ((p u).coeff i).den : ℕ) : ℤ) * ((p u).coeff i).num) *
        Polynomial.X ^ i
  refine ⟨M₀, h, hM₀_pos, fun u => ?_⟩
  simp only [h, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  conv_rhs => rw [(p u).as_sum_range_C_mul_X_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_assoc, ← Polynomial.C_mul]
  congr 2
  have hdvd1 : ((p u).coeff i).den ∣ ∏ j ∈ Finset.range ((p u).natDegree + 1), ((p u).coeff j).den :=
    Finset.dvd_prod_of_mem _ hi
  have hdvd : ((p u).coeff i).den ∣ M₀ :=
    dvd_trans hdvd1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ u))
  have hden_ne : (((p u).coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ((p u).coeff i).den_nz
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
  rw [Nat.cast_div hdvd hden_ne, div_mul_eq_mul_div, mul_div_assoc, Rat.num_div_den]

private lemma homog_eval_eq {σ : Type*} {K : Type*} [CommRing K]
    (M₀ : ℕ) (h : σ → Polynomial ℤ) (P : MvPolynomial σ ℤ)
    (θ invM₀ : K) (hinv : (M₀ : K) * invM₀ = 1) :
    (M₀ : K) ^ P.totalDegree * eval₂Hom (Int.castRingHom K)
      (fun u => invM₀ * Polynomial.eval₂ (Int.castRingHom K) θ (h u)) P =
    Polynomial.eval₂ (Int.castRingHom K) θ
      (∑ m ∈ P.support,
        Polynomial.C (P.coeff m * (M₀ : ℤ) ^ (P.totalDegree - m.sum fun _ n => n)) *
          ∏ u ∈ m.support, h u ^ m u) := by
  classical
  set k := P.totalDegree
  conv_lhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  rw [poly_eval₂_sum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg_le : (m.sum fun _ n => n) ≤ k := le_totalDegree hm
  rw [eval₂Hom_monomial, Finsupp.prod, map_mul, map_pow, poly_eval₂_prod]
  simp only [Polynomial.eval₂_pow, Int.coe_castRingHom, Int.cast_natCast]
  have hprod_mul : ∏ u ∈ m.support, (invM₀ * Polynomial.eval₂ (Int.castRingHom K) θ (h u)) ^ m u =
      invM₀ ^ (m.sum fun _ n => n) *
        ∏ u ∈ m.support, (Polynomial.eval₂ (Int.castRingHom K) θ (h u)) ^ m u := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod_mul]
  have hM_split : (M₀ : K) ^ k = (M₀ : K) ^ (k - m.sum fun _ n => n) * (M₀ : K) ^ (m.sum fun _ n => n) := by
    rw [← pow_add, Nat.sub_add_cancel hdeg_le]
  have hcancel : (M₀ : K) ^ (m.sum fun _ n => n) * invM₀ ^ (m.sum fun _ n => n) = 1 := by
    rw [← mul_pow, hinv, one_pow]
  calc (M₀ : K) ^ k * ((P.coeff m : K) * (invM₀ ^ (m.sum fun _ n => n) *
          ∏ u ∈ m.support, Polynomial.eval₂ (Int.castRingHom K) θ (h u) ^ m u))
      = (P.coeff m : K) * (M₀ : K) ^ (k - m.sum fun _ n => n) *
          ((M₀ : K) ^ (m.sum fun _ n => n) * invM₀ ^ (m.sum fun _ n => n)) *
          ∏ u ∈ m.support, Polynomial.eval₂ (Int.castRingHom K) θ (h u) ^ m u := by
            rw [hM_split]; ring
    _ = (P.coeff m : K) * (M₀ : K) ^ (k - m.sum fun _ n => n) *
          ∏ u ∈ m.support, Polynomial.eval₂ (Int.castRingHom K) θ (h u) ^ m u := by
            rw [hcancel, mul_one]

private lemma number_field_reduction_aux {D : ℕ} (hD : 1 ≤ D)
    (L : Type) [Field L] [Algebra ℚ L] [Algebra.FiniteType ℚ L]
    (φ : Rℚ D →+* L) (hφ : ∀ P ∈ Sℤ D, φ (map (Int.castRingHom ℚ) P) = 0) :
    IsChart D ℂ ∧
    ∃ (M₀ : ℕ) (f : Polynomial ℤ), 0 < M₀ ∧ f.Monic ∧ 1 ≤ f.natDegree ∧
      ∀ (K : Type) [Field K] (θ : K),
        (M₀ : K) ≠ 0 →
        Polynomial.eval₂ (Int.castRingHom K) θ f = 0 →
        IsChart D K := by
  classical
  have _ : CharZero L := charZero_of_injective_ringHom (algebraMap ℚ L).injective
  have _ : Module.Finite ℚ L := finite_of_finite_type_of_isJacobsonRing ℚ L
  have _ : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
  have _ : Algebra.IsSeparable ℚ L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  -- Part A: embed L into ℂ to obtain IsChart D ℂ
  have hchartC : IsChart D ℂ := by
    let emb : L →ₐ[ℚ] ℂ := IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)
    let ψ : Rℤ D →+* ℂ := (emb.toRingHom.comp φ).comp (map (Int.castRingHom ℚ))
    rw [chart_iff_hom_vanishes hD ℂ]
    refine ⟨ψ, fun P hP => ?_⟩
    simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hφ P hP, map_zero]
  -- Part B: primitive element α, monic integer polynomial f, common denominator M₀
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element ℚ L
  let g := minpoly ℚ α
  have hα_int : IsIntegral ℚ α := IsIntegral.of_finite ℚ α
  have hg_mon : g.Monic := minpoly.monic hα_int
  have hg_deg_pos : 1 ≤ g.natDegree := Nat.succ_le_of_lt (minpoly.natDegree_pos hα_int)
  obtain ⟨N, f, hN_pos, hf_mon, hf_deg, hf_root⟩ := clear_denom_poly_monic g hg_mon hg_deg_pos
  let β : L := (N : L) * α
  have hβ_root : Polynomial.eval₂ (Int.castRingHom L) β f = 0 :=
    hf_root α (minpoly.aeval ℚ α)
  have hβ_int : IsIntegral ℚ β := IsIntegral.of_finite ℚ β
  have hβ_top : IntermediateField.adjoin ℚ ({β} : Set L) = ⊤ := by
    rw [← hα_top]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      have hN_mem : (N : L) ∈ IntermediateField.adjoin ℚ ({α} : Set L) := by
        rw [show (N : L) = algebraMap ℚ L (N : ℚ) by simp]
        exact IntermediateField.algebraMap_mem _ _
      exact mul_mem hN_mem (IntermediateField.mem_adjoin_simple_self ℚ α)
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      have hN_ne : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      have hα_eq : α = (algebraMap ℚ L (N : ℚ)⁻¹) * β := by
        simp [β, ← mul_assoc, inv_mul_cancel₀ hN_ne]
      rw [hα_eq]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self ℚ β)
  have hminβ_deg : (minpoly ℚ β).natDegree = f.natDegree := by
    have h1 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set L)) = g.natDegree :=
      IntermediateField.adjoin.finrank hα_int
    have h2 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set L)) = (minpoly ℚ β).natDegree :=
      IntermediateField.adjoin.finrank hβ_int
    rw [hα_top] at h1
    rw [hβ_top] at h2
    omega
  have hrem_zero : ∀ r : Polynomial ℤ,
      r.natDegree < f.natDegree →
      Polynomial.eval₂ (Int.castRingHom L) β r = 0 → r = 0 := by
    intro r hr_lt hr_ev
    by_contra hr0
    have hmap_ne : r.map (Int.castRingHom ℚ) ≠ 0 := by
      intro h0
      exact hr0 (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
    have haeval : Polynomial.aeval β (r.map (Int.castRingHom ℚ)) = 0 := by
      have hcomp : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L :=
        RingHom.ext_int _ _
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      exact hr_ev
    have hdvd : minpoly ℚ β ∣ r.map (Int.castRingHom ℚ) := minpoly.dvd ℚ β haeval
    have hle := Polynomial.natDegree_le_of_dvd hdvd hmap_ne
    have hdeg_map : (r.map (Int.castRingHom ℚ)).natDegree = r.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective r
    omega
  -- Express every generator X u ∈ L as a polynomial in β over ℚ
  have hex_p : ∀ u : Var D, ∃ p : Polynomial ℚ, Polynomial.aeval β p = φ (X u) := by
    intro u
    have hmem : φ (X u) ∈ (IntermediateField.adjoin ℚ ({β} : Set L)).toSubalgebra := by
      rw [hβ_top]; trivial
    rw [IntermediateField.adjoin_toSubalgebra, Algebra.adjoin_singleton_eq_range_aeval] at hmem
    exact hmem
  choose p_u hp_u using hex_p
  obtain ⟨M₀, h_u, hM₀_pos, hh_u⟩ := clear_denom_poly_rat p_u
  have hh_eval : ∀ u : Var D,
      Polynomial.eval₂ (Int.castRingHom L) β (h_u u) = (M₀ : L) * φ (X u) := by
    intro u
    have hcomp : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L :=
      RingHom.ext_int _ _
    have h1 : Polynomial.aeval β ((h_u u).map (Int.castRingHom ℚ)) =
        Polynomial.eval₂ (Int.castRingHom L) β (h_u u) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    rw [← h1, hh_u u, map_mul, Polynomial.aeval_C, hp_u u]
    simp
  refine ⟨hchartC, M₀, f, hM₀_pos, hf_mon, by omega, fun K _ θ hM₀_ne hf_θ => ?_⟩
  rw [chart_iff_hom_vanishes hD K]
  let cK : Var D → K := fun u => (M₀ : K)⁻¹ * Polynomial.eval₂ (Int.castRingHom K) θ (h_u u)
  refine ⟨eval₂Hom (Int.castRingHom K) cK, fun P hP => ?_⟩
  let k := P.totalDegree
  let Q : Polynomial ℤ :=
    ∑ m ∈ P.support,
      Polynomial.C (P.coeff m * (M₀ : ℤ) ^ (k - m.sum fun _ n => n)) *
        ∏ u ∈ m.support, h_u u ^ m u
  have hQL : Polynomial.eval₂ (Int.castRingHom L) β Q = 0 := by
    have hM₀L_ne : (M₀ : L) ≠ 0 := Nat.cast_ne_zero.mpr hM₀_pos.ne'
    have h1 := homog_eval_eq M₀ h_u P β (M₀ : L)⁻¹ (mul_inv_cancel₀ hM₀L_ne)
    rw [← h1]
    have hcL : (fun u : Var D => (M₀ : L)⁻¹ * Polynomial.eval₂ (Int.castRingHom L) β (h_u u)) =
        fun u => φ (X u) := by
      funext u; rw [hh_eval u, ← mul_assoc, inv_mul_cancel₀ hM₀L_ne, one_mul]
    rw [hcL]
    have hev_mk : eval₂Hom (Int.castRingHom L) (fun u => φ (X u)) P =
        φ (map (Int.castRingHom ℚ) P) := by
      rw [← RingHom.comp_apply φ (map (Int.castRingHom ℚ))]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro n; simp
      · intro u; simp
    rw [hev_mk, hφ P hP, mul_zero]
  have hf_dvd_Q : f ∣ Q := by
    have hdiv := Polynomial.modByMonic_add_div Q f
    have hrem_ev : Polynomial.eval₂ (Int.castRingHom L) β (Q %ₘ f) = 0 := by
      have h := congrArg (Polynomial.eval₂ (Int.castRingHom L) β) hdiv
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hβ_root, zero_mul, add_zero, hQL] at h
      exact h
    have hrem0 : Q %ₘ f = 0 := by
      by_cases h0 : Q %ₘ f = 0
      · exact h0
      · have hdeg_lt := Polynomial.degree_modByMonic_lt Q hf_mon
        rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hf_mon.ne_zero] at hdeg_lt
        exact hrem_zero (Q %ₘ f) (by exact_mod_cast hdeg_lt) hrem_ev
    rw [hrem0, zero_add] at hdiv
    exact ⟨Q /ₘ f, hdiv.symm⟩
  obtain ⟨W, hQW⟩ := hf_dvd_Q
  have hQK : Polynomial.eval₂ (Int.castRingHom K) θ Q = 0 := by
    rw [hQW, Polynomial.eval₂_mul, hf_θ, zero_mul]
  have hK := homog_eval_eq M₀ h_u P θ (M₀ : K)⁻¹ (mul_inv_cancel₀ hM₀_ne)
  rw [hQK] at hK
  have hpow_ne : (M₀ : K) ^ k ≠ 0 := pow_ne_zero k hM₀_ne
  exact (mul_eq_zero.mp hK).resolve_left hpow_ne

private lemma number_field_reduction {D : ℕ} (hD : 1 ≤ D) (hnot1 : (1 : Rℚ D) ∉ Iℚ D) :
    IsChart D ℂ ∧
    ∃ (M₀ : ℕ) (f : Polynomial ℤ), 0 < M₀ ∧ f.Monic ∧ 1 ≤ f.natDegree ∧
      ∀ (K : Type) [Field K] (θ : K),
        (M₀ : K) ≠ 0 →
        Polynomial.eval₂ (Int.castRingHom K) θ f = 0 →
        IsChart D K := by
  classical
  obtain ⟨M, hM_max, hIM⟩ :=
    Ideal.exists_le_maximal (Iℚ D) (fun htop => hnot1 (htop ▸ Submodule.mem_top))
  let _ : M.IsMaximal := hM_max
  let _ : Field (Rℚ D ⧸ M) := Ideal.Quotient.field M
  have _ : Algebra.FiniteType ℚ (Rℚ D ⧸ M) :=
    Algebra.FiniteType.of_surjective
      ({ Ideal.Quotient.mk M with
         commutes' := fun q => by
           have h : (Ideal.Quotient.mk M).comp (algebraMap ℚ (Rℚ D)) = algebraMap ℚ (Rℚ D ⧸ M) :=
             Subsingleton.elim _ _
           exact RingHom.congr_fun h q } :
        Rℚ D →ₐ[ℚ] (Rℚ D ⧸ M))
      (fun y => Ideal.Quotient.mk_surjective y)
  exact number_field_reduction_aux hD (Rℚ D ⧸ M) (Ideal.Quotient.mk M)
    (fun P hP => Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.subset_span ⟨P, hP, rfl⟩)))

/-! ### 4. Schur's theorem for prime divisors of `f(n)` and `GaloisField` root lifting -/

private lemma schur_exists_prime_root (f : Polynomial ℤ) (hf_mon : f.Monic)
    (hdeg : 1 ≤ f.natDegree) (N₁ : ℕ) :
    ∃ q : ℕ, N₁ < q ∧ q.Prime ∧ ∃ n : ℤ, (q : ℤ) ∣ f.eval n := by
  by_cases hc0 : f.coeff 0 = 0
  · obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (N₁ + 1)
    exact ⟨q, by omega, hq_prime, 0, by rw [← Polynomial.coeff_zero_eq_eval_zero, hc0]; exact dvd_zero _⟩
  · let c : ℤ := f.coeff 0
    let P : ℕ := (max N₁ c.natAbs).factorial
    have hP_pos : 0 < P := Nat.factorial_pos _
    let B : ℕ := 2 + c.natAbs + ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs
    let s : ℤ := if 0 < c then 1 else -1
    have hcs : c * s = (c.natAbs : ℤ) := by
      dsimp only [s]
      split_ifs with h
      · rw [mul_one]; exact (Int.natAbs_of_nonneg (le_of_lt h)).symm
      · push Not at h
        have hlt : c < 0 := lt_of_le_of_ne h hc0
        rw [mul_neg_one, Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)]
    let T : ℤ := c * (P : ℤ) * (B : ℤ) * s
    have hT_eq : T = (c.natAbs : ℤ) * (P : ℤ) * (B : ℤ) := by
      dsimp only [T]; linear_combination (P : ℤ) * (B : ℤ) * hcs
    have hc_abs_pos : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc0
    have hT_ge_B : (B : ℤ) ≤ T := by
      rw [hT_eq]
      have h1 : (1 : ℤ) ≤ (c.natAbs : ℤ) * (P : ℤ) := by
        have : 1 ≤ c.natAbs * P := Nat.mul_pos hc_abs_pos hP_pos
        exact_mod_cast this
      nlinarith
    have hT_ge1 : (1 : ℤ) ≤ T := by
      have : (2 : ℤ) ≤ (B : ℤ) := by dsimp only [B]; omega
      omega
    -- Show f.eval T ≥ 2 + c.natAbs
    have hev_ge : (2 : ℤ) + (c.natAbs : ℤ) ≤ f.eval T := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
      have hlc : f.coeff f.natDegree = 1 := hf_mon.leadingCoeff
      rw [hlc, one_mul]
      have htail : -(∑ i ∈ Finset.range f.natDegree, ((f.coeff i).natAbs : ℤ)) *
          T ^ (f.natDegree - 1) ≤ ∑ i ∈ Finset.range f.natDegree, f.coeff i * T ^ i := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        apply Finset.sum_le_sum
        intro i hi
        have hilt : i < f.natDegree := Finset.mem_range.mp hi
        have hTi_le : T ^ i ≤ T ^ (f.natDegree - 1) :=
          pow_le_pow_right₀ hT_ge1 (by omega)
        have hTi_nn : 0 ≤ T ^ i := pow_nonneg (by omega) i
        have hc_ge : -((f.coeff i).natAbs : ℤ) ≤ f.coeff i := by
          rw [Int.natCast_natAbs]; exact neg_abs_le (f.coeff i)
        have h1 : -(((f.coeff i).natAbs : ℤ) * T ^ i) ≤ f.coeff i * T ^ i := by
          rw [← neg_mul]
          exact mul_le_mul_of_nonneg_right hc_ge hTi_nn
        have h2 : -(((f.coeff i).natAbs : ℤ) * T ^ (f.natDegree - 1)) ≤
            -(((f.coeff i).natAbs : ℤ) * T ^ i) := by
          have := mul_le_mul_of_nonneg_left hTi_le (Nat.cast_nonneg (f.coeff i).natAbs)
          linarith
        exact le_trans h2 h1
      have hpow_split : T ^ f.natDegree = T * T ^ (f.natDegree - 1) := by
        conv_lhs => rw [show f.natDegree = (f.natDegree - 1) + 1 by omega, pow_succ']
      have hTpow_ge1 : (1 : ℤ) ≤ T ^ (f.natDegree - 1) := one_le_pow₀ hT_ge1
      have hdiff : (2 : ℤ) + (c.natAbs : ℤ) ≤
          T - ∑ i ∈ Finset.range f.natDegree, ((f.coeff i).natAbs : ℤ) := by
        have hsub : (∑ i ∈ Finset.range f.natDegree, ((f.coeff i).natAbs : ℤ)) + (2 + (c.natAbs : ℤ)) = (B : ℤ) := by
          dsimp only [B]; push_cast; ring
        omega
      have hmain : ((2 : ℤ) + (c.natAbs : ℤ)) * T ^ (f.natDegree - 1) ≤
          T ^ f.natDegree + ∑ i ∈ Finset.range f.natDegree, f.coeff i * T ^ i := by
        rw [hpow_split]
        have := mul_le_mul_of_nonneg_right hdiff (by omega : (0 : ℤ) ≤ T ^ (f.natDegree - 1))
        linarith
      have hgt_c : (2 : ℤ) + (c.natAbs : ℤ) ≤ ((2 : ℤ) + (c.natAbs : ℤ)) * T ^ (f.natDegree - 1) := by
        nlinarith
      linarith
    -- Factor f.eval T = c * (1 + P * M)
    let M : ℤ := ∑ i ∈ Finset.range f.natDegree,
      f.coeff (i + 1) * ((B : ℤ) * s) * T ^ i
    have hfac : f.eval T = c * (1 + (P : ℤ) * M) := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, M, Finset.mul_sum]
      rw [add_comm]
      have hterm : ∀ i ∈ Finset.range f.natDegree,
          f.coeff (i + 1) * T ^ (i + 1) =
          c * ((P : ℤ) * (f.coeff (i + 1) * ((B : ℤ) * s) * T ^ i)) := by
        intro i _
        rw [pow_succ']
        dsimp only [T]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [c]; ring
    have hm_ge2 : 2 ≤ (1 + (P : ℤ) * M).natAbs := by
      have habs : (f.eval T).natAbs = c.natAbs * (1 + (P : ℤ) * M).natAbs := by
        rw [hfac, Int.natAbs_mul]
      have hgt : c.natAbs < (f.eval T).natAbs := by omega
      rw [habs] at hgt
      by_contra hle
      have hcases : (1 + (P : ℤ) * M).natAbs ≤ 1 := by omega
      have := Nat.mul_le_mul_left c.natAbs hcases
      omega
    let q : ℕ := (1 + (P : ℤ) * M).natAbs.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_abs : q ∣ (1 + (P : ℤ) * M).natAbs := Nat.minFac_dvd _
    have hq_dvd_z : (q : ℤ) ∣ 1 + (P : ℤ) * M := Int.ofNat_dvd_left.mpr hq_dvd_abs
    have hq_gt : N₁ < q := by
      by_contra hle; push Not at hle
      have hq_dvd_P : q ∣ P := Nat.dvd_factorial hq_prime.pos (le_trans hle (le_max_left _ _))
      have hq_dvd_Pz : (q : ℤ) ∣ (P : ℤ) * M := dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hq_dvd_P) M
      have hq_dvd_1 : (q : ℤ) ∣ 1 := by
        have := dvd_sub hq_dvd_z hq_dvd_Pz
        simpa using this
      have hq1 : q ∣ 1 := Int.ofNat_dvd.mp hq_dvd_1
      exact hq_prime.not_dvd_one hq1
    refine ⟨q, hq_gt, hq_prime, T, ?_⟩
    rw [hfac]
    exact dvd_mul_of_dvd_right hq_dvd_z c

private lemma galoisField_has_root_of_monic (f : Polynomial ℤ) (hf_mon : f.Monic)
    (hdeg : 1 ≤ f.natDegree) (q : ℕ) [Fact q.Prime] :
    ∃ θ : GaloisField q f.natDegree.factorial,
      Polynomial.eval₂ (Int.castRingHom (GaloisField q f.natDegree.factorial)) θ f = 0 := by
  let d := f.natDegree
  let fbar : Polynomial (ZMod q) := f.map (Int.castRingHom (ZMod q))
  have hfbar_mon : fbar.Monic := hf_mon.map _
  have hfbar_deg : fbar.natDegree = d := hf_mon.natDegree_map _
  have hfbar_nu : ¬ IsUnit fbar := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hfbar_nu hfbar_mon.ne_zero
  have _ : Fact (Irreducible g) := ⟨hg_irr⟩
  have hg_deg_pos : 1 ≤ g.natDegree := by
    by_contra hlt
    have hg0 : g.natDegree = 0 := by omega
    have hgc : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
    have hc_ne : g.coeff 0 ≠ 0 := fun h0 => hg_irr.ne_zero (by rw [hgc, h0, map_zero])
    exact hg_irr.not_isUnit (hgc ▸ (isUnit_iff_ne_zero.mpr hc_ne).map Polynomial.C)
  have hg_deg_le : g.natDegree ≤ d := by
    rw [← hfbar_deg]
    exact Polynomial.natDegree_le_of_dvd hg_dvd hfbar_mon.ne_zero
  have hr_dvd : Module.finrank (ZMod q) (AdjoinRoot g) ∣
      Module.finrank (ZMod q) (GaloisField q d.factorial) := by
    have hE_rank : Module.finrank (ZMod q) (AdjoinRoot g) = g.natDegree := by
      let pb := AdjoinRoot.powerBasis hg_irr.ne_zero
      rw [pb.finrank]
      exact AdjoinRoot.powerBasis_dim hg_irr.ne_zero
    have hG_rank : Module.finrank (ZMod q) (GaloisField q d.factorial) = d.factorial :=
      GaloisField.finrank q (Nat.factorial_ne_zero d)
    rw [hE_rank, hG_rank]
    exact Nat.dvd_factorial hg_deg_pos hg_deg_le
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hr_dvd
  let θ : GaloisField q d.factorial := φ (AdjoinRoot.root g)
  refine ⟨θ, ?_⟩
  have hg_θ : Polynomial.aeval θ g = 0 := by
    change Polynomial.aeval (φ (AdjoinRoot.root g)) g = 0
    rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  obtain ⟨w, hw⟩ := hg_dvd
  have hfbar_θ : Polynomial.aeval θ fbar = 0 := by
    rw [hw, map_mul, hg_θ, zero_mul]
  have hcomp : (algebraMap (ZMod q) (GaloisField q d.factorial)).comp (Int.castRingHom (ZMod q)) =
      Int.castRingHom (GaloisField q d.factorial) := RingHom.ext_int _ _
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] at hfbar_θ
  exact hfbar_θ

/-! ### 5. Existence of a complex collision and affine normalization -/

private lemma gi_chain (F : Fin 2 → Plane ℂ) (P : Plane ℂ) (i : Fin 2) :
    pderiv i (bind₁ F P) = pderiv i (F 0) * bind₁ F (pderiv 0 P) +
      pderiv i (F 1) * bind₁ F (pderiv 1 P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp => fin_cases j <;> simp [hp] <;> ring

private lemma gi_drop {p : Plane ℂ} {i : Fin 2} (hn : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hb (s : Fin 2 →₀ ℕ) (hs : s ∈ (pderiv i p).support) : s.degree < p.totalDegree := by
    rw [mem_support_iff, coeff_pderiv] at hs
    have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hs))
    change (s + Finsupp.single i 1).degree ≤ p.totalDegree at h
    simp only [map_add, Finsupp.degree_single] at h
    omega
  obtain ⟨s, hs⟩ := support_nonempty.mpr hn
  exact (Finset.sup_lt_iff (Nat.zero_lt_of_lt (hb s hs))).mpr hb

private lemma gi_injective (F : Fin 2 → Plane ℂ)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1))) :
    Function.Injective (bind₁ F) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro p h
  induction p using (measure (fun t : Plane ℂ => t.totalDegree)).wf.induction with
  | h p ih =>
    have hh (i : Fin 2) := gi_chain F p i
    simp only [h, map_zero] at hh
    have kh (i : Fin 2) : bind₁ F (pderiv i p) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hJ.ne_zero
      fin_cases i
      · change (_ - _) * bind₁ F (pderiv 0 p) = 0
        linear_combination pderiv 0 (F 1) * hh 1 - pderiv 1 (F 1) * hh 0
      · change (_ - _) * bind₁ F (pderiv 1 p) = 0
        linear_combination pderiv 1 (F 0) * hh 0 - pderiv 0 (F 0) * hh 1
    have hz (i : Fin 2) : pderiv i p = 0 := by
      by_contra hn
      exact hn (ih _ (gi_drop hn) (kh i))
    have he : p = C (p.coeff 0) := by
      ext s
      by_cases hs : s = 0
      · simp [hs]
      · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs
        change s i ≠ 0 at hi
        have h := coeff_pderiv (i := i) p (s - Finsupp.single i 1)
        rw [hz, Finsupp.sub_add_single_one_cancel hi] at h
        change (0 : ℂ) = _ at h
        have ha : (((s - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : ℂ) + 1 ≠ 0 := by
          rw [← Nat.cast_succ]
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        simp [coeff_C, (mul_eq_zero.mp h.symm).resolve_right ha, Ne.symm hs]
    have hc := congrArg (bind₁ F) he
    have hzC : C (p.coeff 0) = (0 : Plane ℂ) := by simpa [h] using hc.symm
    exact he.trans hzC

private lemma bind₁_mem_imageField (F : Fin 2 → Plane ℂ) (p : Plane ℂ) :
    algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (bind₁ F p) ∈
      IntermediateField.adjoin ℂ
        (Set.range (fun i : Fin 2 => algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (F i))) := by
  classical
  let K := IntermediateField.adjoin ℂ
    (Set.range (fun i : Fin 2 => algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (F i)))
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [bind₁_C_right]
    change algebraMap ℂ (FractionRing (Plane ℂ)) c ∈ K
    exact IntermediateField.algebraMap_mem K c
  | add p q hp hq =>
    rw [map_add, map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, bind₁_X_right, map_mul]
    exact mul_mem hp (IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩)

private lemma isAlgebraic_of_inj (F : Fin 2 → Plane ℂ) (hinj : Function.Injective (bind₁ F))
    (x : Plane ℂ) :
    IsAlgebraic
      (IntermediateField.adjoin ℂ
        (Set.range (fun i : Fin 2 => algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (F i))))
      (algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) x) := by
  classical
  let A := Plane ℂ
  let L := FractionRing A
  let K := IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
  let D := max 1 (max (F 0).totalDegree (max (F 1).totalDegree x.totalDegree))
  let m := (3 * D + 2) ^ 2
  let N := 3 * m * D
  let T := Fin m × Fin m × Fin m
  let B := Fin (N + 1) × Fin (N + 1)
  let mon : T → A := fun t => F 0 ^ t.1.1 * F 1 ^ t.2.1.1 * x ^ t.2.2.1
  let poly : (T → ℂ) →ₗ[ℂ] A :=
    { toFun := fun w => ∑ t : T, C (w t) * mon t
      map_add' := fun u v => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← smul_eq_C_mul]
        rfl }
  let evB : A →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun p b => p.coeff (Finsupp.single 0 b.1.1 + Finsupp.single 1 b.2.1)
      map_add' := fun p q => by
        ext b
        exact (MvPolynomial.lcoeff ℂ _).map_add p q
      map_smul' := fun c p => by
        ext b
        exact MvPolynomial.coeff_smul _ c p }
  let Ψ : (T → ℂ) →ₗ[ℂ] (B → ℂ) := evB.comp poly
  have hlt : Module.finrank ℂ (B → ℂ) < Module.finrank ℂ (T → ℂ) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      B, T, Fintype.card_prod, Fintype.card_fin]
    have hD1 : 1 ≤ D := le_max_left _ _
    have hm1 : 1 ≤ m := by dsimp only [m]; nlinarith
    have hN1 : N + 1 ≤ (3 * D + 1) * m := by dsimp only [N]; nlinarith
    have hsq : (3 * D + 1) ^ 2 < m := by dsimp only [m]; nlinarith
    have h1 : (N + 1) * (N + 1) ≤ ((3 * D + 1) * m) * ((3 * D + 1) * m) :=
      Nat.mul_le_mul hN1 hN1
    have h2 : ((3 * D + 1) * m) * ((3 * D + 1) * m) = (3 * D + 1) ^ 2 * (m * m) := by ring
    have h3 : (3 * D + 1) ^ 2 * (m * m) < m * (m * m) :=
      Nat.mul_lt_mul_of_pos_right hsq (by nlinarith)
    omega
  have hnotinj : ¬ Function.Injective Ψ := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective h
    omega
  have hexw : ∃ w : T → ℂ, w ≠ 0 ∧ Ψ w = 0 := by
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨w₁, w₂, heq, hne⟩ := hnotinj
    exact ⟨w₁ - w₂, sub_ne_zero.mpr hne, by rw [map_sub, heq, sub_self]⟩
  obtain ⟨w, hw_ne, hΨw⟩ := hexw
  have hdeg_poly : (poly w).totalDegree ≤ N := by
    apply totalDegree_finsetSum_le
    intro t _
    calc (C (w t) * mon t).totalDegree
        ≤ (C (w t)).totalDegree + (mon t).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + ((F 0 ^ t.1.1 * F 1 ^ t.2.1.1).totalDegree + (x ^ t.2.2.1).totalDegree) := by
          rw [totalDegree_C]; exact Nat.add_le_add_left (totalDegree_mul _ _) _
      _ ≤ (F 0 ^ t.1.1).totalDegree + (F 1 ^ t.2.1.1).totalDegree + (x ^ t.2.2.1).totalDegree := by
          rw [zero_add]; exact Nat.add_le_add_right (totalDegree_mul _ _) _
      _ ≤ t.1.1 * (F 0).totalDegree + t.2.1.1 * (F 1).totalDegree + t.2.2.1 * x.totalDegree := by
          exact Nat.add_le_add (Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _))
            (totalDegree_pow _ _)
      _ ≤ m * D + m * D + m * D := by
          have h0 : (F 0).totalDegree ≤ D :=
            (le_max_left _ _).trans (le_max_right _ _)
          have h1 : (F 1).totalDegree ≤ D :=
            ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
          have h2 : x.totalDegree ≤ D :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
          exact Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul t.1.2.le h0) (Nat.mul_le_mul t.2.1.2.le h1))
            (Nat.mul_le_mul t.2.2.2.le h2)
      _ = N := by dsimp only [N]; ring
  have hpoly0 : poly w = 0 := by
    ext s
    rw [show (0 : A).coeff s = 0 by simp]
    by_cases hs : s 0 ≤ N ∧ s 1 ≤ N
    · have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
        ext i; fin_cases i <;> simp
      rw [hs_eq]
      have h := congrFun hΨw (⟨s 0, Nat.lt_succ_of_le hs.1⟩, ⟨s 1, Nat.lt_succ_of_le hs.2⟩)
      exact h
    · by_contra hne
      have hle := le_totalDegree (mem_support_iff.mpr hne)
      rw [sum_two] at hle
      omega
  let P : Fin m → A := fun c =>
    ∑ a : Fin m, ∑ b : Fin m, C (w (a, b, c)) * X 0 ^ a.1 * X 1 ^ b.1
  have hsumP : ∑ c : Fin m, bind₁ F (P c) * x ^ c.1 = 0 := by
    rw [← hpoly0]
    dsimp only [poly, mon, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.sum_prod_type]
    conv_rhs => arg 2; ext a; rw [Fintype.sum_prod_type]
    have hswap : ∀ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        C (w (a, b, c)) * (F 0 ^ a.1 * F 1 ^ b.1 * x ^ c.1) =
        ∑ c : Fin m, ∑ b : Fin m, C (w (a, b, c)) * (F 0 ^ a.1 * F 1 ^ b.1 * x ^ c.1) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    simp only [P, map_sum, map_mul, map_pow, bind₁_C_right, bind₁_X_right, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hmon_eq : ∀ (r : ℂ) (a b : ℕ),
      C r * X (0 : Fin 2) ^ a * X (1 : Fin 2) ^ b =
        monomial (Finsupp.single 0 a + Finsupp.single 1 b) r := by
    intro r a b
    rw [C_mul_X_pow_eq_monomial, ← one_mul (X (1 : Fin 2) ^ b), ← C_1,
      C_mul_X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have hex_c0 : ∃ c₀ : Fin m, P c₀ ≠ 0 := by
    have ⟨t₀, ht₀⟩ : ∃ t₀ : T, w t₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hw_ne (funext h)
    refine ⟨t₀.2.2, fun h0 => ht₀ ?_⟩
    have hcoeff := congrArg (fun p : A => p.coeff (Finsupp.single 0 t₀.1.1 + Finsupp.single 1 t₀.2.1.1)) h0
    rw [show (0 : A).coeff _ = 0 by simp] at hcoeff
    have hval : (P t₀.2.2).coeff (Finsupp.single 0 t₀.1.1 + Finsupp.single 1 t₀.2.1.1) = w t₀ := by
      dsimp only [P]
      rw [coeff_sum, Finset.sum_eq_single t₀.1]
      · rw [coeff_sum, Finset.sum_eq_single t₀.2.1]
        · rw [hmon_eq, coeff_monomial]
          simp
        · intro b _ hb
          rw [hmon_eq, coeff_monomial, ite_eq_right]
          intro heq
          exfalso
          apply hb
          apply Fin.ext
          have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) heq
          simpa using h1
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        rw [coeff_sum]
        apply Finset.sum_eq_zero
        intro b _
        rw [hmon_eq, coeff_monomial, ite_eq_right]
        intro heq
        exfalso
        apply ha
        apply Fin.ext
        have h0' := congrArg (fun d : Fin 2 →₀ ℕ => d 0) heq
        simpa using h0'
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hval.symm.trans hcoeff
  obtain ⟨c₀, hc₀⟩ := hex_c0
  let Q : Polynomial K :=
    ∑ c : Fin m, Polynomial.C (⟨algebraMap A L (bind₁ F (P c)), bind₁_mem_imageField F (P c)⟩ : K) *
      Polynomial.X ^ c.1
  refine ⟨Q, ?_, ?_⟩
  · intro hQ0
    have hcoeff := congrArg (fun q : Polynomial K => q.coeff c₀.1) hQ0
    rw [Polynomial.coeff_zero] at hcoeff
    have hval : Q.coeff c₀.1 = ⟨algebraMap A L (bind₁ F (P c₀)), bind₁_mem_imageField F (P c₀)⟩ := by
      change Polynomial.lcoeff K c₀.1 Q = _
      dsimp only [Q]
      rw [map_sum, Finset.sum_eq_single c₀]
      · simp [Polynomial.lcoeff_apply]
      · intro c _ hc
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rw [ite_eq_right]
        intro h
        exact absurd (Fin.ext h.symm) hc
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval] at hcoeff
    have hval0 : algebraMap A L (bind₁ F (P c₀)) = 0 := congrArg Subtype.val hcoeff
    have hbind0 : bind₁ F (P c₀) = 0 := IsFractionRing.injective A L (by simpa using hval0)
    exact hc₀ (hinj (by simpa using hbind0))
  · dsimp only [Q]
    rw [map_sum]
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    change ∑ c : Fin m, algebraMap A L (bind₁ F (P c)) * algebraMap A L x ^ c.1 = 0
    have h1 : (∑ c : Fin m, algebraMap A L (bind₁ F (P c)) * algebraMap A L x ^ c.1) =
        algebraMap A L (∑ c : Fin m, bind₁ F (P c) * x ^ c.1) := by
      simp only [map_sum, map_mul, map_pow]
    rw [h1, hsumP, map_zero]

private lemma finiteDimensional_imageField (F : Fin 2 → Plane ℂ)
    (hinj : Function.Injective (bind₁ F)) :
    FiniteDimensional
      (IntermediateField.adjoin ℂ
        (Set.range (fun i : Fin 2 => algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (F i))))
      (FractionRing (Plane ℂ)) := by
  classical
  let A := Plane ℂ
  let L := FractionRing A
  let K := IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
  have h1 : IsIntegral K (algebraMap A L (X 0)) := (isAlgebraic_of_inj F hinj (X 0)).isIntegral
  have h2 : IsIntegral K (algebraMap A L (X 1)) := (isAlgebraic_of_inj F hinj (X 1)).isIntegral
  let K' : IntermediateField K L :=
    IntermediateField.adjoin K ({algebraMap A L (X 0), algebraMap A L (X 1)} : Set L)
  have hfin' : FiniteDimensional K K' :=
    IntermediateField.finiteDimensional_adjoin_pair h1 h2
  have htop : K' = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmemA : ∀ r : A, algebraMap A L r ∈ K' := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c =>
        have h : algebraMap A L (C c) = algebraMap K L (algebraMap ℂ K c) := rfl
        rw [h]
        exact IntermediateField.algebraMap_mem K' _
      | add r₁ r₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | mul_X r i hr =>
        rw [map_mul]
        refine mul_mem hr (IntermediateField.subset_adjoin K _ ?_)
        fin_cases i <;> simp
    exact div_mem (hmemA p) (hmemA q)
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv

private lemma exists_two_roots_of_monic_sep (Pbar Ubar Vbar : Polynomial ℂ)
    (hPbar_mon : Pbar.Monic) (hPbar_deg : 2 ≤ Pbar.natDegree)
    (hUV_bar : Ubar * Pbar + Vbar * Pbar.derivative = 1) :
    ∃ t₁ t₂ : ℂ, t₁ ≠ t₂ ∧ Pbar.eval t₁ = 0 ∧ Pbar.eval t₂ = 0 := by
  have hPbar_deg_pos : Pbar.degree ≠ 0 :=
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  obtain ⟨t₁, ht₁⟩ := IsAlgClosed.exists_root Pbar hPbar_deg_pos
  have ht₁_ev : Pbar.eval t₁ = 0 := ht₁
  obtain ⟨H, hH⟩ := Polynomial.dvd_iff_isRoot.mpr ht₁
  have hH_ne : H ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hH; exact hPbar_mon.ne_zero hH
  have hH_deg : H.natDegree = Pbar.natDegree - 1 := by
    have h1 := congrArg Polynomial.natDegree hH
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero t₁) hH_ne,
      Polynomial.natDegree_X_sub_C] at h1
    omega
  have hH_deg_pos : H.degree ≠ 0 :=
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  obtain ⟨t₂, ht₂⟩ := IsAlgClosed.exists_root H hH_deg_pos
  have ht₂_ev : H.eval t₂ = 0 := ht₂
  have ht₂_root : Pbar.eval t₂ = 0 := by
    rw [hH, Polynomial.eval_mul, ht₂_ev, mul_zero]
  refine ⟨t₁, t₂, ?_, ht₁_ev, ht₂_root⟩
  rintro rfl
  have hder : Pbar.derivative.eval t₁ = 0 := by
    rw [hH, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul, add_zero, ht₂_ev, mul_zero]
  have h1 := congrArg (Polynomial.eval t₁) hUV_bar
  simp only [Polynomial.eval_add, Polynomial.eval_mul, ht₁_ev, hder, mul_zero, add_zero,
    Polynomial.eval_one] at h1
  exact zero_ne_one h1

private lemma collision_from_ring_data {R : Type} [CommRing R]
    (F : Fin 2 → Plane ℂ) (u v : Plane ℂ) (y : Fin 2 → ℂ)
    (alg : Plane ℂ →+* R) (evy : R →+* ℂ)
    (jy : R →+* FractionRing (Plane ℂ))
    (hevy_alg : ∀ p : Plane ℂ, evy (alg p) = eval y p)
    (hjy_alg : ∀ p : Plane ℂ, jy (alg p) = algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) p)
    (hjy_inj : Function.Injective jy)
    (PL UL VL : Polynomial (FractionRing (Plane ℂ)))
    (RL QL : Fin 2 → Polynomial (FractionRing (Plane ℂ)))
    (QαL W1L W2L : Polynomial (FractionRing (Plane ℂ)))
    (Pl Ul Vl Q0l Q1l Qαl W1l W2l : Polynomial R) (Rl : Fin 2 → Polynomial R)
    (hPl : Pl.map jy = PL) (hUl : Ul.map jy = UL) (hVl : Vl.map jy = VL)
    (hRl_map : ∀ i : Fin 2, (Rl i).map jy = RL i)
    (hQ0l : Q0l.map jy = QL 0) (hQ1l : Q1l.map jy = QL 1)
    (hQαl : Qαl.map jy = QαL) (hW1l : W1l.map jy = W1L) (hW2l : W2l.map jy = W2L)
    (hPL_mon : PL.Monic) (hPL_deg : 2 ≤ PL.natDegree)
    (hUVL : UL * PL + VL * PL.derivative = 1)
    (hEL : ∀ i : Fin 2,
      eval₂Hom (Polynomial.C.comp ((algebraMap (Plane ℂ) (FractionRing (Plane ℂ))).comp C)) RL (F i) -
        Polynomial.C (algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (X i)) = PL * QL i)
    (hEαL :
      eval₂Hom (Polynomial.C.comp ((algebraMap (Plane ℂ) (FractionRing (Plane ℂ))).comp C)) RL u -
        Polynomial.X * eval₂Hom (Polynomial.C.comp ((algebraMap (Plane ℂ) (FractionRing (Plane ℂ))).comp C)) RL v =
        PL * QαL)
    (hWL :
      W1L * PL + W2L * eval₂Hom (Polynomial.C.comp ((algebraMap (Plane ℂ) (FractionRing (Plane ℂ))).comp C)) RL v = 1) :
    ∃ a b : Fin 2 → ℂ, a ≠ b ∧ (fun i => eval a (F i)) = (fun i => eval b (F i)) := by
  classical
  let A := Plane ℂ
  let L := FractionRing A
  let evalMvLoc : A →+* Polynomial R :=
    eval₂Hom (Polynomial.C.comp (alg.comp C)) Rl
  let evalMvL : A →+* Polynomial L :=
    eval₂Hom (Polynomial.C.comp ((algebraMap A L).comp C)) RL
  have hevalMvLoc_map : ∀ p : A, (evalMvLoc p).map jy = evalMvL p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h1 : evalMvLoc (C c) = Polynomial.C (alg (C c)) := eval₂_C _ Rl c
      have h2 : evalMvL (C c) = Polynomial.C (algebraMap A L (C c)) := eval₂_C _ RL c
      rw [h1, h2, Polynomial.map_C]
      exact congrArg Polynomial.C (hjy_alg (C c))
    | add p q hp hq =>
      rw [map_add, Polynomial.map_add, map_add, hp, hq]
    | mul_X p i hp =>
      have h1 : evalMvLoc (X i) = Rl i := eval₂_X _ Rl i
      have h2 : evalMvL (X i) = RL i := eval₂_X _ RL i
      rw [map_mul, Polynomial.map_mul, hp, h1, hRl_map i, map_mul, h2]
  have hUV_loc : Ul * Pl + Vl * Pl.derivative = 1 := by
    apply Polynomial.map_injective jy hjy_inj
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_one, hUl, hPl, hVl]
    exact hUVL
  have hE_loc : ∀ i : Fin 2,
      evalMvLoc (F i) - Polynomial.C (alg (X i)) = Pl * (if i = 0 then Q0l else Q1l) := by
    intro i
    apply Polynomial.map_injective jy hjy_inj
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_mul, hevalMvLoc_map, hPl, hjy_alg (X i)]
    have hq : (if i = 0 then Q0l else Q1l).map jy = QL i := by
      fin_cases i
      · simpa using hQ0l
      · simpa using hQ1l
    rw [hq]
    exact hEL i
  have hEα_loc : evalMvLoc u - Polynomial.X * evalMvLoc v = Pl * Qαl := by
    apply Polynomial.map_injective jy hjy_inj
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X,
      hevalMvLoc_map, hevalMvLoc_map, hPl, hQαl]
    exact hEαL
  have hW_loc : W1l * Pl + W2l * evalMvLoc v = 1 := by
    apply Polynomial.map_injective jy hjy_inj
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
      hW1l, hPl, hW2l, hevalMvLoc_map]
    exact hWL
  have hPl_mon : Pl.Monic := by
    have h1 : (Pl.map jy).Monic := hPl ▸ hPL_mon
    have hdeg_eq : Pl.natDegree = (Pl.map jy).natDegree :=
      (Polynomial.natDegree_map_eq_of_injective hjy_inj Pl).symm
    have hlc : jy Pl.leadingCoeff = (Pl.map jy).leadingCoeff := by
      change jy (Pl.coeff Pl.natDegree) = (Pl.map jy).coeff (Pl.map jy).natDegree
      rw [← hdeg_eq, Polynomial.coeff_map]
    rw [h1.leadingCoeff, ← map_one jy] at hlc
    exact hjy_inj hlc
  have hPl_deg : 2 ≤ Pl.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hjy_inj Pl, hPl]
    exact hPL_deg
  let Pbar := Pl.map evy
  let Ubar := Ul.map evy
  let Vbar := Vl.map evy
  let Rbar : Fin 2 → Polynomial ℂ := fun i => (Rl i).map evy
  have hPbar_mon : Pbar.Monic := hPl_mon.map evy
  have hPbar_deg : 2 ≤ Pbar.natDegree := by
    rw [hPl_mon.natDegree_map evy]; exact hPl_deg
  have hUV_bar : Ubar * Pbar + Vbar * Pbar.derivative = 1 := by
    have h := congrArg (Polynomial.map evy) hUV_loc
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_one] at h
    exact h
  obtain ⟨t₁, t₂, ht_ne, ht₁, ht₂_root⟩ :=
    exists_two_roots_of_monic_sep Pbar Ubar Vbar hPbar_mon hPbar_deg hUV_bar
  have hev_bar : ∀ (p : A) (t : ℂ),
      ((evalMvLoc p).map evy).eval t = eval (fun i => (Rbar i).eval t) p := by
    intro p t
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h1 : evalMvLoc (C c) = Polynomial.C (alg (C c)) := eval₂_C _ Rl c
      rw [h1, Polynomial.map_C, Polynomial.eval_C, eval_C]
      simpa using hevy_alg (C c)
    | add p q hp hq =>
      simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp =>
      have h1 : evalMvLoc (X i) = Rl i := eval₂_X _ Rl i
      rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, h1, hp, eval_mul, eval_X]
  let pt : ℂ → (Fin 2 → ℂ) := fun t i => (Rbar i).eval t
  have hF_val : ∀ (t : ℂ), Pbar.eval t = 0 → ∀ i : Fin 2, eval (pt t) (F i) = y i := by
    intro t ht i
    have h := congrArg (fun q => (q.map evy).eval t) (hE_loc i)
    simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_mul, hev_bar] at h
    have hxi : evy (alg (X i)) = y i := by simpa using hevy_alg (X i)
    rw [hxi, show Pl.map evy = Pbar from rfl, ht, zero_mul] at h
    exact sub_eq_zero.mp h
  have huv_val : ∀ (t : ℂ), Pbar.eval t = 0 →
      eval (pt t) u = t * eval (pt t) v ∧ eval (pt t) v ≠ 0 := by
    intro t ht
    constructor
    · have h := congrArg (fun q => (q.map evy).eval t) hEα_loc
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_X, hev_bar] at h
      rw [show Pl.map evy = Pbar from rfl, ht, zero_mul] at h
      exact sub_eq_zero.mp h
    · intro hv0
      have h := congrArg (fun q => (q.map evy).eval t) hW_loc
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_one, hev_bar] at h
      rw [show Pl.map evy = Pbar from rfl, ht, hv0, mul_zero, mul_zero, add_zero] at h
      exact zero_ne_one h
  refine ⟨pt t₁, pt t₂, ?_, funext fun i => (hF_val t₁ ht₁ i).trans (hF_val t₂ ht₂_root i).symm⟩
  intro heq
  obtain ⟨hu1, hv1⟩ := huv_val t₁ ht₁
  obtain ⟨hu2, _⟩ := huv_val t₂ ht₂_root
  rw [heq] at hu1 hv1
  have hmul : t₁ * eval (pt t₂) v = t₂ * eval (pt t₂) v := hu1.symm.trans hu2
  exact ht_ne (mul_right_cancel₀ hv1 hmul)

private lemma collision_from_frac_data (F : Fin 2 → Plane ℂ) (u v : Plane ℂ)
    (PL UL VL : Polynomial (FractionRing (Plane ℂ)))
    (RL QL : Fin 2 → Polynomial (FractionRing (Plane ℂ)))
    (QαL W1L W2L : Polynomial (FractionRing (Plane ℂ)))
    (hPL_mon : PL.Monic) (hPL_deg : 2 ≤ PL.natDegree)
    (hUVL : UL * PL + VL * PL.derivative = 1)
    (hEL : ∀ i : Fin 2,
      eval₂Hom (Polynomial.C.comp ((algebraMap (Plane ℂ) (FractionRing (Plane ℂ))).comp C)) RL (F i) -
        Polynomial.C (algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (X i)) = PL * QL i)
    (hEαL :
      eval₂Hom (Polynomial.C.comp ((algebraMap (Plane ℂ) (FractionRing (Plane ℂ))).comp C)) RL u -
        Polynomial.X * eval₂Hom (Polynomial.C.comp ((algebraMap (Plane ℂ) (FractionRing (Plane ℂ))).comp C)) RL v =
        PL * QαL)
    (hWL :
      W1L * PL + W2L * eval₂Hom (Polynomial.C.comp ((algebraMap (Plane ℂ) (FractionRing (Plane ℂ))).comp C)) RL v = 1) :
    ∃ a b : Fin 2 → ℂ, a ≠ b ∧ (fun i => eval a (F i)) = (fun i => eval b (F i)) := by
  classical
  let A := Plane ℂ
  let L := FractionRing A
  let allPolys : List (Polynomial L) :=
    [PL, UL, VL, RL 0, RL 1, QL 0, QL 1, QαL, W1L, W2L]
  have hrep : ∀ z : L, ∃ a b : A, b ≠ 0 ∧ z = algebraMap A L a / algebraMap A L b := by
    intro z
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := A) z
    exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩
  choose numA denA hdenA_ne hdenA_eq using hrep
  let D_prod : A := (allPolys.map (fun q => ∏ n ∈ q.support, denA (q.coeff n))).prod
  have hD_ne : D_prod ≠ 0 := by
    have hlist_ne : ∀ (l : List A), (∀ x ∈ l, x ≠ 0) → l.prod ≠ 0 := by
      intro l hl
      induction l with
      | nil => exact one_ne_zero
      | cons a t ih =>
        rw [List.prod_cons]
        exact mul_ne_zero (hl a (by simp)) (ih (fun x hx => hl x (by simp [hx])))
    apply hlist_ne
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨q, _, rfl⟩ := hx
    exact Finset.prod_ne_zero_iff.mpr (fun n _ => hdenA_ne (q.coeff n))
  have hex_y : ∃ y : Fin 2 → ℂ, eval y D_prod ≠ 0 := by
    by_contra h
    push Not at h
    exact hD_ne (MvPolynomial.funext fun y => by simpa using h y)
  obtain ⟨y, hy_ne⟩ := hex_y
  have hneL : ∀ b : A, eval y b ≠ 0 → algebraMap A L b ≠ 0 := by
    intro b hb h0
    have hb0 : b = 0 := IsFractionRing.injective A L (by simpa using h0)
    exact hb (by rw [hb0, map_zero])
  let Ry : Subring L :=
    { carrier := {z : L | ∃ a b : A, eval y b ≠ 0 ∧ z = algebraMap A L a / algebraMap A L b}
      one_mem' := ⟨1, 1, by simp, by simp⟩
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        exact ⟨-a, b, hb, by rw [map_neg, ← neg_div]⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, by
          rw [map_mul, map_mul, div_mul_div_comm]⟩, add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (hneL b₁ hb₁) (hneL b₂ hb₂)]
        ring }
  have hev_wd : ∀ (a₁ b₁ a₂ b₂ : A), eval y b₁ ≠ 0 → eval y b₂ ≠ 0 →
      algebraMap A L a₁ / algebraMap A L b₁ = algebraMap A L a₂ / algebraMap A L b₂ →
      eval y a₁ / eval y b₁ = eval y a₂ / eval y b₂ := by
    intro a₁ b₁ a₂ b₂ hb₁ hb₂ heq
    have hmulL : algebraMap A L (a₁ * b₂) = algebraMap A L (a₂ * b₁) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff (hneL b₁ hb₁) (hneL b₂ hb₂)).mp heq
    have hmulA : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective A L hmulL
    have hmulC : eval y a₁ * eval y b₂ = eval y a₂ * eval y b₁ := by
      have h := congrArg (eval y) hmulA
      simpa only [map_mul] using h
    exact (div_eq_div_iff hb₁ hb₂).mpr hmulC
  let evFun : Ry → ℂ := fun z =>
    eval y z.2.choose / eval y z.2.choose_spec.choose
  have hevFun_eq : ∀ (z : Ry) (a b : A) (hb : eval y b ≠ 0),
      z.1 = algebraMap A L a / algebraMap A L b → evFun z = eval y a / eval y b := by
    intro z a b hb hz
    have hspec := z.2.choose_spec.choose_spec
    exact hev_wd _ _ a b hspec.1 hb (hspec.2.symm.trans hz)
  let evy : Ry →+* ℂ :=
    { toFun := evFun
      map_one' := by
        rw [hevFun_eq 1 1 1 (by simp) (by simp)]
        simp
      map_zero' := by
        rw [hevFun_eq 0 0 1 (by simp) (by simp)]
        simp
      map_mul' := fun z₁ z₂ => by
        obtain ⟨a₁, b₁, hb₁, hz₁⟩ := z₁.2
        obtain ⟨a₂, b₂, hb₂, hz₂⟩ := z₂.2
        rw [hevFun_eq z₁ a₁ b₁ hb₁ hz₁, hevFun_eq z₂ a₂ b₂ hb₂ hz₂]
        have hz12 : (z₁ * z₂).1 = algebraMap A L (a₁ * a₂) / algebraMap A L (b₁ * b₂) := by
          change z₁.1 * z₂.1 = _
          rw [hz₁, hz₂, map_mul, map_mul, div_mul_div_comm]
        rw [hevFun_eq (z₁ * z₂) (a₁ * a₂) (b₁ * b₂) (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂) hz12]
        rw [map_mul, map_mul, div_mul_div_comm]
      map_add' := fun z₁ z₂ => by
        obtain ⟨a₁, b₁, hb₁, hz₁⟩ := z₁.2
        obtain ⟨a₂, b₂, hb₂, hz₂⟩ := z₂.2
        rw [hevFun_eq z₁ a₁ b₁ hb₁ hz₁, hevFun_eq z₂ a₂ b₂ hb₂ hz₂]
        have hz12 : (z₁ + z₂).1 = algebraMap A L (a₁ * b₂ + a₂ * b₁) / algebraMap A L (b₁ * b₂) := by
          change z₁.1 + z₂.1 = _
          rw [hz₁, hz₂, map_add, map_mul, map_mul, map_mul,
            div_add_div _ _ (hneL b₁ hb₁) (hneL b₂ hb₂)]
          ring
        rw [hevFun_eq (z₁ + z₂) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂)
          (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂) hz12]
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb₁ hb₂]
        ring }
  let alg : A →+* Ry := (algebraMap A L).codRestrict Ry (fun p => ⟨p, 1, by simp, by simp⟩)
  have hevy_alg : ∀ p : A, evy (alg p) = eval y p := by
    intro p
    change evFun (alg p) = eval y p
    rw [hevFun_eq (alg p) p 1 (by simp) (by simp [alg])]
    simp
  have hmem_den : ∀ q ∈ allPolys, ∀ n ∈ q.support, eval y (denA (q.coeff n)) ≠ 0 := by
    intro q hq n hn h0
    apply hy_ne
    have hdvd1 : denA (q.coeff n) ∣ ∏ k ∈ q.support, denA (q.coeff k) :=
      Finset.dvd_prod_of_mem _ hn
    have hdvd2 : (∏ k ∈ q.support, denA (q.coeff k)) ∣ D_prod :=
      List.dvd_prod (List.mem_map_of_mem hq)
    obtain ⟨w, hw⟩ := dvd_trans hdvd1 hdvd2
    rw [hw, map_mul, h0, zero_mul]
  have hlift_poly : ∀ q ∈ allPolys, ∃ qL : Polynomial Ry, qL.map Ry.subtype = q := by
    intro q hq
    refine ⟨∑ n ∈ q.support,
      Polynomial.C (if hn : n ∈ q.support then
        ⟨q.coeff n, ⟨numA (q.coeff n), denA (q.coeff n), hmem_den q hq n hn, hdenA_eq (q.coeff n)⟩⟩
      else 0) * Polynomial.X ^ n, ?_⟩
    rw [Polynomial.map_sum]
    conv_rhs => rw [q.as_sum_support_C_mul_X_pow]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [hn, ↓reduceDIte]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    rfl
  obtain ⟨Pl, hPl⟩ := hlift_poly PL (by simp [allPolys])
  obtain ⟨Ul, hUl⟩ := hlift_poly UL (by simp [allPolys])
  obtain ⟨Vl, hVl⟩ := hlift_poly VL (by simp [allPolys])
  obtain ⟨R0l, hR0l⟩ := hlift_poly (RL 0) (by simp [allPolys])
  obtain ⟨R1l, hR1l⟩ := hlift_poly (RL 1) (by simp [allPolys])
  obtain ⟨Q0l, hQ0l⟩ := hlift_poly (QL 0) (by simp [allPolys])
  obtain ⟨Q1l, hQ1l⟩ := hlift_poly (QL 1) (by simp [allPolys])
  obtain ⟨Qαl, hQαl⟩ := hlift_poly QαL (by simp [allPolys])
  obtain ⟨W1l, hW1l⟩ := hlift_poly W1L (by simp [allPolys])
  obtain ⟨W2l, hW2l⟩ := hlift_poly W2L (by simp [allPolys])
  let Rl : Fin 2 → Polynomial Ry := ![R0l, R1l]
  have hRl_map : ∀ i : Fin 2, (Rl i).map Ry.subtype = RL i := by
    intro i; fin_cases i <;> [exact hR0l; exact hR1l]
  exact collision_from_ring_data F u v y alg evy Ry.subtype
    hevy_alg (fun _ => rfl) Subtype.val_injective PL UL VL RL QL QαL W1L W2L
    Pl Ul Vl Q0l Q1l Qαl W1l W2l Rl
    hPl hUl hVl hRl_map hQ0l hQ1l hQαl hW1l hW2l hPL_mon hPL_deg hUVL hEL hEαL hWL

private lemma exists_collision_of_not_inv (F : Fin 2 → Plane ℂ)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)))
    (hni : ¬ ∃ G : Fin 2 → Plane ℂ,
      (fun i => bind₁ F (G i)) = X ∧ (fun i => bind₁ G (F i)) = X) :
    ∃ a b : Fin 2 → ℂ, a ≠ b ∧ (fun i => eval a (F i)) = (fun i => eval b (F i)) := by
  classical
  let A := Plane ℂ
  let L := FractionRing A
  let K := IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
  have hinj : Function.Injective (bind₁ F) := gi_injective F hJ
  have _ : FiniteDimensional K L := finiteDimensional_imageField F hinj
  have h3 : 3 ≤ Module.finrank K L := by
    have hgen := Conjectures.PlanarJacobian.GenericDegreeAtLeastThree
    dsimp only at hgen
    exact (hgen (fun G hJG hGal => Conjectures.PlanarJacobian.GaloisCase G hJG hGal) F hJ hni).2
  have _ : CharZero K := charZero_of_injective_ringHom (algebraMap ℂ K).injective
  have _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have _ : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element K L
  let P := minpoly K α
  have hα_int : IsIntegral K α := IsIntegral.of_finite K α
  have hP_mon : P.Monic := minpoly.monic hα_int
  have hP_irr : Irreducible P := minpoly.irreducible hα_int
  have hP_deg : 3 ≤ P.natDegree := by
    have hfr := IntermediateField.adjoin.finrank hα_int
    rw [hα_top, IntermediateField.finrank_top'] at hfr
    dsimp only [P]
    rw [← hfr]
    exact h3
  have hP_sep : P.Separable := Algebra.IsSeparable.isSeparable K α
  obtain ⟨U, V, hUV⟩ := hP_sep
  have hex_R : ∀ i : Fin 2, ∃ R : Polynomial K, Polynomial.aeval α R = algebraMap A L (X i) := by
    intro i
    have hmem : algebraMap A L (X i) ∈ (IntermediateField.adjoin K ({α} : Set L)).toSubalgebra := by
      rw [hα_top]; trivial
    rw [IntermediateField.adjoin_toSubalgebra, Algebra.adjoin_singleton_eq_range_aeval] at hmem
    exact hmem
  choose R hR using hex_R
  obtain ⟨u, v, hv_nzd, hα_div⟩ := IsFractionRing.div_surjective (A := A) α
  have hv_ne : v ≠ 0 := nonZeroDivisors.ne_zero hv_nzd
  let evalMvK : A →+* Polynomial K := eval₂Hom (Polynomial.C.comp (algebraMap ℂ K)) R
  have hevalMvK_α : ∀ p : A, Polynomial.aeval α (evalMvK p) = algebraMap A L p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      change Polynomial.aeval α (eval₂ (Polynomial.C.comp (algebraMap ℂ K)) R (C c)) = _
      rw [eval₂_C, RingHom.comp_apply, Polynomial.aeval_C]
      rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      have hx : evalMvK (X i) = R i := eval₂_X _ R i
      rw [map_mul, map_mul, hp, hx, hR i, ← map_mul]
  have hE_dvd : ∀ i : Fin 2, ∃ Q : Polynomial K,
      evalMvK (F i) - Polynomial.C (⟨algebraMap A L (F i), IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩⟩ : K) =
        P * Q := by
    intro i
    have h0 : Polynomial.aeval α
        (evalMvK (F i) - Polynomial.C (⟨algebraMap A L (F i), IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩⟩ : K)) = 0 := by
      rw [map_sub, hevalMvK_α, Polynomial.aeval_C]
      exact sub_self _
    exact minpoly.dvd K α h0
  choose Q hQ using hE_dvd
  have hEα_dvd : ∃ Qα : Polynomial K, evalMvK u - Polynomial.X * evalMvK v = P * Qα := by
    have h0 : Polynomial.aeval α (evalMvK u - Polynomial.X * evalMvK v) = 0 := by
      rw [map_sub, map_mul, Polynomial.aeval_X, hevalMvK_α, hevalMvK_α, ← hα_div]
      have hvL : algebraMap A L v ≠ 0 := by
        intro h; exact hv_ne (IsFractionRing.injective A L (by simpa using h))
      field_simp [hvL]
      ring
    exact minpoly.dvd K α h0
  obtain ⟨Qα, hQα⟩ := hEα_dvd
  have hP_cop_v : IsCoprime P (evalMvK v) := by
    rw [hP_irr.coprime_iff_not_dvd]
    rintro ⟨W, hW⟩
    have h0 : algebraMap A L v = 0 := by
      rw [← hevalMvK_α v, hW, map_mul, minpoly.aeval K α, zero_mul]
    exact hv_ne (IsFractionRing.injective A L (by simpa using h0))
  obtain ⟨W₁, W₂, hW⟩ := hP_cop_v
  have hg_inj : Function.Injective ((algebraMap A L).comp (bind₁ F).toRingHom) :=
    (IsFractionRing.injective A L).comp hinj
  let φF : L →+* L := IsFractionRing.lift hg_inj
  have hφF_inj : Function.Injective φF := φF.injective
  have hφF_alg : ∀ p : A, φF (algebraMap A L p) = algebraMap A L (bind₁ F p) := fun p =>
    IsLocalization.lift_eq _ p
  have hφF_mem : ∀ z : L, φF z ∈ K := by
    intro z
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    rw [map_div₀]
    change φF (algebraMap A L p) / φF (algebraMap A L q) ∈ K
    rw [hφF_alg p, hφF_alg q]
    exact div_mem (bind₁_mem_imageField F p) (bind₁_mem_imageField F q)
  let φK : L →+* K := φF.codRestrict K.toSubring hφF_mem
  have hφK_bij : Function.Bijective φK := by
    refine ⟨fun x y h => hφF_inj (congrArg Subtype.val h), fun y => ?_⟩
    let Kim : IntermediateField ℂ L :=
      { carrier := Set.range φF
        mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨z, rfl⟩; exact ⟨x * z, map_mul φF x z⟩, add_mem' := by
          rintro _ _ ⟨x, rfl⟩ ⟨z, rfl⟩; exact ⟨x + z, map_add φF x z⟩
        algebraMap_mem' := fun c => ⟨algebraMap A L (C c), by rw [hφF_alg, bind₁_C_right]; rfl⟩
        inv_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨z⁻¹, map_inv₀ φF z⟩ }
    have hle : K ≤ Kim := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨algebraMap A L (X i), by rw [hφF_alg, bind₁_X_right]⟩
    obtain ⟨x, hx⟩ := hle y.2
    exact ⟨x, Subtype.ext hx⟩
  let eF : L ≃+* K := RingEquiv.ofBijective φK hφK_bij
  let einv : K →+* L := eF.symm.toRingHom
  have heinv_C : ∀ c : ℂ, einv (algebraMap ℂ K c) = algebraMap A L (C c) := by
    intro c
    apply eF.injective
    change eF (eF.symm (algebraMap ℂ K c)) = eF (algebraMap A L (C c))
    rw [RingEquiv.apply_symm_apply]
    apply Subtype.ext
    change algebraMap ℂ L c = φF (algebraMap A L (C c))
    rw [hφF_alg, bind₁_C_right]
    rfl
  have heinv_F : ∀ i : Fin 2,
      einv ⟨algebraMap A L (F i), IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩⟩ = algebraMap A L (X i) := by
    intro i
    apply eF.injective
    change eF (eF.symm ⟨algebraMap A L (F i), IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩⟩) =
      eF (algebraMap A L (X i))
    rw [RingEquiv.apply_symm_apply]
    apply Subtype.ext
    change algebraMap A L (F i) = φF (algebraMap A L (X i))
    rw [hφF_alg, bind₁_X_right]
  let RL : Fin 2 → Polynomial L := fun i => (R i).map einv
  have heval_map : ∀ p : A,
      (evalMvK p).map einv =
        eval₂Hom (Polynomial.C.comp ((algebraMap A L).comp C)) RL p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h1 : evalMvK (C c) = Polynomial.C (algebraMap ℂ K c) := eval₂_C _ R c
      have h2 : eval₂Hom (Polynomial.C.comp ((algebraMap A L).comp C)) RL (C c) =
          Polynomial.C (algebraMap A L (C c)) := eval₂_C _ RL c
      rw [h1, h2, Polynomial.map_C, heinv_C c]
    | add p q hp hq =>
      rw [map_add, Polynomial.map_add, map_add, hp, hq]
    | mul_X p i hp =>
      have h1 : evalMvK (X i) = R i := eval₂_X _ R i
      have h2 : eval₂Hom (Polynomial.C.comp ((algebraMap A L).comp C)) RL (X i) = RL i :=
        eval₂_X _ RL i
      rw [map_mul, Polynomial.map_mul, hp, h1, map_mul, h2]
  refine collision_from_frac_data F u v (P.map einv) (U.map einv) (V.map einv) RL
    (fun i => (Q i).map einv) (Qα.map einv) (W₁.map einv) (W₂.map einv)
    (hP_mon.map einv) ?_ ?_ ?_ ?_ ?_
  · rw [Polynomial.natDegree_map_eq_of_injective eF.symm.injective P]
    omega
  · have h := congrArg (Polynomial.map einv) hUV
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_one] at h
    exact h
  · intro i
    have h := congrArg (Polynomial.map einv) (hQ i)
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_mul, heval_map, heinv_F i] at h
    exact h
  · have h := congrArg (Polynomial.map einv) hQα
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_mul,
      heval_map, heval_map] at h
    exact h
  · have h := congrArg (Polynomial.map einv) hW
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
      heval_map] at h
    exact h

private lemma bad_iff_isChart (D : ℕ) :
    (∃ F : Fin 2 → Plane ℂ,
      (∀ i, (F i).totalDegree ≤ D) ∧
        IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)) ∧
        ¬ ∃ G : Fin 2 → Plane ℂ,
            (fun i => bind₁ F (G i)) = X ∧ (fun i => bind₁ G (F i)) = X) ↔
    IsChart D ℂ := by
  classical
  constructor
  · rintro ⟨F, hdeg, hJ, hni⟩
    obtain ⟨a, b, hab, hFab⟩ := exists_collision_of_not_inv F hJ hni
    let v : Fin 2 → ℂ := fun i => b i - a i
    have hv_ne : v ≠ 0 := fun h0 => hab (funext fun i => (sub_eq_zero.mp (congrFun h0 i)).symm)
    let w : Fin 2 → ℂ := if v 0 = 0 then ![1, 0] else ![0, 1]
    have hdet : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := by
          intro h1; apply hv_ne; funext i; fin_cases i <;> [exact h0; exact h1]
        simp [w, h0, h1]
      · simp [w, h0]
    let φ : Fin 2 → Plane ℂ := fun i => C (a i) + C (v i) * X 0 + C (w i) * X 1
    let H : Fin 2 → Plane ℂ := fun i => bind₁ φ (F i)
    have hφ_deg : ∀ i : Fin 2, (φ i).totalDegree ≤ 1 := by
      intro i
      apply (totalDegree_add _ _).trans
      refine max_le ?_ ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]))
      apply (totalDegree_add _ _).trans
      exact max_le (by simp) ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]))
    have hH_deg : ∀ i : Fin 2, (H i).totalDegree ≤ D := by
      intro i
      refine le_trans ?_ (hdeg i)
      dsimp only [H]
      conv_lhs => rw [(F i).as_sum, map_sum]
      apply totalDegree_finsetSum_le
      intro s hs
      have hds := le_totalDegree hs
      rw [sum_two] at hds
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp only [map_mul, map_pow, bind₁_C_right, bind₁_X_right]
      calc (C ((F i).coeff s) * (φ 0 ^ s 0 * φ 1 ^ s 1)).totalDegree
          ≤ (C ((F i).coeff s)).totalDegree + (φ 0 ^ s 0 * φ 1 ^ s 1).totalDegree :=
            totalDegree_mul _ _
        _ ≤ 0 + ((φ 0 ^ s 0).totalDegree + (φ 1 ^ s 1).totalDegree) := by
            rw [totalDegree_C]; exact Nat.add_le_add_left (totalDegree_mul _ _) _
        _ ≤ s 0 * (φ 0).totalDegree + s 1 * (φ 1).totalDegree := by
            rw [zero_add]; exact Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)
        _ ≤ s 0 * 1 + s 1 * 1 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (hφ_deg 0)) (Nat.mul_le_mul_left _ (hφ_deg 1))
        _ ≤ (F i).totalDegree := by omega
    have hφ_pd0 : ∀ i : Fin 2, pderiv 0 (φ i) = C (v i) := by
      intro i; simp [φ, pderiv_X]
    have hφ_pd1 : ∀ i : Fin 2, pderiv 1 (φ i) = C (w i) := by
      intro i; simp [φ, pderiv_X]
    have hH_J : IsUnit (pderiv 0 (H 0) * pderiv 1 (H 1) - pderiv 1 (H 0) * pderiv 0 (H 1)) := by
      have hch : pderiv 0 (H 0) * pderiv 1 (H 1) - pderiv 1 (H 0) * pderiv 0 (H 1) =
          C (v 0 * w 1 - v 1 * w 0) *
            bind₁ φ (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)) := by
        dsimp only [H]
        simp only [gi_chain, hφ_pd0, hφ_pd1, map_sub, map_mul]
        ring
      rw [hch]
      exact ((isUnit_iff_ne_zero.mpr hdet).map C).mul (hJ.map (bind₁ φ))
    have hH_ev : ∀ i : Fin 2, eval (![1, 0] : Fin 2 → ℂ) (H i) = eval (0 : Fin 2 → ℂ) (H i) := by
      intro i
      change aeval (![1, 0] : Fin 2 → ℂ) (bind₁ φ (F i)) = aeval (0 : Fin 2 → ℂ) (bind₁ φ (F i))
      rw [aeval_bind₁, aeval_bind₁]
      have h1 : (fun j => aeval (![1, 0] : Fin 2 → ℂ) (φ j)) = b := by
        funext j; simp [φ, v]
      have h0 : (fun j => aeval (0 : Fin 2 → ℂ) (φ j)) = a := by
        funext j; simp [φ]
      rw [h1, h0]
      exact (congrFun hFab i).symm
    obtain ⟨N, hN_deg, ⟨hN0, hNgrad⟩, hNjac, hNev⟩ :=
      GoldbachCollision.normalized_collision D H hH_deg hH_J hH_ev
    exact ⟨N, fun i => ⟨hN_deg i, hN0 i, congrFun hNev i⟩, hNgrad, hNjac⟩
  · rintro ⟨F, hF, _hgrad, hjac⟩
    have hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)) := by
      change IsUnit (jac (F 0) (F 1))
      rw [hjac]
      exact isUnit_one
    refine ⟨F, fun i => (hF i).1, hJ, ?_⟩
    rintro ⟨G, hFG, _⟩
    have h0 := congrArg (fun p => aeval (0 : Fin 2 → ℂ) p) (congrFun hFG 0)
    have h1 := congrArg (fun p => aeval (![1, 0] : Fin 2 → ℂ) p) (congrFun hFG 0)
    rw [aeval_bind₁, aeval_X] at h0 h1
    have hF0 : (fun j => aeval (0 : Fin 2 → ℂ) (F j)) = (fun j => aeval (![1, 0] : Fin 2 → ℂ) (F j)) := by
      funext j
      change eval (0 : Fin 2 → ℂ) (F j) = eval (![1, 0] : Fin 2 → ℂ) (F j)
      rw [eval_zero, (hF j).2.1, (hF j).2.2]
    rw [hF0] at h0
    have h01 : (0 : ℂ) = 1 := by simpa using h0.symm.trans h1
    exact zero_ne_one h01

end Conjectures.PlanarJacobian.RedFixedDegreePrimeReductionsAux

open Conjectures.PlanarJacobian.RedFixedDegreePrimeReductionsAux in
theorem Conjectures.PlanarJacobian.RedFixedDegreePrimeReductions : (by
  classical
  exact
    let k := ℂ
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    ∀ D : ℕ, 1 ≤ D →
    let bad := ∃ F : Fin 2 → A,
      (∀ i, (F i).totalDegree ≤ D) ∧ IsUnit (J (F 0) (F 1)) ∧ ¬ Inv F
    let chart := fun (K : Type) [CommRing K] =>
      ∃ G : Fin 2 → MvPolynomial (Fin 2) K,
        (∀ i, (G i).totalDegree ≤ D ∧ MvPolynomial.constantCoeff (G i) = 0 ∧
          MvPolynomial.eval (![1, 0] : Fin 2 → K) (G i) = 0) ∧
        (∀ i j, MvPolynomial.constantCoeff (MvPolynomial.pderiv j (G i)) =
          if i = j then 1 else 0) ∧
        MvPolynomial.pderiv 0 (G 0) * MvPolynomial.pderiv 1 (G 1) -
          MvPolynomial.pderiv 1 (G 0) * MvPolynomial.pderiv 0 (G 1) = 1
    (bad ↔ ∀ B : ℕ, ∃ q : ℕ, B < q ∧ q.Prime ∧ chart (ZMod q)) ∧
      (bad ↔ ∃ m B : ℕ, 0 < m ∧ ∀ (q : ℕ) [Fact q.Prime],
        B < q → chart (GaloisField q m))) := by
  classical
  dsimp only
  intro D hD
  have hbad_iff_chartC :
      (∃ F : Fin 2 → MvPolynomial (Fin 2) ℂ,
        (∀ i, (F i).totalDegree ≤ D) ∧
          IsUnit (MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
            MvPolynomial.pderiv 1 (F 0) * MvPolynomial.pderiv 0 (F 1)) ∧
          ¬ ∃ G : Fin 2 → MvPolynomial (Fin 2) ℂ,
              (fun i => MvPolynomial.bind₁ F (G i)) = MvPolynomial.X ∧
              (fun i => MvPolynomial.bind₁ G (F i)) = MvPolynomial.X) ↔
      IsChart D ℂ :=
    bad_iff_isChart D
  have hchart_eq : ∀ (K : Type) [CommRing K],
      (∃ G : Fin 2 → MvPolynomial (Fin 2) K,
        (∀ i, (G i).totalDegree ≤ D ∧ MvPolynomial.constantCoeff (G i) = 0 ∧
          MvPolynomial.eval (![1, 0] : Fin 2 → K) (G i) = 0) ∧
        (∀ i j, MvPolynomial.constantCoeff (MvPolynomial.pderiv j (G i)) =
          if i = j then 1 else 0) ∧
        MvPolynomial.pderiv 0 (G 0) * MvPolynomial.pderiv 1 (G 1) -
          MvPolynomial.pderiv 1 (G 0) * MvPolynomial.pderiv 0 (G 1) = 1) ↔
      IsChart D K := fun _ _ => Iff.rfl
  by_cases h1 : (1 : Rℚ D) ∈ Iℚ D
  · -- Case 1: 1 ∈ Iℚ D -> neither bad nor large-char charts exist!
    obtain ⟨N, hN_pos, hN_obs⟩ := exists_nat_obstruction_of_one_mem h1
    have hnot_bad : ¬ (∃ F : Fin 2 → MvPolynomial (Fin 2) ℂ,
        (∀ i, (F i).totalDegree ≤ D) ∧
          IsUnit (MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
            MvPolynomial.pderiv 1 (F 0) * MvPolynomial.pderiv 0 (F 1)) ∧
          ¬ ∃ G : Fin 2 → MvPolynomial (Fin 2) ℂ,
              (fun i => MvPolynomial.bind₁ F (G i)) = MvPolynomial.X ∧
              (fun i => MvPolynomial.bind₁ G (F i)) = MvPolynomial.X) := by
      rw [hbad_iff_chartC, chart_iff_hom_vanishes hD ℂ]
      rintro ⟨φ, hφ⟩
      have h0 : (N : ℂ) = 0 := hN_obs ℂ φ hφ
      exact Nat.cast_ne_zero.mpr hN_pos.ne' h0
    have hno_char : ∀ (q : ℕ) (K : Type) [CommRing K] [Nontrivial K] [CharP K q],
        N < q → ¬ IsChart D K := by
      intro q K _ _ _ hNq hch
      rw [chart_iff_hom_vanishes hD K] at hch
      obtain ⟨φ, hφ⟩ := hch
      have h0 : (N : K) = 0 := hN_obs K φ hφ
      have hdvd : q ∣ N := (CharP.cast_eq_zero_iff K q N).mp h0
      have hle : q ≤ N := Nat.le_of_dvd hN_pos hdvd
      omega
    constructor
    · constructor
      · intro h; exact absurd h hnot_bad
      · intro h
        obtain ⟨q, hNq, hq_prime, hch⟩ := h N
        let _ : Fact q.Prime := ⟨hq_prime⟩
        exact absurd ((hchart_eq (ZMod q)).mp hch) (hno_char q (ZMod q) hNq)
    · constructor
      · intro h; exact absurd h hnot_bad
      · rintro ⟨m, B, _, h⟩
        obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max B N + 1)
        let _ : Fact q.Prime := ⟨hq_prime⟩
        have hBq : B < q := by omega
        have hNq : N < q := by omega
        exact absurd ((hchart_eq (GaloisField q m)).mp (h q hBq))
          (hno_char q (GaloisField q m) hNq)
  · -- Case 2: 1 ∉ Iℚ D -> bad, infinitely many ZMod q charts, and GaloisField q (d!) charts!
    obtain ⟨hchartC, M₀, f, hM₀_pos, hf_mon, hf_deg, hlift⟩ := number_field_reduction hD h1
    have hbad : ∃ F : Fin 2 → MvPolynomial (Fin 2) ℂ,
        (∀ i, (F i).totalDegree ≤ D) ∧
          IsUnit (MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
            MvPolynomial.pderiv 1 (F 0) * MvPolynomial.pderiv 0 (F 1)) ∧
          ¬ ∃ G : Fin 2 → MvPolynomial (Fin 2) ℂ,
              (fun i => MvPolynomial.bind₁ F (G i)) = MvPolynomial.X ∧
              (fun i => MvPolynomial.bind₁ G (F i)) = MvPolynomial.X :=
      hbad_iff_chartC.mpr hchartC
    constructor
    · constructor
      · intro _ B
        obtain ⟨q, hq_gt, hq_prime, n, hdvd⟩ := schur_exists_prime_root f hf_mon hf_deg (max B M₀)
        let _ : Fact q.Prime := ⟨hq_prime⟩
        have hBq : B < q := lt_of_le_of_lt (le_max_left B M₀) hq_gt
        have hM₀q : M₀ < q := lt_of_le_of_lt (le_max_right B M₀) hq_gt
        have hM₀_ne : (M₀ : ZMod q) ≠ 0 := by
          intro h0
          have hd : q ∣ M₀ := (CharP.cast_eq_zero_iff (ZMod q) q M₀).mp h0
          have hle := Nat.le_of_dvd hM₀_pos hd
          omega
        have hf_root : Polynomial.eval₂ (Int.castRingHom (ZMod q)) (n : ZMod q) f = 0 := by
          have h1 : Polynomial.eval₂ (Int.castRingHom (ZMod q)) (n : ZMod q) f =
              ((f.eval n : ℤ) : ZMod q) := by
            rw [← Polynomial.eval_map]
            simp
          rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact hdvd
        exact ⟨q, hBq, hq_prime, (hchart_eq (ZMod q)).mpr (hlift (ZMod q) (n : ZMod q) hM₀_ne hf_root)⟩
      · intro _; exact hbad
    · constructor
      · intro _
        refine ⟨f.natDegree.factorial, M₀, Nat.factorial_pos _, fun q hq_fact hM₀q => ?_⟩
        have hM₀_ne : (M₀ : GaloisField q f.natDegree.factorial) ≠ 0 := by
          intro h0
          have hd : q ∣ M₀ := (CharP.cast_eq_zero_iff (GaloisField q f.natDegree.factorial) q M₀).mp h0
          have hle := Nat.le_of_dvd hM₀_pos hd
          omega
        obtain ⟨θ, hθ⟩ := galoisField_has_root_of_monic f hf_mon hf_deg q
        exact (hchart_eq (GaloisField q f.natDegree.factorial)).mpr
          (hlift (GaloisField q f.natDegree.factorial) θ hM₀_ne hθ)
      · intro _; exact hbad
