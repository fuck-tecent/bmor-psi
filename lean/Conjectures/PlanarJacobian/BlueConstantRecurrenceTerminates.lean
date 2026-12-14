import Mathlib

noncomputable section
namespace RecJac
open MvPolynomial

abbrev A (k : Type*) [CommRing k] := MvPolynomial (Fin 2) k
def J {k : Type*} [CommRing k] (P Q : A k) :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

end RecJac
end

namespace RecJac
open MvPolynomial Finset

variable {k : Type*} [Field k]

private noncomputable def ham (P : A k) : Derivation k (A k) (A k) :=
  pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0

-- The iterated product rule, in the form of Mathlib's
-- LieDerivation.iterate_apply_lie, with ordinary multiplication.
private theorem higher (d : Derivation k (A k) (A k)) (x y : A k) (n : ℕ) :
    d^[n] (x*y) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • (d^[ij.1] x * d^[ij.2] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl (a b : A k) : d (a*b) = a*d b + d a*b := by
      rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => d^[i] x * d^[j] y) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, hl, smul_add,
      sum_add_distrib, add_right_inj]
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

private theorem prime_product (p : ℕ) [CharP k p] (hp : p.Prime)
    (d : Derivation k (A k) (A k)) (x y : A k) :
    d^[p] (x*y) = x*d^[p] y + d^[p] x*y := by
  rw [higher, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.choose i • (d^[i] x * d^[j] y)) p, sum_range_succ]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · simp
  · intro i hi hne
    have hc : (p.choose i : A k) = 0 :=
      (CharP.cast_eq_zero_iff _ p _).mpr (hp.dvd_choose_self hne (mem_range.mp hi))
    rw [nsmul_eq_mul, hc, zero_mul]

private theorem prime_chain (p : ℕ) [CharP k p] (hp : p.Prime)
    (d : Derivation k (A k) (A k)) (R : A k) :
    d^[p] R = d^[p] (X 0) * pderiv 0 R + d^[p] (X 1) * pderiv 1 R := by
  have hz : ∀ a : k, d^[p] (C a) = 0 := by
    intro a
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [hn, Function.iterate_succ_apply, show d (C a) = 0 from d.map_algebraMap a,
      Function.iterate_fixed (map_zero d)]
  have ha : ∀ n : ℕ, ∀ x y : A k, d^[n] (x+y) = d^[n] x + d^[n] y := by
    intro n x y
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
  induction R using MvPolynomial.induction_on with
  | C c => simp [hz]
  | add a b h₁ h₂ => rw [ha, h₁, h₂, map_add, map_add]; ring
  | mul_X a i h =>
    rw [prime_product p hp, h]
    fin_cases i <;> simp [pderiv_X] <;> ring

private theorem nil (p : ℕ) [CharP k p] (hp : p.Prime) (P Q H : A k)
    (hu : IsUnit (J P Q)) : (ham P)^[p] H = 0 := by
  let d := ham P
  have hP : d^[p] P = 0 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have h : d P = 0 := by change J P P = 0; unfold J; ring
    rw [hn, Function.iterate_succ_apply, h, Function.iterate_fixed (map_zero d)]
  have hQ : d^[p] Q = 0 := by
    obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have h : d Q = C c := hc
    obtain ⟨n, hn⟩ : ∃ n, p = n + 2 := ⟨p-2, by have := hp.two_le; omega⟩
    rw [hn, Function.iterate_succ_apply, h, Function.iterate_succ_apply,
      show d (C c) = 0 from d.map_algebraMap c, Function.iterate_fixed (map_zero d)]
  rw [prime_chain p hp] at hP hQ ⊢
  have h0 : d^[p] (X 0) = 0 := by
    suffices ht : J P Q * d^[p] (X 0) = 0 from (mul_eq_zero.mp ht).resolve_left hu.ne_zero
    unfold J
    linear_combination pderiv 1 Q * hP - pderiv 1 P * hQ
  have h1 : d^[p] (X 1) = 0 := by
    suffices ht : J P Q * d^[p] (X 1) = 0 from (mul_eq_zero.mp ht).resolve_left hu.ne_zero
    unfold J
    linear_combination pderiv 0 P * hQ - pderiv 0 Q * hP
  change d^[p] (X 0) * pderiv 0 H + d^[p] (X 1) * pderiv 1 H = 0
  rw [h0, h1, zero_mul, zero_mul, add_zero]

private theorem propagate (d : Derivation k (A k) (A k)) (H : A k)
    (r : ℕ) (a : Fin (r+1) → A k) (hd : ∀ i, d (a i) = 0)
    (he : (∑ i : Fin (r+1), a i * (d^[i.val]) H) = 0) (n : ℕ) :
    (∑ i : Fin (r+1), a i * (d^[n+i.val]) H) = 0 := by
  induction n with
  | zero => simpa only [zero_add] using he
  | succ n ih =>
    have hh := congrArg d ih
    rw [map_sum, map_zero] at hh
    refine Eq.trans (sum_congr rfl ?_) hh
    intro i _
    rw [d.leibniz, hd, smul_zero, add_zero, smul_eq_mul,
      Nat.succ_add, Function.iterate_succ_apply']

-- If a derivative with index at least r survived, shift the recurrence
-- until the first nonzero coefficient meets the last surviving derivative.
theorem reduced {k : Type*} [Field k] (p : ℕ) [CharP k p] (hp : p.Prime)
    (P Q H : A k) (hu : IsUnit (J P Q)) (r : ℕ) (a : Fin (r+1) → A k)
    (ha : a (Fin.last r) ≠ 0) (hd : ∀ i, J P (a i) = 0)
    (he : (∑ i : Fin (r+1), a i * ((J P)^[i.val]) H) = 0) :
    ((J P)^[r]) H = 0 := by
  classical
  let d := ham P
  have tail (n : ℕ) (hn : p ≤ n) : d^[n] H = 0 := by
    rw [← Nat.sub_add_cancel hn, Function.iterate_add_apply,
      show d^[p] H = 0 from nil p hp P Q H hu, Function.iterate_fixed (map_zero d)]
  change d^[r] H = 0
  by_contra hr
  let S := (range p).filter fun n => d^[n] H ≠ 0
  have hrs : r ∈ S := mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge (fun h => hr (tail r h))), hr⟩
  let m := S.max' ⟨r, hrs⟩
  have hrm : r ≤ m := le_max' S r hrs
  have hm : d^[m] H ≠ 0 := (mem_filter.mp (S.max'_mem ⟨r, hrs⟩)).2
  have above (n : ℕ) (hn : m < n) : d^[n] H = 0 := by
    by_cases h : p ≤ n
    · exact tail n h
    by_contra he'
    have hs : n ∈ S := mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge h), he'⟩
    exact hn.not_ge (le_max' S n hs)
  let T := univ.filter fun i => a i ≠ 0
  have ht : T.Nonempty := ⟨Fin.last r, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  let j := T.min' ht
  have hj : a j ≠ 0 := (mem_filter.mp (T.min'_mem ht)).2
  have eq := propagate d H r a hd he (m - j.val)
  rw [sum_eq_single_of_mem j (mem_univ j), Nat.sub_add_cancel (show j.val ≤ m by omega)] at eq
  · exact mul_ne_zero hj hm eq
  · intro i _ hne
    by_cases hz : a i = 0
    · rw [hz, zero_mul]
    have hi : j ≤ i := min'_le T i (mem_filter.mpr ⟨mem_univ _, hz⟩)
    have hji : j.val < i.val := Fin.lt_def.mp (lt_of_le_of_ne hi (Ne.symm hne))
    rw [above _ (by omega), mul_zero]

end RecJac
noncomputable section
namespace RecJac
open MvPolynomial

-- A residue field of a finitely generated integer algebra has positive
-- characteristic. Only this part of the specialization is needed here.
private lemma positive_char (K : Type*) [Field K] [Algebra.FiniteType ℤ K] : ∃ p : ℕ, p.Prime ∧ CharP K p := by
  have : IsJacobsonRing ℤ := by
    refine isJacobsonRing_iff_prime_eq.mpr ?_
    intro P hP
    by_cases h : P = ⊥
    · subst P
      apply le_bot_iff.mp
      intro x hx
      rw [Ideal.jacobson_bot] at hx
      have hu := Int.isUnit_iff.mp ((Ring.mem_jacobson_iff (R := ℤ) (x := x)).mp hx 3)
      rw [Ideal.mem_bot]
      omega
    · have := hP.isMaximal h
      exact Ideal.jacobson_eq_self_of_isMaximal
  have : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  obtain ⟨q,hq⟩ := CharP.exists K
  have h : q.Prime := (CharP.char_is_prime_or_zero K q).resolve_right (by
    rintro rfl
    have : CharZero K := CharP.charP_to_charZero K
    exact Ideal.IsMaximal.ne_bot_of_isIntegral_int (⊥ : Ideal K) rfl)
  exact ⟨q,h,hq⟩

private theorem jac_map {k l : Type*} [CommRing k] [CommRing l]
    (f : k →+* l) (P Q : A k) : map f (J P Q) = J (map f P) (map f Q) := by
  simp only [J, pderiv_map, map_sub, map_mul]

private theorem iter_map {k l : Type*} [CommRing k] [CommRing l]
    (f : k →+* l) (P H : A k) (n : ℕ) :
    map f ((J P)^[n] H) = (J (map f P))^[n] (map f H) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', jac_map, ih, Function.iterate_succ_apply']

private theorem nonzero_eval {k : Type*} [Field k] [CharZero k]
    (P Q : A k) (hu : IsUnit (J P Q)) (f : Polynomial k) (hf : f ≠ 0) :
    Polynomial.aeval P f ≠ 0 := by
  induction f using (measure (fun g : Polynomial k => g.natDegree)).wf.induction with
  | h f ih =>
    intro hz
    by_cases h : f.natDegree = 0
    · have he := Polynomial.eq_C_of_natDegree_eq_zero h
      rw [he, Polynomial.aeval_C] at hz
      have h0 : f.coeff 0 = 0 := by simpa using congrArg MvPolynomial.constantCoeff hz
      exact hf (by rw [he,h0,map_zero])
    have hn := ih _ (Polynomial.natDegree_derivative_lt h) (mt Polynomial.derivative_eq_zero.mp h)
    have hd (i : Fin 2) : pderiv i P = 0 := by
      have he := congrArg (pderiv i) hz
      rw [Derivation.comp_aeval_eq,smul_eq_mul,map_zero] at he
      exact (mul_eq_zero.mp he).resolve_left hn
    exact hu.ne_zero (by simp [J, hd])

private theorem keep {R : Type*} [CommRing R] [Nontrivial R] [Algebra.FiniteType ℤ R]
    (P Q H W : A R) (hW : J P Q * W = 1) (r : ℕ) (a : Fin (r+1) → A R)
    (hd : ∀ i, J P (a i) = 0) (he : (∑ i : Fin (r+1), a i * (J P)^[i.val] H) = 0)
    (m : Fin 2 →₀ ℕ) (hm : IsUnit ((a (Fin.last r) * (J P)^[r] H).coeff m)) :
    False := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let K := R ⧸ I
  let : Field K := Ideal.Quotient.field I
  have hK : Algebra.FiniteType ℤ K := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ ℤ I) Ideal.Quotient.mk_surjective
  obtain ⟨p,hp,hp'⟩ := @positive_char K _ hK
  let v : R →+* K := Ideal.Quotient.mk I
  have hu : IsUnit (J (map v P) (map v Q)) :=
    isUnit_iff_exists_inv.mpr ⟨map v W, by rw [← jac_map,← map_mul,hW,map_one]⟩
  have hn : map v (a (Fin.last r)) * (J (map v P))^[r] (map v H) ≠ 0 := by
    rw [← iter_map, ← map_mul]
    intro h
    apply (hm.map v).ne_zero
    rw [← coeff_map,h]
    simp
  have hr := reduced p hp (map v P) (map v Q) (map v H) hu r
    (fun i => map v (a i)) (left_ne_zero_of_mul hn)
    (fun i => by rw [← jac_map, hd, map_zero])
    (by simpa only [map_sum,map_mul,iter_map,map_zero] using congrArg (map v) he)
  exact (right_ne_zero_of_mul hn) hr

private theorem specialize {k : Type*} [Field k] (P Q H : A k) (hu : IsUnit (J P Q))
    (r : ℕ) (a : Fin (r+1) → A k) (ha : a (Fin.last r) ≠ 0) (hd : ∀ i, J P (a i) = 0)
    (he : (∑ i : Fin (r+1), a i * (J P)^[i.val] H) = 0) : (J P)^[r] H = 0 := by
  classical
  by_contra hn
  obtain ⟨W,hW⟩ := isUnit_iff_exists_inv.mp hu
  let B := a (Fin.last r) * (J P)^[r] H
  have hB : B ≠ 0 := mul_ne_zero ha hn
  obtain ⟨m,hm⟩ : ∃ m, B.coeff m ≠ 0 := by
    by_contra! h
    exact hB (by ext m; simp [h])
  let s := insert (B.coeff m)⁻¹ (P.coeffs ∪ Q.coeffs ∪ H.coeffs ∪ W.coeffs ∪
    Finset.univ.biUnion (fun i => (a i).coeffs))
  let R := Algebra.adjoin ℤ (s : Set k)
  let u : R →+* k := R.val.toRingHom
  have hi : Function.Injective u := fun _ _ h => Subtype.ext h
  have lift (z : k) (hz : z ∈ s) : z ∈ Set.range u := ⟨⟨z, Algebra.subset_adjoin hz⟩,rfl⟩
  have liftP (U : A k) (h : ∀ z ∈ U.coeffs, z ∈ s) : ∃ V : A R, map u V = U := by
    apply mem_range_map_iff_coeffs_subset.mpr
    exact fun z hz => lift z (h z hz)
  obtain ⟨P',hP⟩ := liftP P (fun z hz => by simp [s,hz])
  obtain ⟨Q',hQ⟩ := liftP Q (fun z hz => by simp [s,hz])
  obtain ⟨H',hH⟩ := liftP H (fun z hz => by simp [s,hz])
  obtain ⟨W',hW'⟩ := liftP W (fun z hz => by simp [s,hz])
  choose b hb using fun i => liftP (a i) (fun z hz => Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩)))
  have : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  apply keep P' Q' H' W' _ r b _ _ m
  · obtain ⟨c,hc⟩ := lift _ (Finset.mem_insert_self _ _)
    refine isUnit_iff_exists_inv.mpr ⟨c, hi ?_⟩
    rw [map_mul,← coeff_map,map_mul,iter_map,hb,hP,hH,hc,map_one]
    exact mul_inv_cancel₀ hm
  · apply MvPolynomial.map_injective u hi
    rw [map_mul,jac_map,hP,hQ,hW',hW,map_one]
  · intro i
    apply MvPolynomial.map_injective u hi
    rw [jac_map,hP,hb,hd,map_zero]
  · apply MvPolynomial.map_injective u hi
    simp only [map_sum,map_mul,iter_map,hb,hP,hH,map_zero]
    exact he

end RecJac
end



theorem Conjectures.PlanarJacobian.BlueConstantRecurrenceTerminates : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ P Q : A, IsUnit (J P Q) →
    let D : A → A := J P
    ∀ (H : A) (r : ℕ) (a : Fin (r+1) → Polynomial k),
      a (Fin.last r) ≠ 0 →
      (∑ i : Fin (r+1), Polynomial.aeval P (a i) * (D^[i.val]) H) = 0 →
      (D^[r]) H = 0) := by
  classical
  intro k _ _ A J P Q hu D H r a ha he
  apply RecJac.specialize P Q H hu r (fun i => Polynomial.aeval P (a i))
    (RecJac.nonzero_eval P Q hu _ ha) _ he
  intro i
  simp only [RecJac.J, Derivation.comp_aeval_eq, smul_eq_mul]
  ring
