import Mathlib
import Conjectures.PlanarJacobian.HamiltonianCoordinateIterateTest

namespace OneCoord
open MvPolynomial HCIKernel

-- Adapted from the two-slice argument of @top-ace in
-- HamiltonianCoordinateIterateTest (019f8c216), with the underlying
-- slice argument of @zhupengshao-star in GaloisCase (c3b1eb12a).
-- Retain membership in the image for the first coordinate alone.
private theorem gsl_mem_of_iterate_zero {k A : Type*} [Field k] [CharZero k] [CommRing A]
    [Algebra k A] (D : Derivation k A A) (t : A) (ht : D t = 1)
    (S : Subalgebra k A) (htS : t ∈ S) (hker : ∀ a : A, D a = 0 → a ∈ S)
    {n : ℕ} {z : A} (hz : D^[n] z = 0) : z ∈ S := by
  have hsm (r : k) (n : ℕ) (x : A) : D^[n] (r • x) = r • D^[n] x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, D.map_smul, ih, Function.iterate_succ_apply]
  have hp (n : ℕ) : D^[n] (t ^ n) = (n.factorial : k) • (1 : A) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, D.leibniz_pow, ht]
      simp only [Nat.add_one_sub_one, smul_eq_mul, mul_one, nsmul_eq_mul]
      rw [show ((n.succ : ℕ) : A) * t^n = ((n.succ : ℕ) : k) • t^n by
        simp [Algebra.smul_def], hsm, ih, smul_smul, Nat.factorial_succ, Nat.cast_mul]
  have hm (c : A) (hc : D c = 0) (n : ℕ) (x : A) :
      D^[n] (c * x) = c * D^[n] x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, D.leibniz, hc, smul_zero, add_zero,
        smul_eq_mul, ih, Function.iterate_succ_apply]
  have hs (n : ℕ) (x y : A) : D^[n] (x - y) = D^[n] x - D^[n] y := by
    induction n generalizing x y with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, map_sub, ih,
        Function.iterate_succ_apply, Function.iterate_succ_apply]
  induction n generalizing z with
  | zero =>
    change z = 0 at hz
    exact hz ▸ S.zero_mem
  | succ n ih =>
    let c := D^[n] z
    have hc : D c = 0 := by simpa only [Function.iterate_succ_apply'] using hz
    let y := (n.factorial : k)⁻¹ • (c * t^n)
    have hy : y ∈ S := S.smul_mem (S.mul_mem (hker c hc) (S.pow_mem htS n)) _
    have hfact : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hdy : D^[n] y = c := by
      dsimp only [y]
      rw [hsm, hm c hc, hp]
      rw [mul_smul_comm, smul_smul, inv_mul_cancel₀ hfact, one_smul, mul_one]
    have hzy : D^[n] (z-y) = 0 := by rw [hs, hdy]; exact sub_self _
    simpa only [sub_add_cancel] using S.add_mem (ih hzy) hy

private noncomputable def w2_deriv_restrict {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (T : Subalgebra k A) (hT : ∀ x ∈ T, D x ∈ T) :
    Derivation k T T where
  toFun x := ⟨D x, hT _ x.2⟩
  map_add' x y := Subtype.ext (map_add D x.val y.val)
  map_smul' r x := Subtype.ext (D.map_smul r x.val)
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' x y := Subtype.ext (D.leibniz x.val y.val)

private theorem double_slice {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    (R : Subalgebra k A) (D E : Derivation k A A) (hc : Function.Commute D E)
    (s t : A) (hs : s ∈ R) (ht : t ∈ R)
    (hDs : D s = 1) (hDt : D t = 0) (hEt : E t = 1)
    (hker : ∀ x, D x = 0 → E x = 0 → x ∈ R)
    (hE : ∀ x, D x = 0 → ∃ n : ℕ, E^[n] x = 0)
    {x : A} {n : ℕ} (hn : D^[n] x = 0) : x ∈ R := by
  let T : Subalgebra k A := {
    __ := D.toLinearMap.ker.toAddSubmonoid
    mul_mem' := by
      intro x y hx hy
      change D x = 0 at hx
      change D y = 0 at hy
      change D (x * y) = 0
      rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
    algebraMap_mem' := fun c => D.map_algebraMap c
  }
  have stable (x : A) (hx : x ∈ T) : E x ∈ T := by
    change D (E x) = 0
    rw [hc.eq, show D x = 0 from hx, map_zero]
  let d := w2_deriv_restrict E T stable
  have hiter (n : ℕ) (x : T) : ((d^[n] x : T) : A) = E^[n] (x : A) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl
  have hT (x : A) (hx : D x = 0) : x ∈ R := by
    let z : T := ⟨x,hx⟩
    let u : T := ⟨t,hDt⟩
    let R' := R.comap T.val
    obtain ⟨n,hn⟩ := hE x hx
    have hz : d^[n] z = 0 := Subtype.ext ((hiter n z).trans hn)
    exact gsl_mem_of_iterate_zero d u (Subtype.ext hEt) R' ht
      (fun a ha => hker a a.2 (congrArg Subtype.val ha)) hz
  exact gsl_mem_of_iterate_zero D s hDs R hs hT hn

theorem in_image {k : Type*} [Field k] [CharZero k] (P Q : A k)
    (h : IsUnit (jac P Q)) (hx : ∃ r : ℕ, (jac P)^[r] (X 0) = 0) :
    X 0 ∈ (bind₁ ![P,Q]).range := by
  obtain ⟨hEP, _, hDP, hDQ⟩ := d_values P Q h
  obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp h.unit⁻¹.isUnit
  have hs (x : A k) : d₁ P Q h x = c • jac P x := by
    rw [d₁_apply, hc, Algebra.smul_def]
    rfl
  obtain ⟨r, hr⟩ := hx
  have hn : (d₁ P Q h)^[r] (X 0) = 0 := by
    rw [HCIReverse.iterate_rescale _ _ c hs, hr, smul_zero]
  let R := (bind₁ ![P,Q]).range
  have hP : P ∈ R := ⟨X 0, by simp⟩
  have hQ : Q ∈ R := ⟨X 1, by simp⟩
  apply double_slice R (d₁ P Q h) (d₀ P Q h) (commute_d P Q h).symm
    Q P hQ hP hDQ hDP hEP _ (kernel_nil P Q h) hn
  intro x hx hy
  rw [const_of_d P Q h x hy hx]
  exact R.algebraMap_mem _

end OneCoord


namespace OneCoord
open MvPolynomial HCIKernel

-- In characteristic zero the kernel of a derivative derivative is closed
-- under taking nonzero factors, by additivity of the degree in that variable.
private lemma kernel_factor {k : Type*} [Field k] [CharZero k] {d p : A k}
    (h0 : d ≠ 0) (hd : pderiv 1 d = 0) (hp : p ∣ d) : pderiv 1 p = 0 := by
  have hdeg : degreeOf 1 d ≤ 0 := by
    apply degreeOf_le_iff.mpr
    intro m hm
    by_contra! h
    have he := coeff_pderiv (i := 1) d (m - Finsupp.single 1 1)
    rw [hd, Finsupp.sub_add_single_one_cancel h.ne'] at he
    change (0 : k) = _ at he
    have hn : (((m - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 : ℕ) : k) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact mul_ne_zero (mem_support_iff.mp hm) hn he.symm
  obtain ⟨q, rfl⟩ := hp
  rw [degreeOf_mul_eq (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)] at hdeg
  by_contra hn
  obtain ⟨e, he⟩ := support_nonempty.mpr hn
  rw [mem_support_iff, coeff_pderiv] at he
  have hb := monomial_le_degreeOf (1 : Fin 2) (mem_support_iff.mpr (left_ne_zero_of_mul he))
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hb
  omega

theorem deriv_factor {k : Type*} [Field k] [CharZero k] {a d : A k}
    (ha : a ≠ 0) (hd : d ∣ a) (he : pderiv 1 a = 0) : pderiv 1 d = 0 :=
  kernel_factor ha he hd

-- Reduce the degree of a nonzero polynomial relation modulo the prime
-- until its derivative is a nonzero class.
private lemma prime_dvd_partial {k : Type*} [Field k] [CharZero k] {p : A k}
    (hp : Prime p) (hd : pderiv 1 p = 0) (a : A k)
    (f : Polynomial k) (hf : f ≠ 0) (hpf : p ∣ Polynomial.aeval a f) :
    p ∣ pderiv 1 a := by
  induction f using (measure (fun f : Polynomial k => f.natDegree)).wf.induction with
  | h f ih =>
    have hn : f.natDegree ≠ 0 := by
      intro h
      have he := Polynomial.eq_C_of_natDegree_eq_zero h
      have hc : f.coeff 0 ≠ 0 := by
        intro hz
        apply hf
        rw [he, hz, map_zero]
      rw [he, Polynomial.aeval_C] at hpf
      exact hp.not_isUnit (isUnit_of_dvd_unit hpf ((isUnit_iff_ne_zero.mpr hc).map _))
    have hdv : p ∣ pderiv 1 (Polynomial.aeval a f) := by
      obtain ⟨r, hr⟩ := hpf
      rw [hr, Derivation.leibniz, hd, smul_zero, add_zero, smul_eq_mul]
      exact dvd_mul_right _ _
    rw [Derivation.comp_aeval_eq, smul_eq_mul] at hdv
    rcases hp.dvd_or_dvd hdv with hs | hs
    · exact ih _ (Polynomial.natDegree_derivative_lt hn)
        (mt Polynomial.derivative_eq_zero.mp hn) hs
    · exact hs

theorem no_factor {k : Type*} [Field k] [CharZero k] (P Q : A k)
    (h : IsUnit (jac P Q)) (d : A k) (h0 : d ≠ 0) (hd : pderiv 1 d = 0)
    (he : ∀ i : Fin 2, ∃ f : Polynomial k, f ≠ 0 ∧ d ∣ Polynomial.aeval (![P,Q] i) f) :
    IsUnit d := by
  classical
  by_contra hnu
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hnu h0
  have hzero := kernel_factor h0 hd hpd
  have hb (i : Fin 2) : p ∣ pderiv 1 (![P,Q] i) := by
    obtain ⟨f, hf, hf'⟩ := he i
    exact prime_dvd_partial hp.prime hzero _ f hf (hpd.trans hf')
  apply hp.not_isUnit
  exact isUnit_of_dvd_unit
    (dvd_sub (dvd_mul_of_dvd_right (hb 1) _) (dvd_mul_of_dvd_left (hb 0) _)) h

end OneCoord


namespace OneCoord
open MvPolynomial HCIKernel

-- Degree descent, coefficient extraction and chain rule adapted under Apache-2.0
-- from @top-ace, HamiltonianCoordinateIterateTest (019f8c216), with the
-- derivation argument of @zhupengshao-star in GaloisCase (c3b1eb12a).
private theorem lc_drop {k : Type*} [Field k] {p : A k} {i : Fin 2} (hn : pderiv i p ≠ 0) :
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

private theorem lc_chain {k : Type*} [Field k] (F : Fin 2 → A k) (p : A k) (i : Fin 2) :
    pderiv i (bind₁ F p) =
      pderiv i (F 0) * bind₁ F (pderiv 0 p) +
      pderiv i (F 1) * bind₁ F (pderiv 1 p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp => fin_cases j <;> simp [hp] <;> ring

private theorem lc_kernel {k : Type*} [Field k] [CharZero k] (S : Subalgebra k (A k))
    (hx : X 0 ∈ S) (p : A k) (hp : pderiv 1 p = 0) : p ∈ S := by
  classical
  rw [p.as_sum]
  apply S.sum_mem
  intro s hs
  have hz : s 1 = 0 := by
    by_contra hn
    have hc := coeff_pderiv (i := (1 : Fin 2)) p (s - Finsupp.single 1 1)
    rw [hp, Finsupp.sub_add_single_one_cancel hn] at hc
    change (0 : k) = _ at hc
    have aux (t : ℕ) : (t : k) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
    exact mem_support_iff.mp hs ((mul_eq_zero.mp hc.symm).resolve_right (aux _))
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, hz, pow_zero, mul_one]
  exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem hx _)

private theorem lc_linear {k : Type*} [Field k] [CharZero k] (S : Subalgebra k (A k))
    (hx : X 0 ∈ S) (hd : ∀ p ∈ S, pderiv 1 p ∈ S)
    (R : A k) (hR : R ∈ S) (h : pderiv 1 R ≠ 0) :
    ∃ a : A k, a ∈ S ∧ a ≠ 0 ∧ pderiv 1 a = 0 ∧ a * X 1 ∈ S := by
  by_cases hz : pderiv 1 (pderiv 1 R) = 0
  · refine ⟨pderiv 1 R, hd _ hR, h, hz, ?_⟩
    have hm := lc_kernel S hx (R - pderiv 1 R * X 1) (by simp [hz])
    simpa only [sub_sub_cancel] using S.sub_mem hR hm
  · exact lc_linear S hx hd (pderiv 1 R) (hd _ hR) hz
termination_by R.totalDegree
decreasing_by exact lc_drop h

theorem linear_y {k : Type*} [Field k] [CharZero k] (P Q : A k) (h : IsUnit (jac P Q))
    (hx : X 0 ∈ (bind₁ ![P,Q]).range) :
    ∃ a : A k, a ∈ (bind₁ ![P,Q]).range ∧ a ≠ 0 ∧ pderiv 1 a = 0 ∧
      a * X 1 ∈ (bind₁ ![P,Q]).range := by
  classical
  let f := bind₁ ![P,Q]
  let S := f.range
  obtain ⟨U, hU⟩ : ∃ U, f U = X 0 := hx
  have eqn (i : Fin 2) :
      pderiv i (X 0 : A k) = pderiv i P * f (pderiv 0 U) + pderiv i Q * f (pderiv 1 U) :=
    (congrArg (pderiv i) hU.symm).trans (lc_chain ![P,Q] U i)
  have h0 := eqn 0
  have h1 := eqn 1
  simp [pderiv_X] at h0 h1
  have hJ : jac P Q ∈ S := by
    obtain ⟨a, _, ha⟩ := isUnit_iff_eq_C_of_isReduced.mp h
    rw [ha]
    exact S.algebraMap_mem a
  have hp : pderiv 1 P ∈ S := by
    have e : pderiv 1 P = -(jac P Q * f (pderiv 1 U)) := by
      unfold jac
      linear_combination pderiv 1 P * h0 - pderiv 0 P * h1
    rw [e]
    exact S.neg_mem (S.mul_mem hJ ⟨_, rfl⟩)
  have hq : pderiv 1 Q ∈ S := by
    have e : pderiv 1 Q = jac P Q * f (pderiv 0 U) := by
      unfold jac
      linear_combination pderiv 1 Q * h0 - pderiv 0 Q * h1
    rw [e]
    exact S.mul_mem hJ ⟨_, rfl⟩
  have hd : ∀ p ∈ S, pderiv 1 p ∈ S := by
    rintro _ ⟨p, rfl⟩
    change pderiv 1 (bind₁ ![P,Q] p) ∈ S
    rw [lc_chain]
    exact S.add_mem (S.mul_mem hp ⟨_, rfl⟩) (S.mul_mem hq ⟨_, rfl⟩)
  by_cases ep : pderiv 1 P = 0
  · have eq : pderiv 1 Q ≠ 0 := fun e => h.ne_zero (by simp [jac, ep, e])
    exact lc_linear S ⟨U, hU⟩ hd Q ⟨X 1, bind₁_X_right _ _⟩ eq
  · exact lc_linear S ⟨U, hU⟩ hd P ⟨X 0, bind₁_X_right _ _⟩ ep

end OneCoord

namespace OneCoord

-- Elimination and Noetherian surjectivity adapted from @zhupengshao-star,
-- GaloisCase, c3b1eb12a, Apache-2.0. Elimination works over the original
-- field. The possible denominator here is killed by the second derivative.
section
open MvPolynomial Function

private theorem w2NoetherianInj {R : Type*} [CommRing R] [IsNoetherianRing R]
    (f : R →+* R) (hs : Surjective f) : Injective f := by
  let it : ℕ → R →+* R := Nat.rec (RingHom.id R) (fun _ g => f.comp g)
  have his (n : ℕ) : Surjective (it n) := by
    induction n with
    | zero => exact surjective_id
    | succ n h => exact hs.comp h
  let chain : ℕ →o Ideal R := ⟨fun n => RingHom.ker (it n), monotone_nat_of_le_succ (by
    intro n x hx
    change f (it n x) = 0
    rw [show it n x = 0 from hx, map_zero])⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) chain
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨y, hy⟩ := his n x
  have h1 : y ∈ chain (n+1) := by change f (it n y) = 0; rw [hy]; exact hx
  rw [← hn (n+1) (by omega)] at h1
  change x = 0
  rw [← hy]
  exact h1

private theorem w2GalSurj {k : Type*} [Field k] (F : Fin 2 → MvPolynomial (Fin 2) k)
    (hc : ∀ i, X i ∈ Algebra.adjoin k (Set.range F)) :
    ∃ G : Fin 2 → MvPolynomial (Fin 2) k,
      (fun i => bind₁ F (G i)) = X ∧ (fun i => bind₁ G (F i)) = X := by
  classical
  have hr : (bind₁ F).range = ⊤ := by
    rw [← aeval_eq_bind₁, aeval_range, eq_top_iff, ← adjoin_range_X]
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact hc i
  have hs : Surjective (bind₁ F) := fun x => show x ∈ (bind₁ F).range from (by rw [hr]; trivial)
  have hi := w2NoetherianInj (bind₁ F).toRingHom hs
  choose G hG using fun i : Fin 2 => hs (X i)
  refine ⟨G, funext hG, ?_⟩
  funext i
  apply hi
  change bind₁ F (bind₁ G (F i)) = bind₁ F (X i)
  rw [bind₁_bind₁, funext hG, bind₁_X_left, AlgHom.id_apply, bind₁_X_right]
end
section
open Polynomial IsLocalization
open scoped nonZeroDivisors

private theorem w2ElimPoly {R : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    (P Q : R[X]) (hp : P ≠ 0) (h : IsRelPrime P Q) :
    ∃ (a : R) (A B : R[X]), a ≠ 0 ∧ C a = A * P + B * Q := by
  classical
  let K := FractionRing R
  let f : R →+* K := algebraMap R K
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hP : P.map f ≠ 0 := by
    intro hh
    exact hp (Polynomial.map_injective _ hf (by simpa using hh))
  have hcp : IsCoprime (P.map f) (Q.map f) := by
    apply isRelPrime_iff_isCoprime.mp
    intro t htP htQ
    have ht : t ≠ 0 := ne_zero_of_dvd_ne_zero hP htP
    let D := integerNormalization R⁰ t
    obtain ⟨c, hc, he⟩ := integerNormalization_spec R⁰ t
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at he
    have hc' : IsUnit (C (f c)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (fun hh => nonZeroDivisors.ne_zero hc (hf (by simpa using hh))))
    have hh : (D.primPart.map f) ∣ t := by
      have e : D.map f = C (f c) * t := he
      apply hc'.dvd_mul_left.mp
      rw [← e]
      obtain ⟨w, hw⟩ := D.primPart_dvd
      exact ⟨w.map f, by simpa only [Polynomial.map_mul] using congrArg (Polynomial.map f) hw⟩
    exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart ht
      (h (D.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (hh.trans htP))
         (D.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (hh.trans htQ)))
  obtain ⟨a,b,hab⟩ := hcp
  obtain ⟨u, hu, e1⟩ := integerNormalization_spec R⁰ a
  obtain ⟨v, hv, e2⟩ := integerNormalization_spec R⁰ b
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at e1 e2
  refine ⟨u*v, C v * integerNormalization R⁰ a, C u * integerNormalization R⁰ b,
    mul_ne_zero (nonZeroDivisors.ne_zero hu) (nonZeroDivisors.ne_zero hv), ?_⟩
  apply Polynomial.map_injective f hf
  simp only [Polynomial.map_C, Polynomial.map_add, Polynomial.map_mul]
  rw [e1, e2, map_mul, map_mul]
  linear_combination -(C (f u) * C (f v)) * hab

private theorem w2GalElim {k : Type*} [Field k] (P Q : MvPolynomial (Fin 2) k)
    (hp : P ≠ 0) (h : IsRelPrime P Q) (i : Fin 2) :
    ∃ (p : k[X]) (A B : MvPolynomial (Fin 2) k),
      p ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i) p = A*P+B*Q := by
  classical
  let R := MvPolynomial (Fin 1) k
  let E := (MvPolynomial.renameEquiv k (Equiv.swap i 1)).trans (MvPolynomial.finSuccEquiv k 1)
  let T := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  let := Classical.arbitrary (NormalizedGCDMonoid R)
  have hE : IsRelPrime (E P) (E Q) := by
    apply IsRelPrime.of_map E.symm
    simpa using h
  obtain ⟨c,a,b,hc,he⟩ := w2ElimPoly (E P) (E Q) (fun hz => hp (E.injective (by simpa using hz))) hE
  refine ⟨T c,E.symm a,E.symm b,fun hz => hc (T.injective (by simpa using hz)),?_⟩
  apply E.injective
  simp only [map_add, map_mul, AlgEquiv.apply_symm_apply]
  rw [← he]
  have hX : E (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X (0 : Fin 1)) := by
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left]
    exact MvPolynomial.finSuccEquiv_X_succ (j := 0)
  have hh (q : k[X]) : E (Polynomial.aeval (MvPolynomial.X i) q) = Polynomial.C (T.symm q) := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n x =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hX]
      have hTC : T.symm (C x) = MvPolynomial.C x := by
        change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X default) (C x) = _
        simp
      have hTX : T.symm Polynomial.X = MvPolynomial.X 0 := by
        change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X default) Polynomial.X = _
        simp
      rw [hTC, hTX, E.commutes]
      rfl
  simpa only [AlgEquiv.symm_apply_apply] using hh (T c)
end

open MvPolynomial HCIKernel
private theorem get_y {k : Type*} [Field k] [CharZero k] (P Q : A k)
    (h : IsUnit (jac P Q)) (a : A k) (ha : a ∈ (bind₁ ![P,Q]).range)
    (hna : a ≠ 0) (hda : pderiv 1 a = 0) (hay : a * X 1 ∈ (bind₁ ![P,Q]).range) :
    X 1 ∈ (bind₁ ![P,Q]).range := by
  let f := bind₁ ![P,Q]
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hay
  change f u = a at hu
  change f v = a * X 1 at hv
  have hu0 : u ≠ 0 := fun hz => hna (hu.symm.trans (by rw [hz,map_zero]))
  obtain ⟨p,q,w,hpq,hp,hq⟩ := UniqueFactorizationMonoid.exists_reduced_factors u hu0 v
  have hp0 : p ≠ 0 := fun hz => hu0 (hp.symm.trans (by rw [hz,mul_zero]))
  have hfa : f w * f p = a := by rw [← map_mul, hp, hu]
  have hne : f w ≠ 0 ∧ f p ≠ 0 := mul_ne_zero_iff.mp (hfa ▸ hna : f w * f p ≠ 0)
  have hy : f q = f p * X 1 := by
    apply mul_left_cancel₀ hne.1
    rw [← mul_assoc,hfa,← map_mul,hq,hv]
  have ha' : f p ∣ a := ⟨f w, hfa.symm.trans (mul_comm _ _)⟩
  have hu' : IsUnit (f p) := by
    apply no_factor P Q h _ hne.2 (deriv_factor hna ha' hda)
    intro i
    obtain ⟨r,s,t,hr,he⟩ := w2GalElim p q hp0 hpq i
    refine ⟨r,hr,?_⟩
    have hx : ![P,Q] i = f (MvPolynomial.X i) := (bind₁_X_right ..).symm
    rw [hx, Polynomial.aeval_algHom_apply, he, map_add, map_mul, map_mul, hy]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨c,hc,hcf⟩ := isUnit_iff_eq_C_of_isReduced.mp hu'
  refine ⟨C c⁻¹ * q, ?_⟩
  change f (C c⁻¹ * q) = X 1
  have cf : f (C c⁻¹) = C c⁻¹ := by simp [f]
  rw [map_mul, cf, hy, hcf, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc.ne_zero, map_one, one_mul]

end OneCoord



theorem Conjectures.PlanarJacobian.BlueOneCoordinateSlice : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    ∀ P Q : A, IsUnit (J P Q) →
    let D : A → A := J P
    (Inv ![P,Q] ↔ ∃ r : ℕ, (D^[r]) (X 0) = 0) ∧
      (Inv ![P,Q] ↔ ∃ U : A, MvPolynomial.bind₁ ![P,Q] U = X 0)) := by
  classical
  intro k _ _ A X J Inv P Q h D
  have himp (hi : Inv ![P,Q]) : ∃ U : A, MvPolynomial.bind₁ ![P,Q] U = X 0 := by
    obtain ⟨G,hG,_⟩ := hi
    exact ⟨G 0, congrFun hG 0⟩
  have hrev (hx : X 0 ∈ (MvPolynomial.bind₁ ![P,Q]).range) : Inv ![P,Q] := by
    obtain ⟨a,ha,hna,hda,hay⟩ := OneCoord.linear_y P Q h hx
    have hy := OneCoord.get_y P Q h a ha hna hda hay
    apply OneCoord.w2GalSurj
    intro i
    rw [← MvPolynomial.aeval_range, MvPolynomial.aeval_eq_bind₁]
    fin_cases i
    · exact hx
    · exact hy
  refine ⟨⟨fun hi => ?_, fun hz => hrev (OneCoord.in_image P Q h hz)⟩, himp, fun hx => hrev hx⟩
  exact ⟨_, ((Conjectures.PlanarJacobian.HamiltonianCoordinateIterateTest k P Q h).1.mp hi).1⟩
