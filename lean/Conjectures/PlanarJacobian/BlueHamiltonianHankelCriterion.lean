import Mathlib
import Conjectures.PlanarJacobian.SingleLineTheorem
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

-- Apply the single-line theorem of @384615666 (f446fca29) over the
-- algebraic closure. The Hamiltonian criterion lets us descend two
-- vanishing iterates, so no choice of inverse coefficients is needed.
theorem from_image {k : Type*} [Field k] [CharZero k] (P Q : A k)
    (h : IsUnit (jac P Q)) (hx : X 0 ∈ (bind₁ ![P,Q]).range) :
    ∃ G : Fin 2 → A k, (fun i => bind₁ ![P,Q] (G i)) = X ∧
      (fun i => bind₁ G (![P,Q] i)) = X := by
  classical
  let K := AlgebraicClosure k
  let l := algebraMap k K
  let F : Fin 2 → A K := fun i => map l (![P,Q] i)
  have hJ : IsUnit (jac (F 0) (F 1)) := by
    change IsUnit (jac (map l P) (map l Q))
    simpa only [jac, pderiv_map, map_sub, map_mul] using h.map (map l)
  have hi : ∃ G : Fin 2 → A K, (fun i => bind₁ F (G i)) = X ∧
      (fun i => bind₁ G (F i)) = X := by
    apply Conjectures.PlanarJacobian.SingleLineTheorem K F 0 ![1,0] _ hJ
    · obtain ⟨U, hU⟩ := hx
      change bind₁ ![P,Q] U = X 0 at hU
      let line (t : K) (i : Fin 2) := (0 : Fin 2 → K) i + t * (![1,0] : Fin 2 → K) i
      have recov (t : K) : (aeval (fun i => eval (line t) (F i))) U = t := by
        have he (i : Fin 2) : eval (line t) (F i) = aeval (line t) (![P,Q] i) := by
          unfold F
          rw [eval_map]
          rfl
        simp only [he, ← aeval_bind₁, hU, aeval_X]
        simp [line]
      intro t s ht
      exact (recov t).symm.trans ((congrArg (fun v : Fin 2 → K => aeval v U) ht).trans (recov s))
    · intro he
      simpa using congrFun he 0
  have he : ![F 0,F 1] = F := by funext i; fin_cases i <;> rfl
  have hs := (Conjectures.PlanarJacobian.HamiltonianCoordinateIterateTest K (F 0) (F 1) hJ).1.mp
    (by rw [he]; exact hi)
  have iter (n : ℕ) (a : A k) :
      map l ((jac P)^[n] a) = (jac (F 0))^[n] (map l a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      change map l (jac P _) = jac (map l P) _
      simp only [jac, pderiv_map, map_sub, map_mul]
  apply HCIReverse.inverse_of_test P Q h
  intro i
  have lift (r : ℕ) (hr : (jac (F 0))^[r] (X i) = 0) :
      ∃ n : ℕ, (jac P)^[n] (X i) = 0 := by
    refine ⟨r, map_injective l l.injective ?_⟩
    rw [iter, map_X, map_zero, hr]
  fin_cases i
  · exact lift _ hs.1
  · exact lift _ hs.2

end OneCoord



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

namespace RecJac
open MvPolynomial

variable {k : Type*} [Field k]

-- If the preceding minor is invertible over the fraction field, the last
-- coordinate determines a relation on the first n rows.
private theorem last_determines {n : ℕ} (s : ℕ → A k)
    (h : (Matrix.of fun i j : Fin n => s (i.val+j.val)).det ≠ 0)
    (a : Fin (n+1) → A k) (ha : a (Fin.last n) = 0)
    (hr : ∀ i : Fin n, ∑ j : Fin (n+1), s (i.val+j.val) * a j = 0) : a = 0 := by
  have hv : (fun i : Fin n => a i.castSucc) = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero h
    funext i
    have hi := hr i
    rw [Fin.sum_univ_castSucc, ha, mul_zero, add_zero] at hi
    exact hi
  funext j
  refine Fin.lastCases ha (fun i => ?_) j
  exact congrFun hv i

-- At the first singular principal minor, multiply a kernel vector by
-- the (p-1)st power of its last entry. The new last entry is a pth power.
-- Differentiating the row equations then forces every entry to be constant.
private theorem hankel_step (p : ℕ) [CharP k p] (hp : p.Prime)
    (d : Derivation k (A k) (A k)) (s : ℕ → A k) (hs : ∀ i, d (s i) = s (i+1))
    (n : ℕ) (h : (Matrix.of fun i j : Fin n => s (i.val+j.val)).det ≠ 0)
    (hdet : (Matrix.of fun i j : Fin (n+1) => s (i.val+j.val)).det = 0) :
    ∃ c : Fin (n+1) → A k, c (Fin.last n) ≠ 0 ∧ (∀ j, d (c j) = 0) ∧
      (∑ j : Fin (n+1), c j * s j.val) = 0 := by
  obtain ⟨a,ha,hrow⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hr (i : Fin (n+1)) : ∑ j : Fin (n+1), s (i.val+j.val) * a j = 0 :=
    congrFun hrow i
  have hne : a (Fin.last n) ≠ 0 :=
    fun h0 => ha (last_determines s h a h0 (fun i => hr i.castSucc))
  let c (j : Fin (n+1)) := a j * a (Fin.last n) ^ (p-1)
  have hc : c (Fin.last n) = a (Fin.last n) ^ p := by
    dsimp only [c]
    rw [← pow_succ', Nat.sub_add_cancel hp.pos]
  have hcr (i : Fin (n+1)) : ∑ j : Fin (n+1), s (i.val+j.val) * c j = 0 := by
    simp only [c, ← mul_assoc, ← Finset.sum_mul, hr, zero_mul]
  refine ⟨c, by rw [hc]; exact pow_ne_zero _ hne, ?_, ?_⟩
  · have hd : (fun j => d (c j)) = 0 := by
      apply last_determines s h
      · rw [hc, d.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero _ p, zero_mul]
      · intro i
        have ht := congrArg d (hcr i.castSucc)
        simp only [map_zero, map_sum, d.leibniz, smul_eq_mul, Finset.sum_add_distrib, hs,
          Fin.val_castSucc] at ht
        have he : (∑ j : Fin (n+1), c j * s (i.val + j.val + 1)) = 0 := by
          simpa only [Fin.val_succ, Nat.add_right_comm i.val 1, mul_comm] using hcr i.succ
        rw [he, add_zero] at ht
        exact ht
    exact fun j => congrFun hd j
  · simpa only [Fin.val_zero, Nat.zero_add, mul_comm] using hcr 0

theorem hankel_mod {k : Type*} [Field k] (p : ℕ) [CharP k p] (hp : p.Prime)
    (P Q H : A k) (hu : IsUnit (J P Q)) (m : ℕ)
    (hdet : (Matrix.of fun i j : Fin (m+1) => ((J P)^[i.val+j.val+1]) H).det = 0) :
    ((J P)^[m+1]) H = 0 := by
  let s (n : ℕ) := (J P)^[n] (J P H)
  have hs (i : ℕ) : ham P (s i) = s (i+1) := by
    unfold s
    rw [Function.iterate_succ_apply']
    rfl
  have hw : (Matrix.of fun i j : Fin (m+1) => s (i.val+j.val)).det = 0 := by
    simpa only [Function.iterate_succ_apply] using hdet
  suffices h : s m = 0 by rw [Function.iterate_succ_apply]; exact h
  clear hdet
  induction m with
  | zero =>
    rw [Matrix.det_fin_one] at hw
    exact hw
  | succ m ih =>
    by_cases ht : (Matrix.of fun i j : Fin (m+1) => s (i.val+j.val)).det = 0
    · rw [← hs, ih ht, map_zero]
    obtain ⟨c, hne, hd, he⟩ := hankel_step p hp (ham P) s hs (m+1) ht hw
    exact reduced p hp P Q (J P H) hu (m+1) c hne hd he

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

private theorem move_det {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P H : A R) (m : ℕ) :
    map f (Matrix.of fun i j : Fin (m+1) => ((J P)^[i.val+j.val+1]) H).det =
    (Matrix.of fun i j : Fin (m+1) => ((J (map f P))^[i.val+j.val+1]) (map f H)).det := by
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact iter_map f P H _

private theorem keep_det {R : Type*} [CommRing R] [Nontrivial R] [Algebra.FiniteType ℤ R]
    (P Q H W : A R) (hW : J P Q * W = 1) (m : ℕ)
    (he : (Matrix.of fun i j : Fin (m+1) => ((J P)^[i.val+j.val+1]) H).det = 0)
    (e : Fin 2 →₀ ℕ) (hm : IsUnit (((J P)^[m+1] H).coeff e)) : False := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let K := R ⧸ I
  let : Field K := Ideal.Quotient.field I
  have hK : Algebra.FiniteType ℤ K := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ ℤ I) Ideal.Quotient.mk_surjective
  obtain ⟨p,hp,hp'⟩ := @positive_char K _ hK
  let v : R →+* K := Ideal.Quotient.mk I
  have hu : IsUnit (J (map v P) (map v Q)) :=
    isUnit_iff_exists_inv.mpr ⟨map v W, by rw [← jac_map,← map_mul,hW,map_one]⟩
  have hr := hankel_mod p hp (map v P) (map v Q) (map v H) hu m (by rw [← move_det,he,map_zero])
  apply (hm.map v).ne_zero
  rw [← coeff_map, iter_map, hr]
  simp

theorem hankel_zero {k : Type*} [Field k] (P Q H : A k) (hu : IsUnit (J P Q)) (m : ℕ)
    (he : (Matrix.of fun i j : Fin (m+1) => ((J P)^[i.val+j.val+1]) H).det = 0) :
    ((J P)^[m+1]) H = 0 := by
  classical
  by_contra hn
  obtain ⟨W,hW⟩ := isUnit_iff_exists_inv.mp hu
  let B := ((J P)^[m+1]) H
  obtain ⟨e,hm⟩ : ∃ e, B.coeff e ≠ 0 := by
    by_contra! hf
    exact hn (show B = 0 by ext i; simp [hf])
  let s := insert (B.coeff e)⁻¹ (P.coeffs ∪ Q.coeffs ∪ H.coeffs ∪ W.coeffs)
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
  have : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  apply keep_det P' Q' H' W' _ m _ e
  · obtain ⟨c,hc⟩ := lift _ (Finset.mem_insert_self _ _)
    refine isUnit_iff_exists_inv.mpr ⟨c, hi ?_⟩
    rw [map_mul,← coeff_map,iter_map,hP,hH,hc,map_one]
    exact mul_inv_cancel₀ hm
  · apply MvPolynomial.map_injective u hi
    rw [map_mul,jac_map,hP,hQ,hW',hW,map_one]
  · apply MvPolynomial.map_injective u hi
    rw [move_det,hP,hH,he,map_zero]

end RecJac
end



theorem Conjectures.PlanarJacobian.BlueHamiltonianHankelCriterion : (by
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
    let m := MvPolynomial.degreeOf 1 P
    let W : Matrix (Fin (m+1)) (Fin (m+1)) A :=
      fun i j => (D^[i.val+j.val+1]) (X 0)
    (Inv ![P,Q] ↔ W.det = 0)) := by
  classical
  intro k _ _ A X J Inv P Q hu D m W
  constructor
  · intro hinv
    have hx : D^[m+1] (X 0) = 0 :=
      ((Conjectures.PlanarJacobian.HamiltonianCoordinateIterateTest k P Q hu).1.mp hinv).1
    apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last m)
    intro j
    change D^[m+j.val+1] (X 0) = 0
    rw [show m + j.val + 1 = j.val + (m+1) by omega, Function.iterate_add_apply, hx]
    exact Function.iterate_fixed (show D 0 = 0 by simp [D,J]) _
  · intro he
    have hz := RecJac.hankel_zero P Q (X 0) hu m he
    exact OneCoord.from_image P Q hu (OneCoord.in_image P Q hu ⟨m+1,hz⟩)
