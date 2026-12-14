import Mathlib
import Conjectures.PlanarJacobian.BlueOneCoordinateSlice
import Conjectures.PlanarJacobian.QuadraticComponent
import Conjectures.PlanarJacobian.DegreeLoweringShear
import Conjectures.PlanarJacobian.MinimalDegreePair

-- The minimal counterexample argument combines @seancorliss39-maker's
-- MinimalDegreePair (c2d2cfd15), @irosphis's DegreeLoweringShear (fb0972b49)
-- and CoordinateComponent (9b9e84bee), and @zhupengshao-star's QuadraticComponent
-- (79ca25d5d). The one-coordinate criterion is our BlueOneCoordinateSlice
-- (f53586e0d). We re-use the reduction of the Hankel obstruction to finite
-- characteristic from our BlueHamiltonianHankelCriterion submission.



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


noncomputable section
namespace Origin
open MvPolynomial
abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k
abbrev J {k : Type*} [Field k] (P Q : A k) :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q
def Inv {k : Type*} [Field k] (F : Fin 2 → A k) : Prop :=
  ∃ G : Fin 2 → A k, (fun i => bind₁ F (G i)) = X ∧ (fun i => bind₁ G (F i)) = X
abbrev H {k : Type*} [Field k] (P : A k) (m : ℕ) :=
  Matrix.of fun i j : Fin (m+1) => ((J P)^[i.val+j.val+1]) (X 0)
def OriginCond (k : Type*) [Field k] : Prop :=
  ∀ P Q : A k, 3 ≤ P.totalDegree → P.totalDegree < Q.totalDegree →
  ¬ P.totalDegree ∣ Q.totalDegree → degreeOf 1 P = P.totalDegree →
  constantCoeff P = 0 → constantCoeff Q = 0 → J P Q = 1 →
  constantCoeff (H P P.totalDegree).det = 0


-- Degree estimate adapted from @zhupengshao-star, FiniteInverseTest
-- (7894af15e, Apache-2.0), for affine changes of source coordinates.
section
open Finsupp
variable {k : Type*} [Field k]
private theorem affine_bound_raw (B : Fin 2 → A k) {d : ℕ} (hb : ∀ i,(B i).totalDegree ≤ d) (P : A k) :
    (bind₁ B P).totalDegree ≤ P.totalDegree*d := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [bind₁_monomial]
  change (C _ * e.prod (fun i n => B i^n)).totalDegree ≤ _
  rw [Finsupp.prod_fintype,Fin.prod_univ_two]
  · apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_mul ..).trans
    have h₀ := (totalDegree_pow (B 0) (e 0)).trans (Nat.mul_le_mul_left _ (hb 0))
    have h₁ := (totalDegree_pow (B 1) (e 1)).trans (Nat.mul_le_mul_left _ (hb 1))
    have h : e 0+e 1 ≤ P.totalDegree := by
      simpa [Finsupp.degree_eq_sum,Fin.sum_univ_two] using
        (show e.degree ≤ P.totalDegree from le_totalDegree he)
    exact (Nat.add_le_add h₀ h₁).trans (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right d h)
  · simp
theorem subst_deg (F : Fin 2 → A k) (hF : ∀ i, (F i).totalDegree ≤ 1) (P : A k) :
    (bind₁ F P).totalDegree ≤ P.totalDegree := by
  simpa only [mul_one] using affine_bound_raw F hF P
end


section
variable {k : Type*} [Field k]

private def shear (c : k) : Fin 2 → A k := ![X 0 + C c * X 1, X 1]

private theorem shear_deg (c : k) (P : A k) :
    (bind₁ (shear c) P).totalDegree ≤ P.totalDegree := by
  apply subst_deg
  intro i
  fin_cases i
  · change (X 0 + C c * (X 1 : A k)).totalDegree ≤ 1
    apply (totalDegree_add ..).trans
    apply max_le
    · simp
    · apply (totalDegree_mul ..).trans
      simp
  · exact le_of_eq (totalDegree_X (R := k) (1 : Fin 2))

private theorem shear_cancel (c : k) :
    PlaneCoordinate.comp (shear (-c)) (shear c) = X := by
  funext i
  fin_cases i <;> simp [PlaneCoordinate.comp,shear]

private theorem shear_unit (P Q : A k) (hJ : IsUnit (J P Q)) (c : k) :
    IsUnit (J (bind₁ (shear c) P) (bind₁ (shear c) Q)) := by
  have hd : PlaneCoordinate.detJ (shear c) = 1 := by
    simp [PlaneCoordinate.detJ,shear]
  change IsUnit (PlaneCoordinate.detJ (PlaneCoordinate.comp (shear c) ![P,Q]))
  rw [PlaneCoordinate.det_comp,hd,one_mul]
  exact hJ.map (bind₁ (shear c))

private theorem shear_back (P Q : A k) (c : k)
    (hi : Inv ![bind₁ (shear c) P,bind₁ (shear c) Q]) : Inv ![P,Q] := by
  have hshear : PlaneCoordinate.Inv (shear (-c)) := by
    refine ⟨shear c,shear_cancel c,?_⟩
    simpa only [neg_neg] using shear_cancel (-c)
  have h : PlaneCoordinate.Inv (PlaneCoordinate.comp (shear c) ![P,Q]) := by
    have he : PlaneCoordinate.comp (shear c) ![P,Q] =
        ![bind₁ (shear c) P,bind₁ (shear c) Q] := by funext i; fin_cases i <;> rfl
    rw [he]
    exact hi
  have hb := PlaneCoordinate.inv_comp hshear h
  rw [← PlaneCoordinate.comp_assoc, shear_cancel, PlaneCoordinate.id_comp] at hb
  exact hb

end


section Slope
open Finsupp
variable {k : Type*} [Field k]

-- The line specialization lemmas are adapted from @zhupengshao-star,
-- FiniteInverseTest (7894af15e59c008b151d0717f33136ea58ea2991, Apache-2.0).
-- Use a direction with nonzero second coordinate to select a shear.
private def slopeRay (v : Fin 2 → k) : A k →ₐ[k] Polynomial k :=
  aeval (fun i => Polynomial.C (v i) * Polynomial.X)

private theorem slopeRay_monomial (v : Fin 2 → k) (e : Fin 2 →₀ ℕ) (a : k) :
    slopeRay v (monomial e a) =
      Polynomial.C (a*v 0^e 0*v 1^e 1)*Polynomial.X^(e 0+e 1) := by
  classical
  simp [slopeRay,aeval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two,mul_pow,pow_add]
  ring

private theorem slopeRay_coeff (v : Fin 2 → k) (F : A k) (n : ℕ) :
    (slopeRay v F).coeff n = eval v (homogeneousComponent n F) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add P Q hp hq => simp [hp,hq]
  | monomial e a =>
    rw [slopeRay_monomial]
    have hh := isHomogeneous_monomial (σ := Fin 2) a (show e.degree = e.degree from rfl)
    rw [homogeneousComponent_of_mem hh]
    simp only [Finsupp.degree_eq_sum,Fin.sum_univ_two,Polynomial.coeff_C_mul_X_pow]
    by_cases h : n=e 0+e 1
    · simp [h,eval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two,mul_assoc]
    · simp [h]

private theorem slopeRay_bound (v : Fin 2 → k) (F : A k) : (slopeRay v F).natDegree ≤ F.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [slopeRay_coeff,homogeneousComponent_eq_zero _ _ hn,map_zero]

private theorem slopeRay_select [Infinite k] (F : A k) (hF : F ≠ 0) (i : Fin 2) :
    ∃ v : Fin 2 → k, v i ≠ 0 ∧ (slopeRay v F).natDegree = F.totalDegree := by
  classical
  let T := homogeneousComponent F.totalDegree F
  have ht : T ≠ 0 := by
    obtain ⟨e,he,hm⟩ := F.support.exists_mem_eq_sup (by simpa) (fun e => e.degree)
    change F.totalDegree = e.degree at hm
    intro hz
    have hh := congrArg (fun P : A k => P.coeff e) hz
    exact (MvPolynomial.mem_support_iff.mp he) (by simpa [T,coeff_homogeneousComponent,hm] using hh)
  have ne : X i * T ≠ 0 := mul_ne_zero (X_ne_zero i) ht
  have ex : ∃ v : Fin 2 → k, eval v (X i*T) ≠ 0 := by
    by_contra! h
    apply ne
    apply MvPolynomial.funext
    simpa using h
  obtain ⟨v,hv⟩ := ex
  rw [map_mul,eval_X] at hv
  refine ⟨v,left_ne_zero_of_mul hv,le_antisymm (slopeRay_bound ..) ?_⟩
  apply Polynomial.le_natDegree_of_ne_zero
  rw [slopeRay_coeff]
  exact right_ne_zero_of_mul hv

private theorem slopeRay_axis (b : k) (P : A k) :
    (slopeRay ![0,b] P).natDegree ≤ degreeOf 1 P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  rw [slopeRay_monomial]
  by_cases hz : e 0 = 0
  · rw [hz, zero_add]
    exact (Polynomial.natDegree_C_mul_le ..).trans
      ((Polynomial.natDegree_X_pow _).le.trans (monomial_le_degreeOf 1 he))
  · simp [zero_pow hz]

private theorem slopeRay_shear (v : Fin 2 → k) (hv : v 1 ≠ 0) (P : A k) :
    slopeRay ![0,v 1] (bind₁ (shear (v 0 / v 1)) P) = slopeRay v P := by
  unfold slopeRay
  rw [aeval_bind₁]
  congr 2
  funext i
  fin_cases i
  · simp [shear]
    rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ hv]
  · simp [shear]

theorem slope [CharZero k] (P : A k) :
    ∃ c : k, degreeOf 1 (bind₁ (shear c) P) = P.totalDegree := by
  by_cases hp : P = 0
  · exact ⟨0, by simp [hp]⟩
  obtain ⟨v, hv, hdeg⟩ := slopeRay_select P hp 1
  let c := v 0 / v 1
  refine ⟨c, le_antisymm ((degreeOf_le_totalDegree _ _).trans (shear_deg c P)) ?_⟩
  have h := slopeRay_axis (v 1) (bind₁ (shear c) P)
  rw [slopeRay_shear v hv P, hdeg] at h
  exact h

end Slope



section TranslateOrigin
variable {k : Type*} [Field k]

private def tr (a : Fin 2 → k) : A k →ₐ[k] A k :=
  bind₁ fun j => X j + C (a j)

private theorem tr_X (a : Fin 2 → k) (j : Fin 2) : tr a (X j) = X j + C (a j) :=
  bind₁_X_right _ _

private theorem tr_C (a : Fin 2 → k) (c : k) : tr a (C c) = C c :=
  bind₁_C_right _ _

private theorem tr_back (a : Fin 2 → k) (P : A k) : tr (-a) (tr a P) = P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [tr_C, tr_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, tr_X a, map_add, tr_X, tr_C]
    simp

-- The monomial expansion used in king-ty's CollisionNormalization
-- (94bfeb0f8) gives a transverse degree bound for translations.
private theorem tr_total_le (a : Fin 2 → k) (P : A k) :
    (tr a P).totalDegree ≤ P.totalDegree := by
  apply subst_deg (fun j => X j + C (a j))
  intro j
  exact (totalDegree_add _ _).trans (by simp)

private theorem tr_y_le (a : Fin 2 → k) (P : A k) :
    degreeOf 1 (tr a P) ≤ degreeOf 1 P := by
  have hx : degreeOf 1 (tr a (X 0)) ≤ 0 := by
    rw [tr_X]
    exact (degreeOf_add_le _ _ _).trans (by simp [degreeOf_X])
  have hy : degreeOf 1 (tr a (X 1)) ≤ 1 := by
    rw [tr_X]
    exact (degreeOf_add_le _ _ _).trans (by simp)
  rw [P.as_sum, map_sum, ← P.as_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro v hv
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [map_mul, map_pow, tr_C]
  apply (degreeOf_C_mul_le _ _ _).trans
  apply (degreeOf_mul_le _ _ _).trans
  apply (Nat.add_le_add
    ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left (v 0) hx))
    ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left (v 1) hy))).trans
  simpa using le_degreeOf_of_mem_support 1 hv

private def centered (a : Fin 2 → k) (P : A k) : A k := tr a P - C (constantCoeff (tr a P))

private theorem centered_total (a : Fin 2 → k) (P : A k) :
    (centered a P).totalDegree = P.totalDegree := by
  unfold centered
  refine le_antisymm ((totalDegree_sub_C_le ..).trans (tr_total_le a P)) ?_
  have h := tr_total_le (-a) (tr a P)
  rw [tr_back] at h
  have h' := totalDegree_add (tr a P - C (constantCoeff (tr a P))) (C (constantCoeff (tr a P)))
  rw [sub_add_cancel, totalDegree_C, Nat.max_zero] at h'
  exact h.trans h'

private theorem centered_y (a : Fin 2 → k) (P : A k)
    : degreeOf 1 (centered a P) = degreeOf 1 P := by
  unfold centered
  apply le_antisymm
  · exact (degreeOf_sub_le _ _ _).trans (by rw [degreeOf_C, Nat.max_zero]; exact tr_y_le a P)
  have h := tr_y_le (-a) (tr a P)
  rw [tr_back] at h
  have h' := degreeOf_add_le 1 (tr a P - C (constantCoeff (tr a P))) (C (constantCoeff (tr a P)))
  rw [sub_add_cancel, degreeOf_C, Nat.max_zero] at h'
  exact h.trans h'

private theorem tr_deriv (a : Fin 2 → k) (P : A k) (j : Fin 2) :
    pderiv j (tr a P) = tr a (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, pderiv_mul, map_add, tr_X, pderiv_C, hp, add_zero]
    by_cases hi : i = j <;> simp [pderiv_X, hi]

private theorem tr_eval (a : Fin 2 → k) (P : A k) :
    constantCoeff (tr a P) = eval a P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [hp, tr_X]

private theorem tr_J (a : Fin 2 → k) (P Q : A k) :
    tr a (J P Q) = J (centered a P) (tr a Q) := by
  simp only [centered, J, map_sub, map_mul, tr_deriv, pderiv_C, sub_zero]

-- Positive iterates are essential here. Translation of X 0 itself would
-- introduce a constant, but the first bracket annihilates that term.
private theorem tr_pos (a : Fin 2 → k) (P : A k) (n : ℕ) :
    tr a ((J P)^[n+1] (X 0)) = (J (centered a P))^[n+1] (X 0) := by
  induction n with
  | zero =>
    rw [Function.iterate_one, Function.iterate_one, tr_J, tr_X]
    simp [J]
  | succ n ih =>
    rw [Function.iterate_succ_apply', tr_J, ih, Function.iterate_succ_apply' _ (n+1)]

private theorem tr_det (a : Fin 2 → k) (P : A k) (m : ℕ) :
    tr a (H P m).det = (H (centered a P) m).det := by
  change (tr a).toRingHom (H P m).det = _
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact tr_pos a P _

private theorem tr_scaled (a : Fin 2 → k) (P Q : A k) (c : k) :
    J (centered a P) (C c * centered a Q) = C c * tr a (J P Q) := by
  rw [tr_J]
  simp only [J, centered, pderiv_mul, pderiv_C, zero_mul, zero_add,
    map_sub, sub_zero]
  ring

end TranslateOrigin

theorem translate {k : Type*} [Field k] [CharZero k] (hyp : OriginCond k) (P Q : A k)
    (hm : 3 ≤ P.totalDegree) (hlt : P.totalDegree < Q.totalDegree)
    (hd : ¬ P.totalDegree ∣ Q.totalDegree) (hy : degreeOf 1 P = P.totalDegree)
    (hj : IsUnit (J P Q)) : (H P P.totalDegree).det = 0 := by
  classical
  obtain ⟨c,hc,hcJ⟩ := isUnit_iff_eq_C_of_isReduced.mp hj
  apply MvPolynomial.funext
  intro a
  have hQ : centered a Q ≠ 0 := by
    intro he
    have h := centered_total a Q
    rw [he, totalDegree_zero] at h
    omega
  have hQ' : (C c⁻¹ * centered a Q).totalDegree = Q.totalDegree := by
    have hne : (C c⁻¹ : A k) ≠ 0 := (hc.inv.map C).ne_zero
    rw [totalDegree_mul_of_isDomain hne hQ, totalDegree_C, zero_add, centered_total]
  have hJ' : J (centered a P) (C c⁻¹ * centered a Q) = 1 := by
    rw [tr_scaled, hcJ, tr_C, ← map_mul, inv_mul_cancel₀ hc.ne_zero, map_one]
  have ho := hyp (centered a P) (C c⁻¹ * centered a Q)
    (by rw [centered_total]; exact hm)
    (by rw [centered_total, hQ']; exact hlt)
    (by rw [centered_total, hQ']; exact hd)
    (by rw [centered_y, centered_total]; exact hy)
    (by simp [centered]) (by simp [centered]) hJ'
  rw [centered_total, ← tr_det, tr_eval] at ho
  rw [map_zero]
  exact ho


private theorem minimal {k : Type*} [Field k] [CharZero k]
    (F : Fin 2 → A k) (hj : IsUnit (J (F 0) (F 1))) (hf : ¬ Inv F) :
    ∃ P Q : A k, (IsUnit (J P Q) ∧ ¬ Inv ![P,Q]) ∧ 3 ≤ P.totalDegree ∧
      P.totalDegree < Q.totalDegree ∧ ¬ P.totalDegree ∣ Q.totalDegree ∧
      (∀ U V : A k, (IsUnit (J U V) ∧ ¬ Inv ![U,V]) →
        P.totalDegree + Q.totalDegree ≤ U.totalDegree + V.totalDegree) := by
  apply Conjectures.PlanarJacobian.MinimalDegreePair k
    (Conjectures.PlanarJacobian.QuadraticComponent k)
  · intro P Q hb hpq hsum hd
    have hm : 0 < P.totalDegree := by
      by_contra! h
      exact hb.2 (Conjectures.PlanarJacobian.QuadraticComponent k P Q (by omega) hb.1)
    obtain ⟨c,_,hl,hj',he⟩ :=
      Conjectures.PlanarJacobian.DegreeLoweringShear k P Q hm hpq hsum hd hb.1
    exact ⟨_,⟨hj'.symm ▸ hb.1,fun h => hb.2 (he.mp h)⟩,hl⟩
  · refine ⟨F 0,F 1,hj,?_⟩
    have he : ![F 0,F 1] = F := by funext i; fin_cases i <;> rfl
    rw [he]
    exact hf

theorem conclude {k : Type*} [Field k] [CharZero k] (hyp : OriginCond k)
    (F : Fin 2 → A k) (hj : IsUnit (J (F 0) (F 1))) : Inv F := by
  classical
  by_contra hf
  obtain ⟨P,Q,⟨hu,hni⟩,hm,hmn,hd,hmin⟩ := minimal F hj hf
  obtain ⟨c,hc⟩ := slope P
  let U := bind₁ (shear c) P
  let V := bind₁ (shear c) Q
  have hU : IsUnit (J U V) := shear_unit P Q hu c
  have hV : ¬ Inv ![U,V] := fun h => hni (shear_back P Q c h)
  have hsum := hmin U V ⟨hU,hV⟩
  have hu' : U.totalDegree ≤ P.totalDegree := shear_deg c P
  have hv' : V.totalDegree ≤ Q.totalDegree := shear_deg c Q
  have he : U.totalDegree = P.totalDegree := by omega
  have he' : V.totalDegree = Q.totalDegree := by omega
  have hy : degreeOf 1 U = U.totalDegree := he.symm ▸ hc
  have hw := translate hyp U V (by omega) (by omega) (by rwa [he,he']) hy hU
  apply hV
  apply (Conjectures.PlanarJacobian.BlueOneCoordinateSlice k U V hU).1.mpr
  exact ⟨U.totalDegree + 1,RecJac.hankel_zero U V (X 0) hU U.totalDegree hw⟩

end Origin
end

theorem Conjectures.PlanarJacobian.BlueOriginToGlobalInverse : (by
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
    (∀ P Q : A,
    let m := P.totalDegree
    let n := Q.totalDegree
    3 ≤ m → m < n → ¬ m ∣ n → MvPolynomial.degreeOf 1 P = m →
    MvPolynomial.constantCoeff P = 0 → MvPolynomial.constantCoeff Q = 0 →
    J P Q = 1 →
    let D : A → A := J P
    let W : Matrix (Fin (m+1)) (Fin (m+1)) A :=
      fun i j => (D^[i.val+j.val+1]) (X 0)
    MvPolynomial.constantCoeff W.det = 0) →
    ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) → Inv F) := by
  classical
  intro k _ _ A X J Inv hyp F hj
  exact Origin.conclude hyp F hj
