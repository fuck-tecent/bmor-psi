import Conjectures.Goldbach.Anon16Fermat5p23.Part1Parity
import Conjectures.Goldbach.Anon16Fermat5p11.Part030
import Conjectures.Goldbach.Anon16Fermat5p11.Part043

/- Adapted from the team’s degree 17 ClassNorm and ClassCheck drafts and
   the verified exponent 11 modules. Degree 23 adaptation of bangbangcow's Anon16Fermat5p11 Parts 011, 030,
   031, 043 and 054. A parameter for the constant term permits both fields
   to share the same trace and norm calculation. -/
namespace Fermat523.D23.Certificate
open Fermat511.NormCert NumberField Finset

variable (m : ℤ)

def fold (v : List ℤ) := plus (v.take 23) ((v.drop 23).map (m * ·))

def powers (a : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k+1 => fold m (times a (powers a k))

def tr (a : List ℤ) (k : ℕ) : ℤ := 23 * (powers m a k).headD 0

def newton (a : List ℤ) : List ℤ :=
  let t1 := tr m a 1
  let t2 := tr m a 2
  let t3 := tr m a 3
  let t4 := tr m a 4
  let t5 := tr m a 5
  let t6 := tr m a 6
  let t7 := tr m a 7
  let t8 := tr m a 8
  let t9 := tr m a 9
  let t10 := tr m a 10
  let t11 := tr m a 11
  let t12 := tr m a 12
  let t13 := tr m a 13
  let t14 := tr m a 14
  let t15 := tr m a 15
  let t16 := tr m a 16
  let t17 := tr m a 17
  let t18 := tr m a 18
  let t19 := tr m a 19
  let t20 := tr m a 20
  let t21 := tr m a 21
  let t22 := tr m a 22
  let t23 := tr m a 23
  let e1 := (t1) / 1
  let e2 := (t1*e1 - t2) / 2
  let e3 := (t1*e2 - t2*e1 + t3) / 3
  let e4 := (t1*e3 - t2*e2 + t3*e1 - t4) / 4
  let e5 := (t1*e4 - t2*e3 + t3*e2 - t4*e1 + t5) / 5
  let e6 := (t1*e5 - t2*e4 + t3*e3 - t4*e2 + t5*e1 - t6) / 6
  let e7 := (t1*e6 - t2*e5 + t3*e4 - t4*e3 + t5*e2 - t6*e1 + t7) / 7
  let e8 := (t1*e7 - t2*e6 + t3*e5 - t4*e4 + t5*e3 - t6*e2 + t7*e1 - t8) / 8
  let e9 := (t1*e8 - t2*e7 + t3*e6 - t4*e5 + t5*e4 - t6*e3 + t7*e2 - t8*e1 + t9) / 9
  let e10 := (t1*e9 - t2*e8 + t3*e7 - t4*e6 + t5*e5 - t6*e4 + t7*e3 - t8*e2 + t9*e1 - t10) / 10
  let e11 := (t1*e10 - t2*e9 + t3*e8 - t4*e7 + t5*e6 - t6*e5 + t7*e4 - t8*e3 + t9*e2 - t10*e1 + t11) / 11
  let e12 := (t1*e11 - t2*e10 + t3*e9 - t4*e8 + t5*e7 - t6*e6 + t7*e5 - t8*e4 + t9*e3 - t10*e2 + t11*e1 - t12) / 12
  let e13 := (t1*e12 - t2*e11 + t3*e10 - t4*e9 + t5*e8 - t6*e7 + t7*e6 - t8*e5 + t9*e4 - t10*e3 + t11*e2 - t12*e1 + t13) / 13
  let e14 := (t1*e13 - t2*e12 + t3*e11 - t4*e10 + t5*e9 - t6*e8 + t7*e7 - t8*e6 + t9*e5 - t10*e4 + t11*e3 - t12*e2 + t13*e1 - t14) / 14
  let e15 := (t1*e14 - t2*e13 + t3*e12 - t4*e11 + t5*e10 - t6*e9 + t7*e8 - t8*e7 + t9*e6 - t10*e5 + t11*e4 - t12*e3 + t13*e2 - t14*e1 + t15) / 15
  let e16 := (t1*e15 - t2*e14 + t3*e13 - t4*e12 + t5*e11 - t6*e10 + t7*e9 - t8*e8 + t9*e7 - t10*e6 + t11*e5 - t12*e4 + t13*e3 - t14*e2 + t15*e1 - t16) / 16
  let e17 := (t1*e16 - t2*e15 + t3*e14 - t4*e13 + t5*e12 - t6*e11 + t7*e10 - t8*e9 + t9*e8 - t10*e7 + t11*e6 - t12*e5 + t13*e4 - t14*e3 + t15*e2 - t16*e1 + t17) / 17
  let e18 := (t1*e17 - t2*e16 + t3*e15 - t4*e14 + t5*e13 - t6*e12 + t7*e11 - t8*e10 + t9*e9 - t10*e8 + t11*e7 - t12*e6 + t13*e5 - t14*e4 + t15*e3 - t16*e2 + t17*e1 - t18) / 18
  let e19 := (t1*e18 - t2*e17 + t3*e16 - t4*e15 + t5*e14 - t6*e13 + t7*e12 - t8*e11 + t9*e10 - t10*e9 + t11*e8 - t12*e7 + t13*e6 - t14*e5 + t15*e4 - t16*e3 + t17*e2 - t18*e1 + t19) / 19
  let e20 := (t1*e19 - t2*e18 + t3*e17 - t4*e16 + t5*e15 - t6*e14 + t7*e13 - t8*e12 + t9*e11 - t10*e10 + t11*e9 - t12*e8 + t13*e7 - t14*e6 + t15*e5 - t16*e4 + t17*e3 - t18*e2 + t19*e1 - t20) / 20
  let e21 := (t1*e20 - t2*e19 + t3*e18 - t4*e17 + t5*e16 - t6*e15 + t7*e14 - t8*e13 + t9*e12 - t10*e11 + t11*e10 - t12*e9 + t13*e8 - t14*e7 + t15*e6 - t16*e5 + t17*e4 - t18*e3 + t19*e2 - t20*e1 + t21) / 21
  let e22 := (t1*e21 - t2*e20 + t3*e19 - t4*e18 + t5*e17 - t6*e16 + t7*e15 - t8*e14 + t9*e13 - t10*e12 + t11*e11 - t12*e10 + t13*e9 - t14*e8 + t15*e7 - t16*e6 + t17*e5 - t18*e4 + t19*e3 - t20*e2 + t21*e1 - t22) / 22
  let e23 := (t1*e22 - t2*e21 + t3*e20 - t4*e19 + t5*e18 - t6*e17 + t7*e16 - t8*e15 + t9*e14 - t10*e13 + t11*e12 - t12*e11 + t13*e10 - t14*e9 + t15*e8 - t16*e7 + t17*e6 - t18*e5 + t19*e4 - t20*e3 + t21*e2 - t22*e1 + t23) / 23
  [1,-e1,e2,-e3,e4,-e5,e6,-e7,e8,-e9,e10,-e11,e12,-e13,e14,-e15,e16,-e17,e18,-e19,e20,-e21,e22,-e23]

def cf (a : List ℤ) (i : ℕ) := (newton m a)[i]?.getD 0

def checkEq (a : List ℤ) (j : ℕ) : Bool :=
  let k := j+1
  (k:ℤ) * cf m a k + ((List.range k).map fun i => cf m a i * tr m a (k-i)).sum == 0

variable {m} {σ A : Type*} [Fintype σ] [Field A] [CharZero A]

theorem newtonRec {a : List ℤ} (h : (List.range 23).all (checkEq m a) = true)
    (k : ℕ) (hpos : 0 < k) (hk : k ≤ 23) :
    (k:ℤ) * cf m a k = -(∑ i ∈ range k, cf m a i * tr m a (k-i)) := by
  cases k with
  | zero => omega
  | succ k =>
    have hv := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
    simp only [checkEq, beq_iff_eq, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range] at hv
    exact eq_neg_of_add_eq_zero_left hv

theorem coeff_matches {a : List ℤ} (h : (List.range 23).all (checkEq m a) = true)
    (x : σ → A) (ht : ∀ d : ℕ, (tr m a d : A) = ∑ j, x j ^ d)
    (k : ℕ) (hk : k ≤ 23) :
    (cf m a k : A) = signed x k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hz : k = 0
    · subst k
      have h0 : cf m a 0 = 1 := by rfl
      rw [h0,signed,MvPolynomial.esymm_zero]
      simp
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=A) |>.mpr hz)
    have hrec := congrArg (Int.cast (R:=A)) (newtonRec h k (Nat.pos_of_ne_zero hz) hk)
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_neg, Int.cast_sum] at hrec
    rw [hrec,signed_newton]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' := mem_range.mp hi
    rw [ih i hi' (by omega),ht]

theorem coeff_matches_prod {a : List ℤ} (h : (List.range 23).all (checkEq m a) = true)
    (x : σ → A) (ht : ∀ d : ℕ, (tr m a d : A) = ∑ j, x j ^ d)
    (hc : Fintype.card σ = 23) : (cf m a 23 : A) = -(∏ j, x j) := by
  classical
  rw [coeff_matches h x ht _ (le_refl _),signed,MvPolynomial.esymm]
  have hp : powersetCard 23 (univ : Finset σ) = {univ} := by
    simpa only [card_univ,hc] using powersetCard_self (univ : Finset σ)
  rw [hp,sum_singleton, map_prod]
  simp; ring

theorem valAt_reduce {R : Type*} [CommRing R] {x : R} (hx : x^23 = m) (v : List ℤ) :
    valAt x (fold m v) = valAt x v := by
  rw [fold,valAt_plus,valAt_scale]
  have h := valAt_append x (v.take 23) (v.drop 23)
  rw [List.take_append_drop] at h
  by_cases hc : 23 ≤ v.length
  · rw [List.length_take_of_le hc,hx] at h
    simpa using h.symm
  · rw [List.drop_eq_nil_of_le (by omega),valAt,mul_zero,add_zero] at h ⊢
    exact h.symm

theorem reps_length {u : List ℤ} (hu : u.length ≤ 23) (k : ℕ) :
    (powers m u k).length ≤ 23 := by
  induction k with
  | zero => simp [powers]
  | succ k ih =>
    rw [powers,fold]
    refine le_trans (plus_length _ _) ?_
    simp only [List.length_map, List.length_drop, List.length_take]
    have := times_length u (powers m u k)
    omega

theorem reps_val {R : Type*} [CommRing R] {x : R} (hx : x^23=m) (u : List ℤ) (k : ℕ) :
    valAt x (powers m u k) = (valAt x u)^k := by
  induction k with
  | zero => simp [powers,valAt]
  | succ k ih => rw [powers,valAt_reduce hx,valAt_times,ih,pow_succ']

variable {K : Type*} [Field K] [NumberField K]

theorem power_trace_zero (pb : PowerBasis ℚ K) (hd : pb.dim = 23) (hx : pb.gen^23 = m)
    (k : ℕ) (hk : 0 < k) (hu : k < 23) :
    Algebra.trace ℚ K (pb.gen^k) = 0 := by
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,pb.basis_eq_pow,←pow_add]
  by_cases hb : k + i.val < 23
  · let j : Fin pb.dim := ⟨k+i.val,by omega⟩
    have hn : j ≠ i := by
      intro h
      have hh : k+i.val = i.val := congrArg Fin.val h
      omega
    have he : pb.gen^(k+i.val) = pb.basis j := (pb.basis_eq_pow j).symm
    rw [he, Module.Basis.repr_self_apply, ite_eq_right hn]
  · let j : Fin pb.dim := ⟨k+i.val-23,by omega⟩
    have hn : j ≠ i := by
      intro h
      have hh : k+i.val-23 = i.val := congrArg Fin.val h
      omega
    have he : pb.gen^(k+i.val) = (m:ℚ) • pb.basis j := by
      rw [show k + i.val = 23 + j.val by dsimp [j]; omega, pow_add, hx,
          Algebra.smul_def, map_intCast, pb.basis_eq_pow]
    rw [he, map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, ite_eq_right hn,smul_zero]

theorem tail_trace_zero (pb : PowerBasis ℚ K) (hd : pb.dim = 23) (hx : pb.gen^23 = m)
    (u : List ℤ) (k : ℕ) (hk : 0 < k) (hu : k + u.length ≤ 23) :
    Algebra.trace ℚ K (pb.gen^k * valAt pb.gen u) = 0 := by
  induction u generalizing k with
  | nil => simp [valAt]
  | cons c u ih =>
    rw [List.length_cons] at hu
    have hm : pb.gen^k * (c : K) = (c:ℚ) • pb.gen^k := by
      rw [Algebra.smul_def,map_intCast,mul_comm]
    rw [valAt,mul_add,hm, ← mul_assoc, ← pow_succ, map_add, map_smul,
        power_trace_zero pb hd hx k hk (by omega),smul_zero,zero_add]
    exact ih (k+1) (by omega) (by omega)

theorem val_trace (pb : PowerBasis ℚ K) (hd : pb.dim = 23) (hx : pb.gen^23 = m)
    (u : List ℤ) (hu : u.length ≤ 23) :
    Algebra.trace ℚ K (valAt pb.gen u) = ((23 * u.headD 0 : ℤ) : ℚ) := by
  cases u with
  | nil => simp [valAt]
  | cons c u =>
    rw [List.length_cons] at hu
    have ht := tail_trace_zero pb hd hx u 1 (by decide) (by omega)
    rw [pow_one] at ht
    rw [valAt,map_add,ht,add_zero]
    have hc : (c:K) = algebraMap ℚ K (c:ℚ) := by rw [map_intCast]
    rw [hc,Algebra.trace_algebraMap,pb.finrank,hd]
    simp [nsmul_eq_mul]

theorem trace_eq (pb : PowerBasis ℚ K) (hd : pb.dim = 23) (hx : pb.gen^23 = m)
    (u : List ℤ) (hu : u.length ≤ 23) (k : ℕ) :
    (tr m u k : ℚ) = Algebra.trace ℚ K ((valAt pb.gen u)^k) := by
  rw [← reps_val hx, val_trace pb hd hx _ (reps_length (m:=m) hu k)]
  rfl

theorem norm_coefficient (pb : PowerBasis ℚ K) (hd : pb.dim = 23)
    (hx : pb.gen^23 = m) (u : List ℤ) (hu : u.length ≤ 23)
    (hn : (List.range 23).all (checkEq m u) = true) :
    (cf m u 23 : ℚ) = - Algebra.norm ℚ (valAt pb.gen u) := by
  classical
  let x := fun s : K →ₐ[ℚ] ℂ => s (valAt pb.gen u)
  have ht : ∀ k : ℕ, (tr m u k : ℂ) = ∑ s, x s ^ k := by
    intro k
    have hh := congrArg (algebraMap ℚ ℂ) (trace_eq pb hd hx u hu k)
    rw [map_intCast,trace_eq_sum_embeddings ℂ] at hh
    simpa only [map_pow,x] using hh
  have hc : Fintype.card (K →ₐ[ℚ] ℂ) = 23 := by rw [AlgHom.card,pb.finrank,hd]
  apply (algebraMap ℚ ℂ).injective
  rw [map_intCast,map_neg, Algebra.norm_eq_prod_embeddings ℚ ℂ]
  exact coeff_matches_prod hn x ht hc

theorem norm_value (pb : PowerBasis ℚ K) (hd : pb.dim = 23)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^23 = m)
    (u : List ℤ) (hu : u.length ≤ 23)
    (hv : (List.range 23).all (checkEq m u) = true) :
    cf m u 23 = - Algebra.norm ℤ (valAt b u) := by
  have hx : pb.gen^23 = m := by
    rw [hgen,RingOfIntegers.coe_eq_algebraMap, ← map_pow,hb,map_intCast]
  have hc := norm_coefficient pb hd hx u hu hv
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_neg, Algebra.coe_norm_int, RingOfIntegers.coe_eq_algebraMap, valAt_map]
  rw [hgen,RingOfIntegers.coe_eq_algebraMap] at hc
  exact hc

open Polynomial

def radicand (v : ℕ) : ℤ := 2*5^v

theorem pureBasis (hd : Module.finrank ℚ K = 23) {v : ℕ} {x : 𝓞 K}
    (hx : x^23 = (radicand v : 𝓞 K)) :
    ∃ pb : PowerBasis ℚ K, pb.dim = 23 ∧ pb.gen = (x:K) := by
  have hi : Irreducible (X^23 - C (radicand v : ℚ)) := by
    apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 23)
    intro b hb
    have hval := congrArg (padicValRat 2) hb
    have htwo : padicValRat 2 (2:ℚ) = 1 := by
      simpa using padicValRat.self (p := 2) (by decide)
    have hfive : padicValRat 2 (5:ℚ) = 0 := by
      rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
        multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
      rfl
    simp only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at hval
    rw [padicValRat.pow, padicValRat.mul (by norm_num : (2:ℚ) ≠ 0)
      (by positivity : (5:ℚ)^v ≠ 0),padicValRat.pow,htwo,hfive] at hval
    simp only [mul_zero,add_zero] at hval
    omega
  let f := X^23 - C (radicand v : ℚ)
  let : Fact (Irreducible f) := ⟨hi⟩
  let pb := AdjoinRoot.powerBasis hi.ne_zero
  have hpd : pb.dim = 23 := (AdjoinRoot.powerBasis_dim hi.ne_zero).trans (natDegree_X_pow_sub_C _)
  have hmon : f.Monic := monic_X_pow_sub_C _ (by decide)
  have he : minpoly ℚ pb.gen = f := by
    rw [show pb.gen = AdjoinRoot.root f from AdjoinRoot.powerBasis_gen _]
    have h := AdjoinRoot.minpoly_root hi.ne_zero
    rw [hmon.leadingCoeff,inv_one,C_1,mul_one] at h
    exact h
  have hh : aeval (x:K) (minpoly ℚ pb.gen) = 0 := by
    rw [he, show f = X^23 - C (radicand v : ℚ) from rfl,map_sub,map_pow,aeval_X,aeval_C,
      map_intCast, RingOfIntegers.coe_eq_algebraMap, ← map_pow,hx,map_intCast,sub_self]
  let j := pb.lift (x:K) hh
  have hfd : Module.finrank ℚ (AdjoinRoot f) = Module.finrank ℚ K := by
    rw [pb.finrank,hpd,hd]
  have hinj : Function.Injective j := j.toRingHom.injective
  have hs : Function.Surjective j :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfd (f:=j.toLinearMap)).mp hinj
  let e := AlgEquiv.ofBijective j ⟨hinj,hs⟩
  refine ⟨pb.map e, (pb.map_dim e).trans hpd, ?_⟩
  rw [PowerBasis.map_gen]
  exact pb.lift_gen (x:K) hh

/-- Clear a common power of 5 in the scaled basis. -/
def weighted (v : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, a::p => (5^(v-v*i/23)*a)::weighted v (i+1) p

theorem weighted_dvd {v : ℕ} {x : 𝓞 K} (hx : x^23 = (radicand v : 𝓞 K))
    (i : ℕ) (p : List ℤ) : (5:𝓞 K)^v ∣ x^i * valAt x (weighted v i p) := by
  induction p generalizing i with
  | nil => simp [weighted,valAt]
  | cons a p ih =>
    rw [weighted,valAt,mul_add,←mul_assoc (x^i) x,←pow_succ]
    refine dvd_add ?_ (ih (i+1))
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,←mul_assoc]
    apply dvd_mul_of_dvd_left
    simp only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at hx
    rw [← IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 23 ≠ 0),
      mul_pow, ←pow_mul, ←pow_mul, mul_comm i 23, pow_mul x, hx, mul_pow, ←pow_mul,
      ←pow_mul, mul_assoc, ←pow_add]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

end Fermat523.D23.Certificate

namespace Fermat523.D23.Certificate
open NumberField Ideal Fermat511.NormCert
open scoped nonZeroDivisors

abbrev Row := ℕ × List ℤ

def valid (v : ℕ) (row : Row) : Bool :=
  let a := weighted v 0 row.2
  let m := radicand v
  decide (a.length ≤ 23) && decide (0 < row.1) &&
    (cf m a 23).natAbs == (5^v)^23 * row.1 &&
    (List.range 23).all (checkEq m a)

def productRows (v : ℕ) : List Row → List ℤ
  | [] => [1]
  | u::us => fold (radicand v) (times (weighted v 0 u.2) (productRows v us))

/-- For a unique seventeenth root it suffices to test one integer evaluation.
    Otherwise the product of the eligible rows must vanish on every root. -/
def covers (v p q : ℕ) (r : ℤ) (rows : List Row) : Bool :=
  let s := rows.filter fun u => decide (u.1 < q^2)
  if (q-1).Coprime 23 then
    (r^23 - radicand v) % (p:ℤ) == 0 &&
      s.any fun u => atInt (weighted v 0 u.2) r % (p:ℤ) == 0
  else
    (productRows v s).all fun c => c % (p:ℤ) == 0

variable {F : Type*} [Field F] {v : ℕ}

theorem factor_zero {x : F} (hx : x^23 = radicand v) {rows : List Row}
    (hz : valAt x (productRows v rows) = 0) :
    ∃ u ∈ rows, valAt x (weighted v 0 u.2) = 0 := by
  induction rows with
  | nil => simp [productRows,valAt] at hz
  | cons u us ih =>
    rw [productRows,valAt_reduce hx,valAt_times] at hz
    rcases mul_eq_zero.mp hz with h|h
    · exact ⟨u,List.mem_cons_self,h⟩
    obtain ⟨z,hz,he⟩ := ih h
    exact ⟨z,List.mem_cons_of_mem _ hz,he⟩

theorem inj23 [Fintype F] (hc : (Fintype.card F - 1).Coprime 23) :
    Function.Injective (fun x : F => x^23) := by
  intro a b h
  change a^23 = b^23 at h
  by_cases ha : a = 0
  · rw [ha,zero_pow (by decide : 23 ≠ 0)] at h
    exact ha.trans (eq_zero_of_pow_eq_zero h.symm).symm
  by_cases hb : b = 0
  · rw [hb,zero_pow (by decide : 23 ≠ 0)] at h
    exact (eq_zero_of_pow_eq_zero h).trans hb.symm
  have hU : (Nat.card Fˣ).Coprime 23 := by rwa [Nat.card_units,Nat.card_eq_fintype_card]
  exact congrArg Units.val (hU.pow_left_bijective.injective
    (show Units.mk0 a ha ^ 23 = Units.mk0 b hb ^ 23 from Units.ext h))

theorem covers_sound [Fintype F] {p : ℕ} [CharP F p] {x : F}
    (hx : x^23 = radicand v) {r : ℤ} {rows : List Row}
    (hc : covers v p (Fintype.card F) r rows = true) :
    ∃ u ∈ rows, u.1 < (Fintype.card F)^2 ∧ valAt x (weighted v 0 u.2) = 0 := by
  let s := rows.filter fun u => decide (u.1 < (Fintype.card F)^2)
  suffices ∃ u ∈ s, valAt x (weighted v 0 u.2) = 0 by
    obtain ⟨u,hu,hz⟩ := this
    have hh := List.mem_filter.mp hu
    exact ⟨u,hh.1,of_decide_eq_true hh.2,hz⟩
  unfold covers at hc
  dsimp only at hc
  split at hc
  next h =>
    simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at hc
    have hr := (CharP.intCast_eq_zero_iff F p _).mpr (Int.dvd_of_emod_eq_zero hc.1)
    rw [Int.cast_sub,Int.cast_pow,sub_eq_zero] at hr
    obtain ⟨u,hu,he⟩ := hc.2
    exact ⟨u,hu,vanishing_at (inj23 h (hx.trans hr.symm)) he⟩
  next =>
    exact factor_zero hx (vanishing_coeffs x hc)

def table (v p : ℕ) (r : ℤ) (rows : List Row) : Bool :=
  rows.all (valid v) && (List.range 11).all fun i =>
    decide (8065580297779646753 < p^(i+1)) || covers v p (p^(i+1)) r rows

def Checked (v p : ℕ) : Prop := ∃ r rows, table v p r rows = true

end Fermat523.D23.Certificate
