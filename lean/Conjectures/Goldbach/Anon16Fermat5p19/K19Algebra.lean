import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.Anon16Fermat5p19.K19Base
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Fermat519.Field
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
variable {K : Type*} [Field K] [NumberField K]

theorem principal_of_small_element {I : Ideal (𝓞 K)} (a : 𝓞 K) (ha : a ∈ I)
    (hpos : 0 < (Algebra.norm ℤ a).natAbs)
    (hsmall : (Algebra.norm ℤ a).natAbs ≤ I.absNorm) : Submodule.IsPrincipal I := by
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr ha)
  have heq : (Algebra.norm ℤ a).natAbs = I.absNorm * J.absNorm := by
    rw [← Ideal.absNorm_span_singleton, hJ, map_mul]
  have hi : 0 < I.absNorm := lt_of_lt_of_le hpos hsmall
  have hj : 0 < J.absNorm := Nat.pos_of_ne_zero (by
    intro h
    rw [heq, h, mul_zero] at hpos
    exact (lt_irrefl _ hpos))
  have hup : J.absNorm ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ hi
    rw [← heq,mul_one]
    exact hsmall
  have htop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp (by omega)
  rw [htop, ← Ideal.one_eq_top, mul_one] at hJ
  exact ⟨a,hJ.symm⟩


end Fermat519.Field

namespace Fermat519.NormCert
open Finset
variable {σ A : Type*} [Fintype σ] [Field A] [CharZero A]

noncomputable def signed (x : σ → A) (k : ℕ) : A :=
  (-1)^k * MvPolynomial.eval x (MvPolynomial.esymm σ A k)

theorem unsigned_newton (x : σ → A) (k : ℕ) :
    (k:A) * MvPolynomial.eval x (MvPolynomial.esymm σ A k) =
    (-1)^(k+1) * ∑ i ∈ range k, signed x i * ∑ j, (x j)^(k-i) := by
  classical
  have h := congrArg (MvPolynomial.eval x) (MvPolynomial.mul_esymm_eq_sum σ A k)
  simp only [map_mul, map_pow, map_natCast, map_neg, map_one, map_sum,
    MvPolynomial.psum, MvPolynomial.eval_X] at h
  rw [h, Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [lt_self_iff_false,ite_false,add_zero]
  congr 1
  refine sum_congr rfl ?_
  intro i hi
  simp only [signed,ite_eq_left (mem_range.mp hi)]

theorem signed_newton (x : σ → A) (k : ℕ) :
    (k:A) * signed x k = -(∑ i ∈ range k, signed x i * ∑ j, (x j)^(k-i)) := by
  rw [signed, mul_left_comm, unsigned_newton, ← mul_assoc, pow_succ]
  rw [← mul_assoc,← mul_pow]
  simp <;> ring

theorem newtonRec {a : List ℤ} (h : (List.range 19).all (newtonOk a) = true)
    (k : ℕ) (hpos : 0 < k) (hk : k ≤ 19) :
    (k:ℤ) * coeff a k = -(∑ i ∈ range k, coeff a i * directTrace a (k-i)) := by
  cases k with
  | zero => omega
  | succ k =>
    have hv := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
    simp only [newtonOk, beq_iff_eq, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range] at hv
    exact eq_neg_of_add_eq_zero_left hv

theorem coeff_matches {a : List ℤ} (h : (List.range 19).all (newtonOk a) = true)
    (x : σ → A) (ht : ∀ d : ℕ, (directTrace a d : A) = ∑ j, x j ^ d)
    (k : ℕ) (hk : k ≤ 19) :
    (coeff a k : A) = signed x k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hz : k = 0
    · subst k
      have h0 : coeff a 0 = 1 := by rfl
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

theorem coeff_matches_prod {a : List ℤ} (h : (List.range 19).all (newtonOk a) = true)
    (x : σ → A) (ht : ∀ d : ℕ, (directTrace a d : A) = ∑ j, x j ^ d)
    (hc : Fintype.card σ = 19) : (coeff a 19 : A) = -(∏ j, x j) := by
  classical
  rw [coeff_matches h x ht _ (le_refl _),signed,MvPolynomial.esymm]
  have hp : powersetCard 19 (univ : Finset σ) = {univ} := by
    simpa only [card_univ,hc] using powersetCard_self (univ : Finset σ)
  rw [hp,sum_singleton, map_prod]
  simp <;> ring

end Fermat519.NormCert

namespace Fermat519.NormCert

variable {R S : Type*} [CommRing R] [CommRing S]

def valAt (x : R) : List ℤ → R
  | [] => 0
  | a::u => (a:R) + x * valAt x u

theorem valAt_map (h : R →+* S) (x : R) (u : List ℤ) :
    h (valAt x u) = valAt (h x) u := by
  induction u with
  | nil => simp [valAt]
  | cons a u ih => simp only [valAt, map_add, map_mul, map_intCast, ih]

theorem valAt_int (x : ℤ) (u : List ℤ) : valAt x u = atInt u x := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [valAt, atInt, ih]

theorem valAt_plus (x : R) (u v : List ℤ) :
    valAt x (plus u v) = valAt x u + valAt x v := by
  induction u generalizing v with
  | nil => simp [plus,valAt]
  | cons a u ih =>
    cases v with
    | nil => simp [plus,valAt]
    | cons b v =>
      rw [plus, valAt, valAt, valAt, ih, Int.cast_add]
      ring

theorem valAt_scale (x : R) (c : ℤ) (u : List ℤ) :
    valAt x (u.map (c * ·)) = (c:R) * valAt x u := by
  induction u with
  | nil => simp [valAt]
  | cons a u ih =>
    rw [List.map_cons, valAt, valAt, ih, Int.cast_mul]
    ring

theorem valAt_times (x : R) (u v : List ℤ) :
    valAt x (times u v) = valAt x u * valAt x v := by
  induction u with
  | nil => simp [times,valAt]
  | cons a u ih =>
    rw [times, valAt_plus, valAt_scale, valAt, valAt, ih, Int.cast_zero]
    ring

theorem valAt_append (x : R) (u v : List ℤ) :
    valAt x (u ++ v) = valAt x u + x ^ u.length * valAt x v := by
  induction u with
  | nil => simp [valAt]
  | cons a u ih =>
    rw [List.cons_append, valAt, ih, valAt, List.length_cons, pow_succ]
    ring

theorem valAt_reduce {x : R} (hx : x^19 = 2) (v : List ℤ) :
    valAt x (reduceOnce v) = valAt x v := by
  rw [reduceOnce,valAt_plus,valAt_scale]
  have h := valAt_append x (v.take 19) (v.drop 19)
  rw [List.take_append_drop] at h
  by_cases hc : 19 ≤ v.length
  · rw [List.length_take_of_le hc,hx] at h
    simpa using h.symm
  · rw [List.drop_eq_nil_of_le (by omega),valAt,mul_zero,add_zero] at h ⊢
    exact h.symm

theorem one_factor {x : R} [IsDomain R] (hx : x^19 = 2) {ts : List (ℕ × List ℤ)}
    (hz : valAt x (allProd ts) = 0) : ∃ u ∈ ts, valAt x u.2 = 0 := by
  induction ts with
  | nil => simp [valAt,allProd] at hz
  | cons u ts ih =>
    rw [allProd,valAt_reduce hx,valAt_times] at hz
    rcases mul_eq_zero.mp hz with h|h
    · exact ⟨u,List.mem_cons_self,h⟩
    · obtain ⟨v,hv,hh⟩ := ih h
      exact ⟨v,List.mem_cons_of_mem _ hv,hh⟩

variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [CharP F p]

theorem vanishing_coeffs (x : F) {a : List ℤ}
    (h : a.all (fun c => c % (p : ℤ) == 0) = true) : valAt x a = 0 := by
  induction a with
  | nil => rfl
  | cons c v ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hc := (CharP.intCast_eq_zero_iff F p c).mpr (Int.dvd_of_emod_eq_zero h.1)
    simp only [valAt,ih h.2, hc, mul_zero, add_zero]

theorem vanishing_at {x : F} {u : List ℤ} {a : ℤ} (hx : x = (a : F))
    (hz : atInt u a % (p : ℤ) = 0) : valAt x u = 0 := by
  have hm := valAt_map (Int.castRingHom F) a u
  rw [valAt_int] at hm
  rw [hx,←show ((atInt u a : ℤ):F) = valAt (a:F) u from hm]
  exact (CharP.intCast_eq_zero_iff F p _).mpr (Int.dvd_of_emod_eq_zero hz)

theorem covered_root {x : F} (hx : x ^ 19 = 2) {us : List (ℕ × List ℤ)}
    (hc : rootCheck p (Fintype.card F) us = true) :
    ∃ u ∈ us, u.1 ≤ Fintype.card F ∧ valAt x u.2 = 0 := by
  let q := Fintype.card F
  let ts := us.filter (fun u => decide (u.1 ≤ q))
  suffices hs : ∃ u ∈ ts, valAt x u.2 = 0 by
    obtain ⟨u,hu,hz⟩ := hs
    have hh := List.mem_filter.mp hu
    exact ⟨u,hh.1,of_decide_eq_true hh.2,hz⟩
  unfold rootCheck at hc
  dsimp only at hc
  have hp := CharP.char_is_prime F p
  by_cases h2 : p = 2
  · simp only [h2,beq_self_eq_true,if_true,List.any_eq_true,beq_iff_eq] at hc
    obtain ⟨u,hu,hv⟩ := hc
    have hh : x^19 = 0 := by rw [hx]; simpa [h2] using CharP.cast_eq_zero F p
    have hx0 : x = 0 := eq_zero_of_pow_eq_zero hh
    exact ⟨u,hu,vanishing_at (p:=p) (a:=0) (by simp [hx0]) (by simpa [h2] using hv)⟩
  have hn : x ≠ 0 := by
    intro hz
    have hzero : ((2:ℕ):F) = 0 := by simpa [hz] using hx.symm
    have hv := (CharP.cast_eq_zero_iff F p 2).mp hzero
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hv)
  have hpw : x^(q-1) = 1 := FiniteField.pow_card_sub_one_eq_one x hn
  simp only [beq_iff_eq, if_neg h2] at hc
  by_cases hdiv : (q-1) % 19 = 0
  · rw [if_pos (show (Fintype.card F-1) % 19 = 0 from hdiv)] at hc
    have hcast : ((2^((q-1)/19):ℕ):F) = ((1:ℕ):F) := by
      rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,←hx,←pow_mul,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv),hpw]
    have hr := (CharP.cast_eq_iff_mod_eq F p).mp hcast
    rw [Nat.mod_eq_of_lt hp.one_lt] at hr
    have hv : (allProd ts).all (fun c => c % (p : ℤ) == 0) = true := by
      rw [Bool.or_eq_true] at hc
      rcases hc with hn1 | hgood
      · change (2 ^ ((q-1)/19) % p != 1) = true at hn1
        simp [hr] at hn1
      · exact hgood
    exact one_factor hx (vanishing_coeffs x hv)
  · rw [if_neg (show ¬(Fintype.card F-1) % 19 = 0 from hdiv)] at hc
    simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at hc
    let k := ((List.range 19).find? (fun i => (1+i*(q-1)) % 19 == 0)).getD 0
    let e := (1+k*(q-1))/19
    have he : 19*e = 1+k*(q-1) := hc.1
    have hr : x = (((2^e % p:ℕ):ℤ):F) := by
      rw [Int.cast_natCast]
      have hcast : ((2^e % p:ℕ):F) = ((2^e:ℕ):F) :=
        (CharP.cast_eq_iff_mod_eq F p).mpr (Nat.mod_mod _ _)
      rw [hcast,Nat.cast_pow,Nat.cast_ofNat,←hx,←pow_mul,he,pow_add,pow_one,
        mul_comm k,pow_mul,hpw,one_pow,mul_one]
    obtain ⟨u,hu,hv⟩ := hc.2
    exact ⟨u,hu,vanishing_at hr hv⟩

end Fermat519.NormCert

section
namespace Fermat519.NormCert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem pb_minpoly (pb : PowerBasis ℚ K) (hd : pb.dim = 19)
    (hx : pb.gen^19 = 2) : minpoly ℚ pb.gen = X^19 - C 2 := by
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
  · apply minpoly.dvd
    rw [map_sub,map_pow,aeval_X,hx,aeval_C,map_ofNat,sub_self]
  · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]

theorem pb_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 19)
    (hx : pb.gen^19 = 2) : Algebra.discr ℚ pb.basis = -(19^19*2^18) := by
  have hm := pb_minpoly pb hd hx
  have hg : Algebra.norm ℚ pb.gen = 2 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm,hd,
      coeff_sub,coeff_X_pow,coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,hm,derivative_sub,derivative_C,
    sub_zero,derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X,
    map_mul,Algebra.norm_natCast,map_pow,hg,pb.finrank,hd]
  norm_num

theorem discr_of_int {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → 𝓞 K) :
    (Algebra.discr ℤ w : ℚ) = Algebra.discr ℚ (fun i => (w i:K)) := by
  have h : (Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ w) =
      Algebra.traceMatrix ℚ (fun i => (w i:K)) := by
    ext i j
    change ((Algebra.traceMatrix ℤ w i j : ℤ) : ℚ) = _
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.coe_trace_int,
      RingOfIntegers.coe_eq_algebraMap, map_mul]
  exact (RingHom.map_det (Int.castRingHom ℚ) _).trans (congrArg Matrix.det h)

theorem field_discr_bound (pb : PowerBasis ℚ K) (hd : pb.dim = 19)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^19=2) :
    |discr K| ≤ 19^19 * 2^18 := by
  have hx : pb.gen^19 = 2 := by
    rw [hgen,RingOfIntegers.coe_eq_algebraMap, ←map_pow,hb,map_ofNat]
  let w : Fin pb.dim → 𝓞 K := fun i => b^i.val
  have hw : (fun i => (w i:K)) = pb.basis := by
    funext i
    rw [pb.basis_eq_pow,hgen]
    simp only [w, RingOfIntegers.coe_eq_algebraMap,map_pow]
  let E := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans pb.finrank)
  have hk : Algebra.discr ℤ w = -(19^19*2^18) := by
    apply Int.cast_injective (α := ℚ)
    rw [discr_of_int,hw,pb_discr pb hd hx]
    norm_num
  have h := Algebra.discr_of_matrix_vecMul E (E.toMatrix w)
  rw [E.toMatrix_map_vecMul,discr_eq_discr K E,hk] at h
  apply Int.le_of_dvd (by norm_num)
  rw [abs_dvd,←dvd_neg,h]
  exact dvd_mul_left _ _

end Fermat519.NormCert

end

section
namespace Fermat519.NormCert
open NumberField Polynomial

noncomputable def binomial : ℚ[X] := X^19 - C 2

theorem integral_generator {R : Type*} [CommRing R] {x : R} (hx : x^19=2) :
    IsIntegral ℤ x := by
  refine IsIntegral.of_pow (n:=19) (by decide) ?_
  rw [hx]
  exact isIntegral_natCast 2

theorem binomial_irred : Irreducible binomial := by
  apply irreducible_X_pow_sub_C_of_prime (show Nat.Prime 19 by decide)
  intro r hr
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (integral_generator hr)
  rw [←ha,←map_pow] at hr
  have ht : a^19 = 2 := by
    apply (IsFractionRing.injective ℤ ℚ)
    rw [map_ofNat,hr]
  have hab : a.natAbs^19 = 2 := by
    rw [←Int.natAbs_pow,ht]; rfl
  rcases le_or_gt a.natAbs 1 with h|h
  · have hh := Nat.pow_le_pow_left h 19
    rw [hab] at hh
    exact (by decide : ¬ (2:ℕ) ≤ 1^19) hh
  · have hh := Nat.pow_le_pow_left (show 2 ≤ a.natAbs from h) 19
    omega

instance instBinomial : Fact (Irreducible binomial) := ⟨binomial_irred⟩

noncomputable def genBasis := AdjoinRoot.powerBasis binomial_irred.ne_zero

theorem genBasis_dim : genBasis.dim = 19 := by
  rw [genBasis, AdjoinRoot.powerBasis_dim, binomial, natDegree_X_pow_sub_C]

theorem root_pow : (AdjoinRoot.root binomial)^19 = 2 := by
  have he : aeval (AdjoinRoot.root binomial) (X^19 - C (2:ℚ)) = 0 :=
    (AdjoinRoot.aeval_eq binomial).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,aeval_X,aeval_C,map_ofNat] at he
  exact sub_eq_zero.mp he

noncomputable def theta : 𝓞 (AdjoinRoot binomial) :=
  ⟨AdjoinRoot.root binomial,integral_generator root_pow⟩

theorem theta_pow : theta^19 = 2 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_pow, map_ofNat]
  exact root_pow

theorem genBasis_gen : genBasis.gen = (theta:AdjoinRoot binomial) := by
  exact AdjoinRoot.powerBasis_gen binomial_irred.ne_zero

theorem root_discr_bound :
    |discr (AdjoinRoot binomial)| ≤ 19^19 * 2^18 :=
  field_discr_bound genBasis genBasis_dim theta genBasis_gen theta_pow

end Fermat519.NormCert

end

namespace Fermat519.NormCert
open NumberField

theorem plus_length (u v : List ℤ) :
    (plus u v).length ≤ max u.length v.length := by
  induction u generalizing v with
  | nil => simp [plus]
  | cons c u ih =>
    cases v with
    | nil => simp [plus]
    | cons d v =>
      simp only [plus,List.length_cons]
      have := ih v
      omega

theorem times_length (u v : List ℤ) :
    (times u v).length ≤ u.length + v.length := by
  induction u with
  | nil => simp [times]
  | cons c u ih =>
    rw [times]
    apply le_trans (plus_length _ _)
    simp only [List.length_map, List.length_cons]
    omega

theorem reps_length {u : List ℤ} (hu : u.length ≤ 19) (k : ℕ) :
    (reps u k).length ≤ 19 := by
  induction k with
  | zero => simp [reps]
  | succ k ih =>
    rw [reps,reduceOnce]
    refine le_trans (plus_length _ _) ?_
    simp only [List.length_map, List.length_drop, List.length_take]
    have := times_length u (reps u k)
    omega

theorem reps_val {R : Type*} [CommRing R] {x : R} (hx : x^19=2) (u : List ℤ) (k : ℕ) :
    valAt x (reps u k) = (valAt x u)^k := by
  induction k with
  | zero => simp [reps,valAt]
  | succ k ih => rw [reps,valAt_reduce hx,valAt_times,ih,pow_succ']


private theorem mass_cons (x : ℤ) (u : List ℤ) :
    mass (x :: u) = x.natAbs + mass u := by simp [mass]

private theorem mass_plus (u v : List ℤ) :
    mass (plus u v) ≤ mass u + mass v := by
  induction u generalizing v with
  | nil => simp [plus,mass]
  | cons x u ih =>
    cases v with
    | nil => simp [plus,mass]
    | cons y v =>
      simp only [plus,mass_cons]
      have := ih v
      have := Int.natAbs_add_le x y
      omega

private theorem mass_scale (x : ℤ) (u : List ℤ) :
    mass (u.map (x * ·)) = x.natAbs * mass u := by
  induction u with
  | nil => simp [mass]
  | cons y u ih =>
    simp only [List.map_cons,mass_cons,Int.natAbs_mul,ih,Nat.mul_add]

private theorem mass_times (u v : List ℤ) :
    mass (times u v) ≤ mass u * mass v := by
  induction u with
  | nil => simp [times,mass]
  | cons x u ih =>
    rw [times]
    apply le_trans (mass_plus _ _)
    rw [mass_cons,mass_cons,mass_scale,add_mul]
    omega

private theorem mass_reduce (u : List ℤ) :
    mass (reduceOnce u) ≤ 2*mass u := by
  unfold reduceOnce
  apply le_trans (mass_plus _ _)
  rw [mass_scale,show (2:ℤ).natAbs = 2 by decide]
  have he : mass (u.take 19) + mass (u.drop 19) = mass u := by
    unfold mass
    rw [← List.sum_append,←List.map_append,List.take_append_drop]
  omega

private theorem mass_reps (u : List ℤ) (hu : mass u ≤ 8192) (k : ℕ) :
    mass (reps u k) ≤ 16384 ^ k := by
  induction k with
  | zero => simp [mass,reps]
  | succ k ih =>
    rw [reps]
    apply le_trans (mass_reduce _)
    have h := Nat.mul_le_mul hu ih
    have ht := (mass_times u (reps u k)).trans h
    rw [pow_succ]
    omega

private theorem atInt_bound (u : List ℤ) (k : ℕ) (h : u.length ≤ k+1) :
    (atInt u radix).natAbs ≤ mass u * radix.natAbs^k := by
  induction u generalizing k with
  | nil => simp [atInt,mass]
  | cons x u ih =>
    cases k with
    | zero =>
      have hu : u = [] := List.length_eq_zero_iff.mp (by simpa using h)
      simp [hu,atInt,mass]
    | succ k =>
      have he : atInt (x::u) radix = x + radix * atInt u radix := rfl
      rw [he,mass_cons, Nat.add_mul]
      apply le_trans (Int.natAbs_add_le _ _)
      apply Nat.add_le_add
      · exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < radix.natAbs))
      · rw [Int.natAbs_mul,pow_succ',←mul_assoc,mul_comm (mass u),mul_assoc]
        exact Nat.mul_le_mul_left _ (ih k (Nat.le_of_succ_le_succ h))

private theorem center_of_mod {a b m : ℤ} (h : a ≡ b [ZMOD m]) (hb : 2 * (b.natAbs : ℤ) < m) :
    center m a = b := by
  unfold center
  rw [show (a+m/2) % m=(b+m/2) % m from h.add_right (m/2),
      Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem atInt_reps (a : List ℤ) (k : ℕ) :
    atInt a radix ^ k ≡ atInt (reps a k) radix [ZMOD sep] := by
  have hn : (sep.toNat:ℤ) = sep := Int.toNat_of_nonneg (by decide)
  let x : ZMod sep.toNat := radix
  have hx : x^19 = 2 := by
    have he : ((sep:ℤ) : ZMod sep.toNat) = 0 := by
      rw [← hn,Int.cast_natCast,ZMod.natCast_self]
    unfold sep at he
    rw [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at he
    exact sub_eq_zero.mp he
  rw [← hn, ← ZMod.intCast_eq_intCast_iff]
  have hm : ∀ u : List ℤ, ((atInt u radix:ℤ) : ZMod sep.toNat) = valAt x u := by
    intro u
    have h := valAt_map (Int.castRingHom (ZMod sep.toNat)) radix u
    rw [valAt_int] at h
    exact h
  rw [Int.cast_pow,hm,hm,reps_val hx]

private theorem center_head (u : List ℤ) (h : mass u ≤ 16384^19) :
    center radix (atInt u radix) = u.headD 0 := by
  cases u with
  | nil => decide
  | cons x u =>
    rw [mass_cons] at h
    apply center_of_mod
    · exact Int.add_mul_emod_self_left x radix (atInt u radix)
    · have ht : 2 * ((16384:ℤ)^19) < radix := by decide
      simp only [List.headD_cons]
      norm_num at h ht
      omega

private theorem trace_fast (u : List ℤ) (hu : u.length ≤ 19) (k : ℕ) :
    directTrace u k = 19 * (reps u k).headD 0 := by
  unfold directTrace
  split_ifs with h
  · have hl : mass (reps u k) ≤ 16384^19 := (mass_reps u h.2 k).trans
      (Nat.pow_le_pow_right (by decide) h.1)
    have he : (atInt (reps u k) radix).natAbs ≤ 16384^19 * radix.natAbs^18 :=
      (atInt_bound (reps u k) 18 (reps_length hu k)).trans (Nat.mul_le_mul_right _ hl)
    have hh : 2 * (((16384^19 * radix.natAbs^18):ℕ):ℤ) < sep := by decide
    rw [center_of_mod (atInt_reps u k) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
         (Int.ofNat_le.mpr he) (by decide : (0:ℤ) ≤ 2)) hh),center_head _ hl]
  · rfl


variable {K : Type*} [Field K] [NumberField K]

theorem power_trace_zero (pb : PowerBasis ℚ K) (hd : pb.dim = 19) (hx : pb.gen^19 = 2)
    (k : ℕ) (hk : 0 < k) (hu : k < 19) :
    Algebra.trace ℚ K (pb.gen^k) = 0 := by
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,pb.basis_eq_pow,←pow_add]
  by_cases hb : k + i.val < 19
  · let j : Fin pb.dim := ⟨k+i.val,by omega⟩
    have hn : j ≠ i := by
      intro h
      have hh : k+i.val = i.val := congrArg Fin.val h
      omega
    have he : pb.gen^(k+i.val) = pb.basis j := (pb.basis_eq_pow j).symm
    rw [he, Module.Basis.repr_self_apply, ite_eq_right hn]
  · let j : Fin pb.dim := ⟨k+i.val-19,by omega⟩
    have hn : j ≠ i := by
      intro h
      have hh : k+i.val-19 = i.val := congrArg Fin.val h
      omega
    have he : pb.gen^(k+i.val) = pb.basis j + pb.basis j := by
      rw [show k + i.val = 19 + j.val by dsimp [j]; omega, pow_add, hx,
          two_mul, pb.basis_eq_pow]
    rw [he, map_add, Finsupp.add_apply, Module.Basis.repr_self_apply, ite_eq_right hn,add_zero]

theorem tail_trace_zero (pb : PowerBasis ℚ K) (hd : pb.dim = 19) (hx : pb.gen^19 = 2)
    (u : List ℤ) (k : ℕ) (hk : 0 < k) (hu : k + u.length ≤ 19) :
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

theorem val_trace (pb : PowerBasis ℚ K) (hd : pb.dim = 19) (hx : pb.gen^19 = 2)
    (u : List ℤ) (hu : u.length ≤ 19) :
    Algebra.trace ℚ K (valAt pb.gen u) = ((19 * u.headD 0 : ℤ) : ℚ) := by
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

theorem trace_eq (pb : PowerBasis ℚ K) (hd : pb.dim = 19) (hx : pb.gen^19 = 2)
    (u : List ℤ) (hu : u.length ≤ 19) (k : ℕ) :
    (directTrace u k : ℚ) = Algebra.trace ℚ K ((valAt pb.gen u)^k) := by
  rw [← reps_val hx, val_trace pb hd hx _ (reps_length hu k), trace_fast u hu k]

end Fermat519.NormCert

namespace Fermat519.NormCert

theorem run_prime {k p : ℕ} {ds : List ℕ} (ok : compositeRun k ds = true)
    (hp : p.Prime) (h : k ≤ p) : k + ds.length ≤ p := by
  induction ds generalizing k with
  | nil => simpa
  | cons d ds ih =>
    simp only [compositeRun, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    have hn : k ≠ p := by
      intro hkp
      subst k
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero ok.1.2) with he|he <;> omega
    have hv := ih ok.2 (by omega)
    simp only [List.length_cons]
    omega

theorem powers_sound {p q n : ℕ} {us : List (ℕ × List ℤ)} (hp : p.Prime)
    (ok : checkPowers p q us n = true) (f : ℕ) (hb : q*p^f ≤ 8191) :
    rootCheck p (q*p^f) us = true := by
  induction n generalizing q f with
  | zero =>
    have hh := Nat.le_mul_of_pos_right q (Nat.pow_pos (n:=f) hp.pos)
    simp only [checkPowers, decide_eq_true_eq] at ok
    omega
  | succ n ih =>
    have hh := Nat.le_mul_of_pos_right q (Nat.pow_pos (n:=f) hp.pos)
    simp only [checkPowers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with hh'|⟨hr,ht⟩
    · omega
    cases f with
    | zero => simpa using hr
    | succ f =>
      rw [pow_succ', ← mul_assoc] at hb ⊢
      exact ih ht f hb

def Covered (lo hi : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → lo ≤ p → p < hi → ∀ f : ℕ, p^(f+1) ≤ 8191 →
    ∃ us : List (ℕ × List ℤ), us.length ≤ 19 ∧
      (∀ u ∈ us, validNorm u = true) ∧ rootCheck p (p^(f+1)) us = true

theorem rows_sound {a b : ℕ} {rs : List (ℕ × List ℕ × List (ℕ × List ℤ))}
    (ok : rowsOK a b rs = true) : Covered a b := by
  intro p hp hl hu f hf
  induction rs generalizing a with
  | nil =>
    simp only [rowsOK, beq_iff_eq] at ok
    omega
  | cons r rs ih =>
    obtain ⟨r,ds,us⟩ := r
    simp only [rowsOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl, hds⟩,hlen⟩,hvs⟩,hpow⟩,htail⟩ := ok
    by_cases he : r = p
    · subst r
      refine ⟨us, hlen, List.all_eq_true.mp hvs, ?_⟩
      rw [pow_succ'] at hf ⊢
      exact powers_sound hp hpow f hf
    · exact ih htail (run_prime hds hp (by omega))

theorem Covered.join {a b c : ℕ} (u : Covered a b) (v : Covered b c) : Covered a c := by
  intro p hp hl hu
  by_cases h : p < b
  · exact u p hp hl h
  · exact v p hp (by omega) hu


end Fermat519.NormCert

namespace Fermat519.NormCert
open NumberField
variable {K : Type*} [Field K] [NumberField K]

theorem norm_coefficient (pb : PowerBasis ℚ K) (hd : pb.dim = 19)
    (hx : pb.gen^19 = 2) (u : List ℤ) (hu : u.length ≤ 19)
    (hn : (List.range 19).all (newtonOk u) = true) :
    (coeff u 19 : ℚ) = - Algebra.norm ℚ (valAt pb.gen u) := by
  classical
  let x := fun s : K →ₐ[ℚ] ℂ => s (valAt pb.gen u)
  have ht : ∀ k : ℕ, (directTrace u k : ℂ) = ∑ s, x s ^ k := by
    intro k
    have hh := congrArg (algebraMap ℚ ℂ) (trace_eq pb hd hx u hu k)
    rw [map_intCast,trace_eq_sum_embeddings ℂ] at hh
    simpa only [map_pow,x] using hh
  have hc : Fintype.card (K →ₐ[ℚ] ℂ) = 19 := by rw [AlgHom.card,pb.finrank,hd]
  apply (algebraMap ℚ ℂ).injective
  rw [map_intCast,map_neg, Algebra.norm_eq_prod_embeddings ℚ ℂ]
  exact coeff_matches_prod hn x ht hc

theorem witness_norm (pb : PowerBasis ℚ K) (hd : pb.dim = 19)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^19 = 2)
    (u : ℕ × List ℤ) (hv : validNorm u = true) :
    0 < u.1 ∧ (Algebra.norm ℤ (valAt b u.2)).natAbs = u.1 := by
  simp only [validNorm,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hv
  have hx : pb.gen^19 = 2 := by
    rw [hgen, RingOfIntegers.coe_eq_algebraMap, ← map_pow,hb,map_ofNat]
  have hc := norm_coefficient pb hd hx u.2 hv.1.1.1.le hv.2
  have hn : coeff u.2 19 = - Algebra.norm ℤ (valAt b u.2) := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_neg,Algebra.coe_norm_int, RingOfIntegers.coe_eq_algebraMap, valAt_map]
    rw [hgen,RingOfIntegers.coe_eq_algebraMap] at hc
    exact hc
  rw [← hv.1.2,hn,Int.natAbs_neg]
  exact ⟨by rw [←Int.natAbs_neg, ←hn, hv.1.2]; exact hv.1.1.2, rfl⟩

end Fermat519.NormCert

namespace Fermat519.NormCert
open NumberField Polynomial Algebra
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem basis_of_root (hd : Module.finrank ℚ K = 19) {b : 𝓞 K} (hb : b^19=2) :
    ∃ pb : PowerBasis ℚ K, pb.dim = 19 ∧ pb.gen = (b:K) := by
  have hx : (b:K)^19 = 2 := by
    rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,hb,map_ofNat]
  have hi : IsIntegral ℚ (b:K) := (integral_generator hx).tower_top
  have hm : binomial = minpoly ℚ (b:K) := by
    apply minpoly.eq_of_irreducible_of_monic binomial_irred
    · rw [binomial,map_sub,map_pow,aeval_X,hx,aeval_C,map_ofNat,sub_self]
    · exact monic_X_pow_sub_C _ (by decide)
  have hdeg : (minpoly ℚ (b:K)).natDegree = 19 := by
    rw [←hm,binomial,natDegree_X_pow_sub_C]
  have htop : ℚ[(b:K)] = ⊤ := by
    have h : (ℚ[(b:K)]).toSubmodule = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      exact (Algebra.adjoin.powerBasis hi).finrank.trans (hdeg.trans hd.symm)
    apply Subalgebra.toSubmodule_injective
    exact h
  exact ⟨PowerBasis.ofAdjoinEqTop hi htop,hdeg,rfl⟩

def smallClasses (K : Type*) [Field K] [NumberField K] (limit : ℕ) : Set (ClassGroup (𝓞 K)) :=
  {c | ∃ I : (Ideal (𝓞 K))⁰, I.val.IsPrime ∧ I.val.absNorm < limit ∧ ClassGroup.mk0 I = c}

def SmallSpan (K : Type*) [Field K] [NumberField K] (limit : ℕ) : Prop :=
  Subgroup.closure (smallClasses K limit) = ⊤

def SmallSpanModSquares (K : Type*) [Field K] [NumberField K] (limit : ℕ) : Prop :=
  ∀ c : ClassGroup (𝓞 K), ∃ a ∈ Subgroup.closure (smallClasses K limit),
    ∃ d : ClassGroup (𝓞 K), c = a*d^2

theorem SmallSpan.modSquares {n : ℕ} (hs : SmallSpan K n) : SmallSpanModSquares K n := by
  intro c
  exact ⟨c,by rw [show Subgroup.closure (smallClasses K n) = ⊤ from hs]; trivial,1,by simp⟩

theorem odd_of_small_principal {n : ℕ} (hs : SmallSpanModSquares K n)
    (hp : ∀ (P : Ideal (𝓞 K)), P ≠ ⊥ → P.IsPrime → P.absNorm < n → Submodule.IsPrincipal P) :
    Odd (Nat.card (ClassGroup (𝓞 K))) := by
  have hle : Subgroup.closure (smallClasses K n) ≤ ⊥ := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨I,hI,hm,rfl⟩
    exact Subgroup.mem_bot.mpr ((ClassGroup.mk0_eq_one_iff I.property).mpr
      (hp _ (nonZeroDivisors.ne_zero I.property) hI hm))
  have hi : Function.Injective (fun c : ClassGroup (𝓞 K) => c^2) := by
    apply Finite.injective_iff_surjective.mpr
    intro c
    obtain ⟨a,ha,d,hc⟩ := hs c
    rw [Subgroup.mem_bot.mp (hle ha),one_mul] at hc
    exact ⟨d,hc.symm⟩
  rw [←Nat.not_even_iff_odd,even_iff_two_dvd]
  intro hd
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' (G:=ClassGroup (𝓞 K)) 2 hd
  have he : c = 1 := hi (by simpa only [hc,one_pow] using pow_orderOf_eq_one c)
  rw [he,orderOf_one] at hc
  contradiction

end Fermat519.NormCert
