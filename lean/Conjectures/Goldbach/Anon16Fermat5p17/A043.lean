import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.Anon16Fermat5p17.A011
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

section
/- Adapted from Anon16Fermat5p11.Part012 by bangbangcow. -/
namespace Fermat517.Field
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

end Fermat517.Field
end

section
/- Adapted from Anon16Fermat5p11.Part031 by bangbangcow. -/
namespace Fermat517.NormCert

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

theorem valAt_reduce {x : R} (hx : x^17 = 2) (v : List ℤ) :
    valAt x (reduceOnce v) = valAt x v := by
  rw [reduceOnce,valAt_plus,valAt_scale]
  have h := valAt_append x (v.take 17) (v.drop 17)
  rw [List.take_append_drop] at h
  by_cases hc : 17 ≤ v.length
  · rw [List.length_take_of_le hc,hx] at h
    simpa using h.symm
  · rw [List.drop_eq_nil_of_le (by omega),valAt,mul_zero,add_zero] at h ⊢
    exact h.symm

theorem one_factor {x : R} [IsDomain R] (hx : x^17 = 2) {ts : List (ℕ × List ℤ)}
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

omit [Fintype F] in
theorem vanishing_coeffs (x : F) {a : List ℤ}
    (h : a.all (fun c => c % (p : ℤ) == 0) = true) : valAt x a = 0 := by
  induction a with
  | nil => rfl
  | cons c v ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hc := (CharP.intCast_eq_zero_iff F p c).mpr (Int.dvd_of_emod_eq_zero h.1)
    simp only [valAt,ih h.2, hc, mul_zero, add_zero]

omit [Fintype F] in
theorem vanishing_at {x : F} {u : List ℤ} {a : ℤ} (hx : x = (a : F))
    (hz : atInt u a % (p : ℤ) = 0) : valAt x u = 0 := by
  have hm := valAt_map (Int.castRingHom F) a u
  rw [valAt_int] at hm
  rw [hx,←show ((atInt u a : ℤ):F) = valAt (a:F) u from hm]
  exact (CharP.intCast_eq_zero_iff F p _).mpr (Int.dvd_of_emod_eq_zero hz)

theorem covered_root {x : F} (hx : x ^ 17 = 2) {us : List (ℕ × List ℤ)}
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
  · simp only [h2,beq_self_eq_true,ite_true,List.any_eq_true,beq_iff_eq] at hc
    obtain ⟨u,hu,hv⟩ := hc
    have hh : x^17 = 0 := by rw [hx]; simpa [h2] using CharP.cast_eq_zero F p
    have hx0 : x = 0 := eq_zero_of_pow_eq_zero hh
    exact ⟨u,hu,vanishing_at (p:=p) (a:=0) (by simp [hx0]) (by simpa [h2] using hv)⟩
  have hn : x ≠ 0 := by
    intro hz
    have hzero : ((2:ℕ):F) = 0 := by simpa [hz] using hx.symm
    have hv := (CharP.cast_eq_zero_iff F p 2).mp hzero
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hv)
  have hpw : x^(q-1) = 1 := FiniteField.pow_card_sub_one_eq_one x hn
  simp only [beq_iff_eq, ite_eq_right h2] at hc
  by_cases hdiv : (q-1) % 17 = 0
  · rw [ite_eq_left (show (Fintype.card F-1) % 17 = 0 from hdiv)] at hc
    have hcast : ((2^((q-1)/17):ℕ):F) = ((1:ℕ):F) := by
      rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,←hx,←pow_mul,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv),hpw]
    have hr := (CharP.cast_eq_iff_mod_eq F p).mp hcast
    rw [Nat.mod_eq_of_lt hp.one_lt] at hr
    have hv : (allProd ts).all (fun c => c % (p : ℤ) == 0) = true := by
      rw [Bool.or_eq_true] at hc
      rcases hc with hn1 | hgood
      · change (2 ^ ((q-1)/17) % p != 1) = true at hn1
        simp [hr] at hn1
      · exact hgood
    exact one_factor hx (vanishing_coeffs x hv)
  · rw [ite_eq_right (show ¬(Fintype.card F-1) % 17 = 0 from hdiv)] at hc
    simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at hc
    let k := ((List.range 17).find? (fun i => (1+i*(q-1)) % 17 == 0)).getD 0
    let e := (1+k*(q-1))/17
    have he : 17*e = 1+k*(q-1) := hc.1
    have hr : x = (((2^e % p:ℕ):ℤ):F) := by
      rw [Int.cast_natCast]
      have hcast : ((2^e % p:ℕ):F) = ((2^e:ℕ):F) :=
        (CharP.cast_eq_iff_mod_eq F p).mpr (Nat.mod_mod _ _)
      rw [hcast,Nat.cast_pow,Nat.cast_ofNat,←hx,←pow_mul,he,pow_add,pow_one,
        mul_comm k,pow_mul,hpw,one_pow,mul_one]
    obtain ⟨u,hu,hv⟩ := hc.2
    exact ⟨u,hu,vanishing_at hr hv⟩

end Fermat517.NormCert
end

section
/- Adapted from Anon16Fermat5p11.Part043 by bangbangcow. -/
namespace Fermat517.NormCert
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

theorem reps_length {u : List ℤ} (hu : u.length ≤ 17) (k : ℕ) :
    (reps u k).length ≤ 17 := by
  induction k with
  | zero => simp [reps]
  | succ k ih =>
    rw [reps,reduceOnce]
    refine le_trans (plus_length _ _) ?_
    simp only [List.length_map, List.length_drop, List.length_take]
    have := times_length u (reps u k)
    omega

theorem reps_val {R : Type*} [CommRing R] {x : R} (hx : x^17=2) (u : List ℤ) (k : ℕ) :
    valAt x (reps u k) = (valAt x u)^k := by
  induction k with
  | zero => simp [reps,valAt]
  | succ k ih => rw [reps,valAt_reduce hx,valAt_times,ih,pow_succ']

variable {K : Type*} [Field K] [NumberField K]

theorem power_trace_zero (pb : PowerBasis ℚ K) (hd : pb.dim = 17) (hx : pb.gen^17 = 2)
    (k : ℕ) (hk : 0 < k) (hu : k < 17) :
    Algebra.trace ℚ K (pb.gen^k) = 0 := by
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,pb.basis_eq_pow,←pow_add]
  by_cases hb : k + i.val < 17
  · let j : Fin pb.dim := ⟨k+i.val,by omega⟩
    have hn : j ≠ i := by
      intro h
      have hh : k+i.val = i.val := congrArg Fin.val h
      omega
    have he : pb.gen^(k+i.val) = pb.basis j := (pb.basis_eq_pow j).symm
    rw [he, Module.Basis.repr_self_apply, ite_eq_right hn]
  · let j : Fin pb.dim := ⟨k+i.val-17,by omega⟩
    have hn : j ≠ i := by
      intro h
      have hh : k+i.val-17 = i.val := congrArg Fin.val h
      omega
    have he : pb.gen^(k+i.val) = pb.basis j + pb.basis j := by
      rw [show k + i.val = 17 + j.val by dsimp [j]; omega, pow_add, hx,
          two_mul, pb.basis_eq_pow]
    rw [he, map_add, Finsupp.add_apply, Module.Basis.repr_self_apply, ite_eq_right hn,add_zero]

theorem tail_trace_zero (pb : PowerBasis ℚ K) (hd : pb.dim = 17) (hx : pb.gen^17 = 2)
    (u : List ℤ) (k : ℕ) (hk : 0 < k) (hu : k + u.length ≤ 17) :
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

theorem val_trace (pb : PowerBasis ℚ K) (hd : pb.dim = 17) (hx : pb.gen^17 = 2)
    (u : List ℤ) (hu : u.length ≤ 17) :
    Algebra.trace ℚ K (valAt pb.gen u) = ((17 * u.headD 0 : ℤ) : ℚ) := by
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

theorem trace_eq (pb : PowerBasis ℚ K) (hd : pb.dim = 17) (hx : pb.gen^17 = 2)
    (u : List ℤ) (hu : u.length ≤ 17) (k : ℕ) :
    (directTrace u k : ℚ) = Algebra.trace ℚ K ((valAt pb.gen u)^k) := by
  rw [← reps_val hx, val_trace pb hd hx _ (reps_length hu k)]
  rfl

end Fermat517.NormCert
end

section
/- Adapted from Anon16Fermat5p11.Part030 by bangbangcow. -/
namespace Fermat517.NormCert
open Finset
variable {σ A : Type*} [Fintype σ] [Field A] [CharZero A]

noncomputable def signed (x : σ → A) (k : ℕ) : A :=
  (-1)^k * MvPolynomial.eval x (MvPolynomial.esymm σ A k)

omit [CharZero A] in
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

omit [CharZero A] in
theorem signed_newton (x : σ → A) (k : ℕ) :
    (k:A) * signed x k = -(∑ i ∈ range k, signed x i * ∑ j, (x j)^(k-i)) := by
  rw [signed, mul_left_comm, unsigned_newton, ← mul_assoc, pow_succ]
  rw [← mul_assoc,← mul_pow]
  simp

theorem newtonRec {a : List ℤ} (h : (List.range 17).all (newtonOk a) = true)
    (k : ℕ) (hpos : 0 < k) (hk : k ≤ 17) :
    (k:ℤ) * coeff a k = -(∑ i ∈ range k, coeff a i * directTrace a (k-i)) := by
  cases k with
  | zero => omega
  | succ k =>
    have hv := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
    simp only [newtonOk, beq_iff_eq, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range] at hv
    exact eq_neg_of_add_eq_zero_left hv

theorem coeff_matches {a : List ℤ} (h : (List.range 17).all (newtonOk a) = true)
    (x : σ → A) (ht : ∀ d : ℕ, (directTrace a d : A) = ∑ j, x j ^ d)
    (k : ℕ) (hk : k ≤ 17) :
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

theorem coeff_matches_prod {a : List ℤ} (h : (List.range 17).all (newtonOk a) = true)
    (x : σ → A) (ht : ∀ d : ℕ, (directTrace a d : A) = ∑ j, x j ^ d)
    (hc : Fintype.card σ = 17) : (coeff a 17 : A) = -(∏ j, x j) := by
  classical
  rw [coeff_matches h x ht _ (le_refl _),signed,MvPolynomial.esymm]
  have hp : powersetCard 17 (univ : Finset σ) = {univ} := by
    simpa only [card_univ,hc] using powersetCard_self (univ : Finset σ)
  rw [hp,sum_singleton, map_prod]
  simp; ring

end Fermat517.NormCert
end

section
/- Adapted from Anon16Fermat5p11.Part054 by bangbangcow. -/
namespace Fermat517.NormCert
open NumberField
variable {K : Type*} [Field K] [NumberField K]

theorem norm_coefficient (pb : PowerBasis ℚ K) (hd : pb.dim = 17)
    (hx : pb.gen^17 = 2) (u : List ℤ) (hu : u.length ≤ 17)
    (hn : (List.range 17).all (newtonOk u) = true) :
    (coeff u 17 : ℚ) = - Algebra.norm ℚ (valAt pb.gen u) := by
  classical
  let x := fun s : K →ₐ[ℚ] ℂ => s (valAt pb.gen u)
  have ht : ∀ k : ℕ, (directTrace u k : ℂ) = ∑ s, x s ^ k := by
    intro k
    have hh := congrArg (algebraMap ℚ ℂ) (trace_eq pb hd hx u hu k)
    rw [map_intCast,trace_eq_sum_embeddings ℂ] at hh
    simpa only [map_pow,x] using hh
  have hc : Fintype.card (K →ₐ[ℚ] ℂ) = 17 := by rw [AlgHom.card,pb.finrank,hd]
  apply (algebraMap ℚ ℂ).injective
  rw [map_intCast,map_neg, Algebra.norm_eq_prod_embeddings ℚ ℂ]
  exact coeff_matches_prod hn x ht hc

theorem witness_norm (pb : PowerBasis ℚ K) (hd : pb.dim = 17)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^17 = 2)
    (u : ℕ × List ℤ) (hv : validNorm u = true) :
    0 < u.1 ∧ (Algebra.norm ℤ (valAt b u.2)).natAbs = u.1 := by
  simp only [validNorm,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hv
  have hx : pb.gen^17 = 2 := by
    rw [hgen, RingOfIntegers.coe_eq_algebraMap, ← map_pow,hb,map_ofNat]
  have hc := norm_coefficient pb hd hx u.2 hv.1.1.1.le hv.2
  have hn : coeff u.2 17 = - Algebra.norm ℤ (valAt b u.2) := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_neg,Algebra.coe_norm_int, RingOfIntegers.coe_eq_algebraMap, valAt_map]
    rw [hgen,RingOfIntegers.coe_eq_algebraMap] at hc
    exact hc
  rw [← hv.1.2,hn,Int.natAbs_neg]
  exact ⟨by rw [←Int.natAbs_neg, ←hn, hv.1.2]; exact hv.1.1.2, rfl⟩

end Fermat517.NormCert
end
