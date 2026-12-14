import Conjectures.Goldbach.FctCube8.P20
import Conjectures.Goldbach.FctCube8.P03
import Mathlib.Tactic.ComputeDegree
import Conjectures.Goldbach.FctCube8.P09
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.RingTheory.Int.Basic
import Conjectures.Goldbach.FctCube8.P16
import Conjectures.Goldbach.FctCube8.DyFast
import Conjectures.Goldbach.FctCube8.P17
import Conjectures.Goldbach.FctCube8.P15

/- K12Uniformizer -/
section Bundled_K12Uniformizer

open Polynomial Module
namespace FctCube8.K12

noncomputable def dyPoly : ℤ[X] :=
  X^12-C 12*X^11+C 72*X^10-C 252*X^9+C 552*X^8-C 804*X^7+C 752*X^6-
  C 348*X^5+C 24*X^4-C 44*X^3+C 84*X^2-C 24*X+C 2

set_option maxHeartbeats 1000000 in
theorem dyMonic : dyPoly.Monic := by unfold dyPoly; monicity!

set_option maxHeartbeats 1000000 in
theorem dyDegree : dyPoly.natDegree=12 := by unfold dyPoly; compute_degree!

set_option maxHeartbeats 2000000 in
theorem dyPi_eisenstein : dyPoly.IsEisensteinAt (Ideal.span {(2:ℤ)}) := by
  constructor
  · rw [dyMonic.leadingCoeff,Ideal.mem_span_singleton];decide
  · intro n hn
    rw [dyDegree] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [dyPoly,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [dyPoly,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X]

theorem dyIrreducible : Irreducible dyPoly :=
  dyPi_eisenstein.irreducible ((Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))) dyMonic.isPrimitive (by rw [dyDegree];decide)

set_option maxHeartbeats 1000000 in
theorem dyEval : aeval dyPi dyPoly=0 := by
  simp only [dyPoly,map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat]
  linear_combination dyPi_poly

theorem dyIntegral : IsIntegral ℤ dyPi := ⟨dyPoly,dyMonic,dyEval⟩

theorem dyMinpoly : minpoly ℤ dyPi=dyPoly :=
  K4.int_minpoly_of_monic_irred dyMonic dyIrreducible dyEval

theorem dyBasis : ∃ B : PowerBasis ℚ K12F, B.gen=dyPi :=
  K4.power_of_min dyIntegral ((congrArg Polynomial.natDegree dyMinpoly).trans (dyDegree.trans deg12.symm))

set_option maxHeartbeats 800000 in
theorem dyPi_span (x : K12F) : ∃ c : Fin 12 → ℚ, x=∑ i, (c i : K12F)*dyPi^i.val := by
  obtain ⟨B,hB⟩ := dyBasis
  have hdim : B.dim=12 := B.finrank.symm.trans deg12
  let e : Fin B.dim ≃ Fin 12 := finCongr hdim
  let A := B.basis.reindex e
  have hv (j : Fin 12) : A j=dyPi^j.val := by
    rw [show A=B.basis.reindex e from rfl,Basis.reindex_apply,B.basis_eq_pow,hB]
    rfl
  refine ⟨fun i => A.repr x i,?_⟩
  simpa [hv,Algebra.smul_def] using (A.sum_repr x).symm

end FctCube8.K12

end Bundled_K12Uniformizer

/- K12DyadicDigits -/
section Bundled_K12DyadicDigits

namespace FctCube8.K12.Digits
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

variable {K : Type*} [Field K] [CharZero K]
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

omit [CharZero K] in
theorem map_nat_le_one (n : ℕ) : v (n:K) ≤ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero,map_zero]; exact zero_le_one
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (by rw [map_one]))

theorem map_int_le_one (n : ℤ) : v (n:K) ≤ 1 := by
  cases n with
  | ofNat n => simpa using map_nat_le_one v n
  | negSucc n =>
    rw [Int.cast_negSucc,v.map_neg]
    exact map_nat_le_one v (n+1)

theorem odd_part (n : ℕ) (hn : n≠0) : ∃ k u : ℕ, u % 2=1 ∧ n=2^k*u := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n % 2=1
    · exact ⟨0,n,h,by rw [pow_zero,one_mul]⟩
    · have hm : n=2*(n/2) := by omega
      have hn' : n/2≠0 := fun hq => hn (by rw [hm,hq,mul_zero])
      have hlt : n/2<n := by omega
      obtain ⟨k,u,hu,he⟩ := ih (n/2) hlt hn'
      refine ⟨k+1,u,hu,?_⟩
      calc
        n=2*(n/2) := hm
        _=2*(2^k*u) := by rw [he]
        _=2^(k+1)*u := by rw [pow_succ]; ac_rfl

private theorem signed_part (n : ℤ) (hn : n≠0) :
    ∃ k : ℕ, ∃ u : ℤ, u % 2=1 ∧ n=(2:ℤ)^k*u := by
  obtain ⟨k,u,hu,h⟩ := odd_part n.natAbs (Int.natAbs_ne_zero.mpr hn)
  by_cases hs : 0 ≤ n
  · refine ⟨k,(u:ℤ),by exact_mod_cast hu,?_⟩
    exact (Int.natAbs_of_nonneg hs).symm.trans (by exact_mod_cast h)
  · refine ⟨k,-(u:ℤ),?_ ,?_⟩
    · have hu' : (u:ℤ) % 2=1 := by exact_mod_cast hu
      omega
    · have hh : (n.natAbs:ℤ)=(2:ℤ)^k*(u:ℤ) := by exact_mod_cast h
      rw [← Int.natAbs_neg n, Int.natAbs_of_nonneg (by omega : 0 ≤ -n)] at hh
      rw [mul_neg,←hh,neg_neg]

theorem odd_residue (h2 : v 2<1) {n : ℤ} (hn : n % 2=1) :
    v ((n:K)-1)<1 ∧ v (n:K)=1 := by
  have hr : n=1+2*(n/2) := by omega
  have hj : (n:K)-1 = 2*((n/2:ℤ):K) := by
    have hr' : (n:K)=1+2*((n/2:ℤ):K) := by exact_mod_cast hr
    linear_combination hr'
  have hl : v ((n:K)-1)<1 := by
    rw [hj,map_mul]
    exact (mul_le_of_le_one_right zero_le (map_int_le_one v _)).trans_lt h2
  refine ⟨hl,?_⟩
  have h := v.map_add_eq_of_lt_left (show v ((n:K)-1)<v 1 by rwa [map_one])
  rw [add_comm 1,sub_add_cancel,map_one] at h
  exact h

theorem rat_digit (h2 : v 2<1) (a : ℚ) (ha : a≠0) :
    ∃ k : ℤ, v (a:K)=v (2:K)^k ∧ v ((a:K)-(2:K)^k)<v (2:K)^k := by
  have hn : a.num≠0 := by exact fun h => ha (Rat.num_eq_zero.mp h)
  obtain ⟨i,m,hm,hmi⟩ := signed_part a.num hn
  obtain ⟨j,n,hn',hnj⟩ := odd_part a.den a.den_ne_zero
  have hni : (n:ℤ) % 2=1 := by exact_mod_cast hn'
  obtain ⟨hm1,hm2⟩ := odd_residue v h2 hm
  obtain ⟨hn1,hn2⟩ := odd_residue v h2 hni
  have h4 : v ((m:K)-(n:K)) < 1 := by
    have h := v.map_sub_lt hm1 hn1
    have h' : (m:K)-(n:K) = ((m:K)-1)-((n:K)-1) := by ring
    rw [h']
    simpa only [Int.cast_natCast] using h
  have hn0 : (n:K)≠0 := by
    intro h
    rw [Int.cast_natCast,h,map_zero] at hn2
    exact zero_ne_one hn2
  have h5 : v ((m:K)/(n:K)-1)<1 := by
    have he : (m:K)/(n:K)-1=((m:K)-(n:K))/(n:K) := by field_simp
    rw [he,map_div₀,show v (n:K)=1 by exact_mod_cast hn2,div_one]
    exact h4
  have hvq : v ((m:K)/(n:K))=1 := by
    rw [map_div₀,hm2,show v (n:K)=1 by exact_mod_cast hn2,one_div_one]
  let k : ℤ := (i:ℤ)-(j:ℤ)
  have hb : (2:K)≠0 := by norm_num
  have ha' : (a:K)=(2:K)^k*((m:K)/(n:K)) := by
    rw [Rat.cast_def,hmi,hnj]
    push_cast
    rw [show k=(i:ℤ)-(j:ℤ) by rfl,zpow_sub₀ hb,zpow_natCast,zpow_natCast]
    rw [mul_div_mul_comm]
  refine ⟨k,?_,?_⟩
  · rw [ha',map_mul,hvq,mul_one,map_zpow₀]
  · rw [ha',←mul_sub_one,map_mul,map_zpow₀]
    exact mul_lt_of_lt_one_right (zpow_pos (zero_lt_iff.mpr ((map_ne_zero v).mpr hb)) _) h5

end FctCube8.K12.Digits

end Bundled_K12DyadicDigits

/- K12DyadicEisenstein -/
section Bundled_K12DyadicEisenstein

namespace FctCube8.K12.Digits
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable {K : Type} [Field K] [CharZero K]
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem has_dyadic_subring : ∃ A : ValuationSubring K, A.valuation 2<1 := by
  let P : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(2:ℤ)}, (Ideal.span_singleton_prime (by decide)).mpr (Int.prime_iff_natAbs_prime.mpr (by decide)),
      fun h => (by decide : (2:ℤ)≠0) (Ideal.span_singleton_eq_bot.mp h)⟩
  let v := P.valuation ℚ
  let B := v.valuationSubring
  have hv : v 2<1 := by
    rw [← map_ofNat (algebraMap ℤ ℚ) 2]
    apply (valuation_lt_one_iff_mem (K:=ℚ) P 2).mpr
    exact Ideal.mem_span_singleton.mpr (dvd_refl (2:ℤ))
  have hv' := (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one.mp hv
  obtain ⟨A,hA⟩ := Tower.extend (Rat.castHom K) B
  refine ⟨A,?_⟩
  have h := (Tower.valuation_comap_le A (Rat.castHom K) (1:ℚ) (2:ℚ))
  rw [hA] at h
  change B.valuation 1 ≤ B.valuation 2 ↔ A.valuation ((Rat.castHom K) 1) ≤ A.valuation ((Rat.castHom K) 2) at h
  have hcast : (Rat.castHom K) (2:ℚ) = (2:K) := by simp
  rw [hcast, (Rat.castHom K).map_one, map_one, map_one] at h
  apply lt_of_not_ge
  intro hh
  exact (not_le_of_gt hv') (h.mpr hh)

theorem eis_val (v : Valuation K Γ) (h2 : v 2<1)
    {n : ℕ} (hn : 0<n) (π : K) (hπ : π≠0) (a : Fin n → ℤ)
    (he : π^n=(-2:K)+∑ i : Fin n, 2*((a i:ℤ):K)*π^(i.val+1)) :
    v π ^ n = v 2 ∧ v π < 1 ∧ v (π^n-2)<v 2 := by
  have hv0 : 0 < v π := zero_lt_iff.mpr ((map_ne_zero v).mpr hπ)
  let T := ∑ i : Fin n, 2*((a i:ℤ):K)*π^(i.val+1)
  have he' : v π^n = v ((-2:K)+T) := by rw [← map_pow,he]
  have hsmall : v π < 1 := by
    by_contra! hv
    have hb : v 2 < v π^n := h2.trans_le (one_le_pow₀ hv)
    have ht : v T < v π^n := by
      apply v.map_sum_lt' (pow_pos hv0 _)
      intro i _
      rw [map_mul,map_mul,map_pow]
      have hh : v π^(i.val+1) ≤ v π^n := pow_le_pow_right' hv (Nat.succ_le_of_lt i.isLt)
      have hc : v 2 * v ((a i:ℤ):K) ≤ v 2 := mul_le_of_le_one_right zero_le (map_int_le_one v _)
      exact (mul_le_mul hc hh zero_le zero_le).trans_lt
        (mul_lt_of_lt_one_left (pow_pos hv0 _) h2)
    have hg := v.map_add_lt (show v (-2:K)<v π^n from by simpa only [v.map_neg] using hb) ht
    rw [← he'] at hg
    exact (lt_irrefl _) hg
  have ht : v T < v 2 := by
    apply v.map_sum_lt' (zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num : (2:K)≠0)))
    intro i _
    rw [map_mul,map_mul,map_pow]
    have hp := pow_lt_one₀ hv0.le hsmall (Nat.succ_ne_zero i.val)
    have hc : v 2 * v ((a i:ℤ):K) ≤ v 2 := mul_le_of_le_one_right zero_le (map_int_le_one v _)
    refine (mul_le_mul_of_nonneg_right hc zero_le).trans_lt ?_
    exact mul_lt_of_lt_one_right
      (zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num : (2:K)≠0))) hp
  refine ⟨?_,hsmall,?_⟩
  · rw [he',v.map_add_eq_of_lt_left (show v T<v (-2:K) from by simpa only [v.map_neg] using ht),v.map_neg]
  · have heQ : π^n-2=T+(-4:K) := by rw [he]; dsimp only [T]; ring
    rw [heQ]
    apply v.map_add_lt ht
    rw [v.map_neg,show (4:K)=(2:K)^2 by ring,map_pow,pow_two]
    exact mul_lt_of_lt_one_right (zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num : (2:K)≠0))) h2

end FctCube8.K12.Digits

end Bundled_K12DyadicEisenstein

/- K12DyadicNearOne -/
section Bundled_K12DyadicNearOne

namespace FctCube8.K12.Digits
variable {K : Type*} [Field K]
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

theorem near_one_val {x : K} (h : v (x-1)<1) : v x=1 := by
  have h' : v (x-1)<v 1 := by simpa only [map_one] using h
  have he := v.map_add_eq_of_lt_left h'
  rw [show (1+(x-1):K)=x by ring,map_one] at he
  exact he

theorem near_one_mul {x y : K} (hx : v (x-1)<1) (hy : v (y-1)<1) :
    v (x*y-1)<1 := by
  rw [show x*y-1=x*(y-1)+(x-1) by ring]
  apply v.map_add_lt _ hx
  rwa [map_mul,near_one_val v hx,one_mul]

theorem near_one_inv {x : K} (h : v (x-1)<1) : v (x⁻¹-1)<1 := by
  have hv := near_one_val v h
  have hx : x≠0 := fun h0 => by simp [h0] at hv
  rw [show x⁻¹-1= -(x-1)/x by field_simp; ring, map_div₀,v.map_neg,hv,div_one]
  exact h

theorem near_one_pow {x : K} (h : v (x-1)<1) (n : ℕ) : v (x^n-1)<1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact near_one_mul v ih h

theorem near_one_zpow {x : K} (h : v (x-1)<1) (n : ℤ) : v (x^n-1)<1 := by
  cases n with
  | ofNat n =>
    change v (x^(n:ℤ)-1)<1
    rw [zpow_natCast]
    exact near_one_pow v h n
  | negSucc n =>
    rw [zpow_negSucc]
    exact near_one_inv v (near_one_pow v h (n+1))

end FctCube8.K12.Digits

end Bundled_K12DyadicNearOne

/- K12DyadicLead -/
section Bundled_K12DyadicLead

open scoped BigOperators
namespace FctCube8.K12.Digits
variable {K : Type*} [Field K] [CharZero K]
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

theorem val_of_dyadic (p : K) (D : ℕ) (he : v p ^ D = v 2) (k : ℤ) :
    v (2:K)^k = v p ^ ((D:ℤ)*k) := by
  rw [← he, ← zpow_natCast, zpow_mul]

theorem pow_close (p : K) (hp : p ≠ 0) (D : ℕ) (he : v p^D = v 2)
    (hc : v (p^D-2)<v 2) (k : ℤ) :
    v ((2:K)^k-p^((D:ℤ)*k)) < v p^((D:ℤ)*k) := by
  have hpD : p^D≠0 := pow_ne_zero _ hp
  have h : v (2/p^D-1)<1 := by
    rw [show (2/p^D-1:K) = -(p^D-2)/p^D by field_simp; ring, map_div₀, v.map_neg,map_pow,he]
    exact (div_lt_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr (show (2:K) ≠ 0 from by norm_num)))).mpr hc
  have h' := near_one_zpow v h k
  have hident : (2:K)^k-p^((D:ℤ)*k) = p^((D:ℤ)*k)*((2/p^D)^k-1) := by
    rw [div_zpow, zpow_mul, zpow_natCast]
    field_simp [zpow_ne_zero k hpD]
    <;> ring
  rw [hident, map_mul,map_zpow₀]
  exact mul_lt_of_lt_one_right (zpow_pos (zero_lt_iff.mpr ((map_ne_zero v).mpr hp)) _) h'

theorem term_digit (h2 : v 2<1) (p : K) (hp : p≠0) (D : ℕ)
    (he : v p^D = v 2) (hc : v (p^D-2)<v 2) (j : ℕ) (c : ℚ) (hc0 : c ≠ 0) :
    ∃ k : ℤ, v ((c:K)*p^j) = v p^((D:ℤ)*k+j) ∧
      v ((c:K)*p^j-p^((D:ℤ)*k+j)) < v p^((D:ℤ)*k+j) := by
  obtain ⟨k,hk,hka⟩ := rat_digit v h2 c hc0
  have hvp : v p ≠ 0 := (map_ne_zero v).mpr hp
  have hsum : v p^((D:ℤ)*k+j) = v p^((D:ℤ)*k)*v p^j := by
    rw [zpow_add₀ hvp,zpow_natCast]
  refine ⟨k,?_,?_⟩
  · rw [map_mul,map_pow,hk,val_of_dyadic v p D he,hsum]
  · have hck : v ((c:K)-p^((D:ℤ)*k)) < v p^((D:ℤ)*k) := by
      rw [show (c:K)-p^((D:ℤ)*k) = ((c:K)-2^k)+((2:K)^k-p^((D:ℤ)*k)) by ring]
      apply v.map_add_lt _ (pow_close v p hp D he hc k)
      rwa [← val_of_dyadic v p D he]
    rw [zpow_add₀ hp,zpow_natCast,← sub_mul,map_mul,map_pow,hsum]
    exact mul_lt_mul_of_pos_right hck (pow_pos (zero_lt_iff.mpr hvp) _)

theorem expansion_digit (h2 : v 2<1) (p : K) (hp : p≠0) (hvp : v p<1)
    (he : v p^12 = v 2) (hc : v (p^12-2)<v 2)
    (x : K) (hx : x≠0) (c : Fin 12 → ℚ) (hex : x = ∑ i, (c i:K)*p^i.val) :
    ∃ n : ℤ, v (x - p^n) < v p^n := by
  classical
  let S := Finset.univ.filter (fun i : Fin 12 => c i ≠ 0)
  have hS : S.Nonempty := by
    by_contra! hs
    apply hx
    rw [hex]
    apply Finset.sum_eq_zero
    intro i hi
    have hh : c i = 0 := by
      by_contra hn
      have hm : i ∈ S := Finset.mem_filter.mpr ⟨hi, hn⟩
      rw [hs] at hm
      exact Finset.notMem_empty i hm
    simp [hh]
  have hData (i : Fin 12) : ∃ k : ℤ, c i ≠ 0 →
      v ((c i:K)*p^i.val) = v p^(12*k+(i.val:ℤ)) ∧
      v ((c i:K)*p^i.val-p^(12*k+(i.val:ℤ))) < v p^(12*k+(i.val:ℤ)) := by
    by_cases hi : c i = 0
    · exact ⟨0, fun hn => (hn hi).elim⟩
    · simpa using term_digit v h2 p hp 12 he hc i.val (c i) hi |>.imp
        (fun _ h _ => h)
  choose k hk using hData
  let n (i : Fin 12) : ℤ := 12*k i+i.val
  obtain ⟨a,ha,hamin⟩ := S.exists_min_image n hS
  have ha0 := (Finset.mem_filter.mp ha).2
  have hP : 0<v p := zero_lt_iff.mpr ((map_ne_zero v).mpr hp)
  have hs : v (∑ i ∈ Finset.univ.erase a, (c i:K)*p^i.val) < v p^(n a) := by
    apply v.map_sum_lt' (zpow_pos hP _)
    intro i hi
    by_cases hz : c i=0
    · simpa [hz] using zpow_pos hP (n a)
    · have hne := (Finset.mem_erase.mp hi).1
      have hlt : n a < n i := by
        apply lt_of_le_of_ne (hamin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))
        intro heq
        apply hne
        apply Fin.ext
        have hi' := i.isLt
        have ha' := a.isLt
        dsimp [n] at heq
        omega
      rw [(hk i hz).1]
      exact zpow_lt_zpow_right_of_lt_one₀ hP hvp hlt
  have hsplit := Finset.sum_erase_add (f := fun i : Fin 12 => (c i:K)*p^i.val)
      Finset.univ (Finset.mem_univ a)
  refine ⟨n a,?_⟩
  rw [hex,← hsplit,add_sub_assoc]
  exact v.map_add_lt hs (hk a ha0).2

end FctCube8.K12.Digits

end Bundled_K12DyadicLead

/- K12DyadicCombine -/
section Bundled_K12DyadicCombine

namespace FctCube8.K12.Digits

theorem combine {K : Type} [Field K] [CharZero K] (p : K) (hp : p ≠ 0)
    (a : Fin 12 → ℤ) (he : p^12=(-2:K)+∑ i : Fin 12, 2*((a i:ℤ):K)*p^(i.val+1))
    (hex : ∀ x : K, ∃ c : Fin 12 → ℚ, x = ∑ i, (c i:K)*p^i.val) :
    ∃ A : ValuationSubring K, A.valuation 2 < 1 ∧
      A.valuation p ^ 12 = A.valuation 2 ∧
      ∀ x : K, x ≠ 0 → ∃ n : ℤ, A.valuation (x - p^n) < A.valuation p ^ n := by
  obtain ⟨A,hA⟩ := has_dyadic_subring (K:=K)
  obtain ⟨hrel,hpi,hclose⟩ := eis_val A.valuation hA (by decide : 0 < (12:ℕ)) p hp a he
  refine ⟨A,hA,hrel,?_⟩
  intro x hx
  obtain ⟨c,hc⟩ := hex x
  exact expansion_digit A.valuation hA p hp hpi hrel hclose x hx c hc

end FctCube8.K12.Digits

end Bundled_K12DyadicCombine

/- K12DyadicThin -/
section Bundled_K12DyadicThin

namespace FctCube8.K12.Digits

def PlaceData {K : Type} [Field K] (p : K) : Prop :=
    ∃ A : ValuationSubring K, A.valuation 2 < 1 ∧
      A.valuation p ^ 12 = A.valuation 2 ∧
      ∀ x : K, x ≠ 0 → ∃ n : ℤ, A.valuation (x - p^n) < A.valuation p ^ n

abbrev EisensteinData {K : Type} [Field K] (p : K) (a : Fin 12 → ℤ) :=
  p^12=(-2:K)+∑ i : Fin 12, 2*((a i:ℤ):K)*p^(i.val+1)

abbrev BasisData {K : Type} [Field K] (p : K) :=
  ∀ x : K, ∃ c : Fin 12 → ℚ, x = ∑ i, (c i:K)*p^i.val

theorem thin {K : Type} [Field K] [CharZero K] (p : K) (hp : p≠0)
    (a : Fin 12 → ℤ) (he : EisensteinData p a) (hex : BasisData p) :
    PlaceData p :=
  combine p hp a he hex

end FctCube8.K12.Digits

end Bundled_K12DyadicThin

/- K12ActualDyadicFast -/
section Bundled_K12ActualDyadicFast

namespace FctCube8.K12
open scoped BigOperators

private def actualCoeffs : Fin 12 → ℤ :=
  ![12, -42, 22, -12, 174, -376, 402, -276, 126, -36, 6, 0]

theorem dyPi_ne_zero_fast : dyPi ≠ 0 := by
  intro hz
  have hc := dyPi_poly
  rw [hz] at hc
  norm_num at hc

theorem dyPi_eis_fast : Digits.EisensteinData (K:=K12F) dyPi actualCoeffs := by
  unfold Digits.EisensteinData
  rw [dyPi_poly]
  simp [actualCoeffs, Fin.sum_univ_succ]
  ring

theorem dyPi_basis_fast : Digits.BasisData (K:=K12F) dyPi := dyPi_span

theorem actual_dyadic_fast : Digits.PlaceData (K:=K12F) dyPi :=
  @Digits.thin K12F (inferInstance : Field K12F) (inferInstance : CharZero K12F)
    dyPi dyPi_ne_zero_fast actualCoeffs dyPi_eis_fast dyPi_basis_fast

end FctCube8.K12

end Bundled_K12ActualDyadicFast

/- K12ActualDyadic -/
section Bundled_K12ActualDyadic

namespace FctCube8.K12

theorem dyPi_ne_zero : dyPi ≠ 0 := dyPi_ne_zero_fast

theorem actual_dyadic : Digits.PlaceData (K:=K12F) dyPi := actual_dyadic_fast

end FctCube8.K12

end Bundled_K12ActualDyadic

/- DyPlaceBridge -/
section Bundled_DyPlaceBridge

namespace FctCube8.K12.Digits
open Tower.Dy

theorem place_of_data {K : Type} [Field K] {l : K} (hl : l≠0) (d : PlaceData l) :
    ∃ A : ValuationSubring K, Place A l := by
  obtain ⟨A,h2,hv,h⟩ := d
  refine ⟨A,A.valuation.pos_iff.mpr hl,?_,hv,h⟩
  by_contra! hge
  have ht : 1 ≤ A.valuation l^12 := one_le_pow₀ hge
  rw [hv] at ht
  exact h2.not_ge ht

end FctCube8.K12.Digits

end Bundled_DyPlaceBridge

/- DyActual -/
section Bundled_DyActual

namespace FctCube8.K12
open Tower.Dy

theorem dy_primary_poly : ep dyPi=em dyPi := by
  unfold Tower.Dy.ep Tower.Dy.em
  linear_combination dyPi_poly

theorem dy_place : ∃ A : ValuationSubring K12F, Place A dyPi := by
  exact Digits.place_of_data dyPi_ne_zero actual_dyadic

end FctCube8.K12

end Bundled_DyActual

/- DyZipBridge72 -/
section Bundled_DyZipBridge72

namespace FctCube8.K12
open Tower Tower.Dy Tower.Dy.Compact

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
private theorem primary_cut7_of {L : Type} [Field L] [CharZero L]
    {A : ValuationSubring L} {r s w l : L} (pl : Place A l)
    (F : Coeff.Facts A r s w l) : PrimaryCut r s w (gamma7 r s w) := by
  intro p q x y z hn he
  cases p <;> cases q
  · exact ⟨rfl,rfl⟩
  · exact (Compact.exclude pl F.he (Coeff.row7_2_8 F) (level_7_2 pl F.he) ck_7_2_8 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_2_4 F) (level_7_2 pl F.he) ck_7_2_4 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_2_12 F) (level_7_2 pl F.he) ck_7_2_12 hn he).elim

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem primary_cut7 : PrimaryCut (g (f b)) (g t) w0 (gamma7 (g (f b)) (g t) w0) := by
  obtain ⟨A,pl⟩ := dy_place
  exact primary_cut7_of pl (actualFacts pl.hlt pl.htwo)

end FctCube8.K12

end Bundled_DyZipBridge72

/- DyZip74 -/
section Bundled_DyZip74

namespace FctCube8.Tower.Dy.Compact
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_2 : test 128435922503987952796873549886345180433335535152469844277394017045177438725524252793934771037790590608605199 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 3978585892667798208306531903619732066206786944373605146997011491525396956740758024486916 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.f (.f (.t 1041648) (.t 3138793)) (.f (.t 517352) (.t 2614504))) (.f (.f (.t 910567) (.t 3007719)) (.f (.t 386279) (.t 2483431)))) (.f (.f (.f (.f (.t 7859494) (.t 3665190)) (.f (.t 6810918) (.t 2616614))) (.f (.f (.t 7597350) (.t 3403046)) (.f (.t 6548774) (.t 2354470)))) (.f (.f (.f (.t 3599654) (.t 7793958)) (.f (.t 2551078) (.t 6745382))) (.f (.f (.t 3337510) (.t 7531814)) (.f (.t 2288934) (.t 6483238)))))) (.f (.f (.f (.t 6214757) (.t 8311909)) (.f (.t 5690469) (.t 7787621))) (.f (.f (.t 6083685) (.t 8180837)) (.f (.t 5559397) (.t 7656549))))) (.f (.f (.f (.t 1623012) (.t 3720164)) (.f (.t 1098724) (.t 3195876))) (.f (.f (.t 1754084) (.t 3851236)) (.f (.t 1229796) (.t 3326948))))) (.f (.f (.f (.t 45923) (.t 2143075)) (.f (.t 570211) (.t 2667363))) (.f (.f (.t 176995) (.t 2274147)) (.f (.t 701283) (.t 2798435))))) (.f (.f (.f (.t 6333154) (.t 4236002)) (.f (.t 6857442) (.t 4760290))) (.f (.f (.t 6464226) (.t 4367074)) (.f (.t 6988514) (.t 4891362))))) (.f (.f (.f (.t 6328929) (.t 4231777)) (.f (.t 6853217) (.t 4756065))) (.f (.f (.t 6460001) (.t 4362849)) (.f (.t 6984289) (.t 4887137))))) (.f (.f (.f (.t 6324704) (.t 4227552)) (.f (.t 6848992) (.t 4751840))) (.f (.f (.t 6455776) (.t 4358624)) (.f (.t 6980064) (.t 4882912)))))
    (.f (.f (.f (.t 6324720) (.t 6324707)) (.f (.t 6324706) (.t 6324706))) (.f (.f (.t 6324705) (.t 6324705)) (.f (.t 6324705) (.t 6324705)))) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_4 : test 119261928035755692679583092613166362542201815302917789845995125901681856261709840619983338206024987094024197 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 36695977864385092331446067600978961160266826201160300208071696739304756589767701040010570722361866853548044 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.t 451568) (.t 58343)) (.f (.f (.t 125990) (.t 388134)) (.f (.t 191526) (.t 453670)))) (.f (.t 512869) (.t 119653))) (.f (.t 377572) (.t 246500))) (.f (.t 373347) (.t 242275))) (.f (.t 369122) (.t 238050))) (.f (.t 364897) (.t 233825))) (.f (.t 360672) (.t 229600)))
    (.f (.t 360688) (.t 360673)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_6 : test 82565950175642574419978845177672197329859750183595107855769815790255273031300864813976249402393111394517007 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 110087933576067380706970922140997699688885754702994089890039657409446828476997809249446465338028069918605316 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.t 451568) (.t 58343)) (.f (.f (.t 125990) (.t 388134)) (.f (.t 191526) (.t 453670)))) (.f (.t 512869) (.t 119653))) (.f (.t 377572) (.t 246500))) (.f (.t 373347) (.t 242275))) (.f (.t 369122) (.t 238050))) (.f (.t 364897) (.t 233825))) (.f (.t 360672) (.t 229600)))
    (.f (.t 360688) (.t 360673)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_16 : test 9173994474640221233010359303267845552083080270097357984508712998835633570491383115541229282633521060380677 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 110087933576067380701003043304543428340078272293570017901117748581683118394722151173573791055236798496112652 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.f (.t 1827952) (.t 1303656)) (.f (.t 648295) (.t 124007))) (.f (.f (.f (.t 1305766) (.t 257190)) (.f (.t 1567910) (.t 519334))) (.f (.f (.t 715942) (.t 1764518)) (.f (.t 978086) (.t 2026662))))) (.f (.f (.t 1233893) (.t 1758181)) (.f (.t 54245) (.t 578533)))) (.f (.f (.t 312164) (.t 836452)) (.f (.t 1491812) (.t 2016100)))) (.f (.f (.t 1880803) (.t 1356515)) (.f (.t 963299) (.t 439011)))) (.f (.f (.t 1876578) (.t 1352290)) (.f (.t 959074) (.t 434786)))) (.f (.f (.t 1872353) (.t 1348065)) (.f (.t 954849) (.t 430561)))) (.f (.f (.t 1868128) (.t 1343840)) (.f (.t 950624) (.t 426336))))
    (.f (.f (.t 1868144) (.t 1868130)) (.f (.t 1868129) (.t 1868129))) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_18 : test 45869972347569261704161481342548600399407617691040812772814766117106416172044717181248156804444792041766927 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 36695977864385092333435360547081276085514100615360734610147628623699684615965348981385104695172555761254404 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.f (.t 1827952) (.t 1303656)) (.f (.t 648295) (.t 124007))) (.f (.f (.f (.t 1305766) (.t 257190)) (.f (.t 1567910) (.t 519334))) (.f (.f (.t 715942) (.t 1764518)) (.f (.t 978086) (.t 2026662))))) (.f (.f (.t 1233893) (.t 1758181)) (.f (.t 54245) (.t 578533)))) (.f (.f (.t 312164) (.t 836452)) (.f (.t 1491812) (.t 2016100)))) (.f (.f (.t 1880803) (.t 1356515)) (.f (.t 963299) (.t 439011)))) (.f (.f (.t 1876578) (.t 1352290)) (.f (.t 959074) (.t 434786)))) (.f (.f (.t 1872353) (.t 1348065)) (.f (.t 954849) (.t 430561)))) (.f (.f (.t 1868128) (.t 1343840)) (.f (.t 950624) (.t 426336))))
    (.f (.f (.t 1868144) (.t 1868130)) (.f (.t 1868129) (.t 1868129))) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_20 : test 128435922503987952795878903412599270435099281146183255094676955266757236935735032160111300682198831058649101 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 73391955737314132808565068476713987356560605711518176620611502430712449025844397210060813169316399920709636 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.t 189424) (.t 320487)) (.f (.f (.t 388134) (.t 125990)) (.f (.t 453670) (.t 191526)))) (.f (.t 250725) (.t 381797))) (.f (.t 115428) (.t 508644))) (.f (.t 111203) (.t 504419))) (.f (.t 106978) (.t 500194))) (.f (.t 102753) (.t 495969))) (.f (.t 98528) (.t 491744)))
    (.f (.t 98544) (.t 98529)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_22 : test 91739944660962730824636583109779604691956134399173325229277493775543078336907398816949664772548716547538959 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 73391955720226236521197787816627476993089979657920550629460039454599037889576384550444646252309312316637196 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.t 189424) (.t 320487)) (.f (.f (.t 388134) (.t 125990)) (.f (.t 453670) (.t 191526)))) (.f (.t 250725) (.t 381797))) (.f (.t 115428) (.t 508644))) (.f (.t 111203) (.t 504419))) (.f (.t 106978) (.t 500194))) (.f (.t 102753) (.t 495969))) (.f (.t 98528) (.t 491744)))
    (.f (.t 98544) (.t 98529)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_32 : test 45869972326209391342963087572611860501270779179443228962510051783203871282973872086536525541351920148414473 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 17087896289356573606188825288933580041185482325485362446959069969855812044130879214169076361330700 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.t 254896) (.t 123815)) (.f (.t 256998) (.t 191462))) (.f (.t 185125) (.t 54053))) (.f (.t 49828) (.t 180900))) (.f (.t 45603) (.t 176675))) (.f (.t 41378) (.t 172450))) (.f (.t 37153) (.t 168225))) (.f (.t 32928) (.t 164000)))
    (.f (.t 32944) (.t 32929)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_34 : test 119261928037891679717493295641432114995440568854256383550292071163434697875179870988456512910451334044450831 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 1989292946102314925894313134312483384931665158351381498687022534312034871227402619453444 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.t 254896) (.t 123815)) (.f (.t 256998) (.t 191462))) (.f (.t 185125) (.t 54053))) (.f (.t 49828) (.t 180900))) (.f (.t 45603) (.t 176675))) (.f (.t 41378) (.t 172450))) (.f (.t 37153) (.t 168225))) (.f (.t 32928) (.t 164000)))
    (.f (.t 32944) (.t 32929)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_36 : test 137609916982900148097747143461851063278850263623541691453751696028763918158856858854643456938948712183365641 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 110087933593155276988370323964166770346491793778779648986131783162622554229087931536254663540050665423241220 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.t 189360) (.t 58279)) (.f (.t 125926) (.t 191462))) (.f (.t 250661) (.t 119589))) (.f (.t 115364) (.t 246436))) (.f (.t 111139) (.t 242211))) (.f (.t 106914) (.t 237986))) (.f (.t 102689) (.t 233761))) (.f (.t 98464) (.t 229536)))
    (.f (.t 98480) (.t 98465)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_38 : test 137609916965812251807395923383769001419558368542873316032028441113731441185895698025018705374401101012402191 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 110087933576067380701003043305006596697135376861958012807278561003048943625444907412416984448073084845424652 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.t 189360) (.t 58279)) (.f (.t 125926) (.t 191462))) (.f (.t 250661) (.t 119589))) (.f (.t 115364) (.t 246436))) (.f (.t 111139) (.t 242211))) (.f (.t 106914) (.t 237986))) (.f (.t 102689) (.t 233761))) (.f (.t 98464) (.t 229536)))
    (.f (.t 98480) (.t 98465)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_48 : test 64217961260537924546596324401019717267065796978464675625198052346152679159548918266600391032974883428499457 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 73391955737314132804586482584509357505203338589567620087503766401249987659892983309921410328149867261591564 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.t 254896) (.t 123815)) (.f (.t 256998) (.t 191462))) (.f (.t 185125) (.t 54053))) (.f (.t 49828) (.t 180900))) (.f (.t 45603) (.t 176675))) (.f (.t 41378) (.t 172450))) (.f (.t 37153) (.t 168225))) (.f (.t 32928) (.t 164000)))
    (.f (.t 32944) (.t 32929)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_50 : test 137609916972220212918142593049528578480074874890957913379017813442278390497753680508071188869972161592295427 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 25631844437018799826120868537171996494744612780956694327152727948706203057497080406988649266151428 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.t 254896) (.t 123815)) (.f (.t 256998) (.t 191462))) (.f (.t 185125) (.t 54053))) (.f (.t 49828) (.t 180900))) (.f (.t 45603) (.t 176675))) (.f (.t 41378) (.t 172450))) (.f (.t 37153) (.t 168225))) (.f (.t 32928) (.t 164000)))
    (.f (.t 32944) (.t 32929)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_52 : test 100913939135602952056652295940343669048992726314923389818441141200489985951931617680622370754743803645526025 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 36695977881472988616824055314963156597950978907013611745727359751389425436494858458516794073114890421141516 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.t 189360) (.t 58279)) (.f (.t 125926) (.t 191462))) (.f (.t 250661) (.t 119589))) (.f (.t 115364) (.t 246436))) (.f (.t 111139) (.t 242211))) (.f (.t 106914) (.t 237986))) (.f (.t 102689) (.t 233761))) (.f (.t 98464) (.t 229536)))
    (.f (.t 98480) (.t 98465)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_54 : test 9173994470368247157189953248473221984273155885323072977232462697679577463986569272747455477943005746298887 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 36695977881472988620802641206241449735194036892238395280414102403881615750338965287398629348882165172011012 24
    (.f (.f (.f (.f (.f (.f (.f (.f (.t 189360) (.t 58279)) (.f (.t 125926) (.t 191462))) (.f (.t 250661) (.t 119589))) (.f (.t 115364) (.t 246436))) (.f (.t 111139) (.t 242211))) (.f (.t 106914) (.t 237986))) (.f (.t 102689) (.t 233761))) (.f (.t 98464) (.t 229536)))
    (.f (.t 98480) (.t 98465)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_128 : test 64217961273353846762121784895274055414576194003973271172905991539035147889294598733295758924504545546469383 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 8543948143683640329580086824678208458410818089438303092888174784103142873588317134729996947947532 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 62374) (.t 64486))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_130 : test 45869972324073404310026116908907142826508152944662747976807234948480335161044002364865137524003557013979141 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 25631844431050920988740260474034625375282671082174618698575193962065928185862293837721212884615172 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 62374) (.t 64486))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_132 : test 119261928033619705645154152238611195691542775801010370566383536300480750968909239071617249861176153545375749 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 17087896289356573605262488574927210691178528700114438563344833144081301792269156465228701176430604 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 64486) (.t 62374))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_134 : test 9173994478912195305349502704351883517367210498636673608478281656784922562494417140264560428844941674807307 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 73391955728770184660902842255855607394315819907952092539786784686552525056237940162825410836816062543036420 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 64486) (.t 62374))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_144 : test 45869972321937417273110560353576755746925319871609535869119217549568228426982092721836545794895020734545927 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 36695977881472988616824055314036819884052449343700369086488342664281340902856725102883138426626212706123780 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 62374) (.t 64486))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_146 : test 100913939122787029839137542499987015975453216421829328704196683597832704493545634751616018432712128596017165 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 110087933576067380701003043304543428339970432506926523748880627244390383029720750174198021457464336710631436 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 62374) (.t 64486))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_148 : test 137609916965812251804411983965310281566410395480592414855718885785522110391451459259883964589745666751725577 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 73391955711682288371546268651056287176445713785136450338885765814968850373513749204404468358472295660912652 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 64486) (.t 62374))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_150 : test 100913939135602952056652295939880500691989541639938744310972069812435010663007569470841792998065289595715599 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 17087896291345866551827971857770788607135079211180223887349276301558463454263418458636812908756996 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 64486) (.t 62374))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_160 : test 73391955711682288376519501013880440616389058116983040515224618440790065547089955090236546280635879405912069 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 110087933593155276990359616910269085271954747766392613727389691336879668773753485542652733628417882504298500 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 62374) (.t 64486))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_162 : test 110087933588883302920507089691465564696110880796060659040343049575783895180021665416085274134178890285842435 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 110087933576067380702992336250182574908484121712845204550097937780682371765115242764749632023511432041594892 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 62374) (.t 64486))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_164 : test 9173994489592130478986174279872720699434448608987431397160719400386942588396106973980239137849344041943043 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 17087896293335159497467118426176638026385157453242250389493203219885667757456000800681567180554244 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 64486) (.t 62374))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_166 : test 100913939120651042803713955653885988822390449986638759820715243235105055560132645910263523642612871440891913 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 17087896293335159496540781712278108462946372759277961667457709803829252435149791020905336766726156 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 64486) (.t 62374))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_176 : test 64217961279761807863916636305310096648880430712508145887742511817043214831209467140901668291436758920331271 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 110087933576067380706970922140997699688885754702918764669232555259928769838938712208395856067028888366088196 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 62374) (.t 64486))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_178 : test 9173994470368247157189953247083716913128802126970612238486354637346631714671980180844674045038346681450505 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 110087933593155276994338202801084210052140701183179185542026682115343301670880992554323763177926230599008268 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 62374) (.t 64486))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_180 : test 73391955715954262448361321179481028653578095340798392526624246223124867315372882205133674029858549904965645 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 36695977872929040477119000875735026196509459083745298344797773277862506631869898874752055053571291793588236 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 64486) (.t 62374))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_182 : test 8543948143683640330969591895606882643495121828933866540577169700904443586598986072382998965125127 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 110087933567523432557319402974963341515184384261796886286398100664691414242556475434883654061119803001667588 24
    (.f (.f (.f (.f (.f (.f (.f (.t 58160) (.f (.t 64486) (.t 62374))) (.t 53925)) (.t 49700)) (.t 45475)) (.t 41250)) (.t 37025)) (.t 32800))
    (.t 32816) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_768 : test 128435922506123939836275722623145540277481738542421938206857269191059842024425560927328198994060665371492366 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 128435922512531900943541129632994482040152162648013036866899675155856422100902437426604695052601099525554176 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_770 : test 36695977866521079370848240337316152647463764809405555994026500888977191083195309968114522059811675822882830 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 18347988945008468382243140768142352458572514746199760900644358367844910760777608175450715039693271025582080 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_772 : test 18347988953552416527418750807183383388218462286515117306318825304356985311126580668296105408275574071230464 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 91739944656690756751800116471706819638276121051965984441453288872926453812327922960726662336856933839929352 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_774 : test 18347988940736494312887936785169658078346969740173596997443891579314556664686592427715189648695505543233544 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 128435922512531900941551836688744840542378428000508605326602105446910354435531953374367222682635801609633800 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_784 : test 119261928061387537111628660074031443765069388108605821215252576056482792710631270619354410029437509714313224 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 18347988945008468380253847822966374246900250535256544666400037956507237125965467932038101250150256812752896 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_786 : test 64217961269081872686301378839668887222347695771269730537403708429061624231018097864700395670735830770515968 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 128435922512531900937573250796540210691021160878658482421272248322763829535294440353985848658377661439016960 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_788 : test 128435922510395913902149663951018143984064095580515268424328839929618338367700215353779637919766826375446540 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 18347988953552416527916074042435249137650203273803486792873132613500035098625337551537041008300922020823048 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_790 : test 91739944641738847500851069131351454337190718604572126548953229981821791904061502285070724498290776840601612 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 128435922521075849085235477017861759009999531890556536916832834854585333240481531836334421112259295513149448 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_800 : test 91739944667370691935383252774960221306420859503438158239746442513104136819292059582380046275950016555122696 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 55043966809393560715678501314297291830080246011478216664602268945309569301159718385750099570405013681340416 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_802 : test 36695977866521079368361624155498803615215405852796401127509526850720486686558268466658308992954863324233728 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 18347988936464520242538086329377390414080259704625731439761215538826996859226740469397836491951713239957504 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_804 : test 64217961264809898618438144565346592322536516265977252649262068801532412513836435377755108743859754789502988 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 18347988936464520242538086328914222057130994922906339092784917184357212633403029968421776694964336015179776 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_806 : test 100913939129194990942921686855199035421456677287968293191342650628055376193966018276322008017338853230641152 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 128435922521075849087224769962574568864506851746468264092685067513809686502839595231947581179285950775164928 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_816 : test 82565950179914548491323342105357701564619574992105993048586382041647629955880855575166488053003916901613580 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 91739944656690756751800116471243651281434696056965411467556290044567488648007185498923820220323608408358912 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_818 : test 64217961251993976399431421415992163501140291752594238675035866240356912384586037124666610219175586813706240 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 128435922512531900941551836688281672185105643858833622115978742364057705698151390790134180030687402816176128 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_820 : test 82565950203410405889934615667381991452044817731077262396928753871398387039366350409615841010215542620946438 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 18347988953552416525926781097259270926085778849528873117813326269061124727647610553698898876584745347579912 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_822 : test 9173994466096273085348133082872633947003238821462329334301127104744012207426409049027752352833297834835982 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 55043966809393560715678501313370955116289556234733142936764041013228182306631180799983180132839387469709320 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_896 : test 55043966802985599608413094303522013353807851755805821653556224981460495828734652797940754888873219907911688 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 128435922512531900943541129634383987110892117206427286127842800009399637617617388009592310506623312523689996 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_898 : test 18347988938600507273983087284547500697935436100911977133290533446853421394317811263429051271832611753820164 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 18347988927920572094875860108519010451943313687627816290354824969349908040553792107844920214440467958333444 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_900 : test 18347988930056559132288739900374976263404124244191083620344816685517168883787203105570102808671555892019202 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 55043966792305664422343341817293341760852872766862668372242794382596853328109415100330252181668689950539788 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_902 : test 14951909258906219124301456646392352816208909328336576170059085025703439997021466980878495361531910 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 18347988953552416527916074043824754208605837405504724358284654135073953215799857291179752228492119308763140 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_912 : test 55043966800849612572989507457884154557370830742335114541218312436896868089881800203841354002095623009992716 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 91739944665234704899462342693028367957362331850557749903145782201248665291780656323887814112495010714746892 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_914 : test 91739944643874834538263948922628459702330148450644123144531665018349838510141404714323945617758932122468364 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 128435922503987952797868196358701585360535275187141623399608046784178980493268956318749636446922246946029572 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_916 : test 45869972351841235775505978270465688812642074890373731528720314975881864646124177991273366939682166355787788 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 18347988927920572098854446000723640303192741022884661857342346215407586596650459923425954902825394321227780 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_918 : test 100913939114243081691972639515306838477185739888826255310380512195387267213062122715432220716797755310211080 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 55043966800849612568016275092512575154368289791172866533469481443564531422902604675041065134786319208153100 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_928 : test 100913939133466965016255476729334230849418364616948404397679290444055740064629178832752365416999867545288718 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 91739944639602860468411421704751275840169131470376085422663579256000427183171812697090496910862823351910412 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_930 : test 64217961269081872685804055601869595509209719444729413085168670533280230628264190722148914303837232462561286 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 55043966783761716278659701488639591649965354085121598789806387039528111101046689669861643279597428178681860 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_932 : test 137609916980764161057847647487830372167456105470884971874972526985647467292110235972437817288685604009148424 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 91739944648146808612095062032941857593999545583729160098915790151510133121222940367653972059348031558909964 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_934 : test 9173994468232260119279750220554845798557631293585137749391604545695177545977508958433745802637519133605900 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 55043966792305664426321927708108466541038826183649240186885631167611170966378688255786228591086885551472644 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_944 : test 9173994496000091585256934818870554694639763913809263541854774714001890371242390016361668890930429189685260 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 18347988927920572094875860108055842095101888692627243316440288121336166393875557833480101094821870440546308 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_946 : test 9173994466096273089326718974614095441438201108373198363719927680911684383214378820887388179112656812113932 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 55043966800849612568016275092975743511317554572867150473521771094628304455519295569549328708239948897058828 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_948 : test 128435922495444004654184556028658330179150441467059708433520923769059314993714695722044918734755259811364876 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 91739944665234704897473049747389221388417283497989767272155346146619705623300483175589980538154085959860228 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_4_950 : test 73391955720226236519208494870988330424387570825350646654887681356629131987223735168373259427120537982205964 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876 55043966792305664424332634763395656686315826754475633113500702556852606743307602265524525828956536954683404 24
    (.f (.f (.f (.f (.f (.f (.t 752) (.t 677)) (.t 548)) (.t 419)) (.t 290)) (.t 161)) (.t 32))
    (.t 48) = true := by decide +kernel
end FctCube8.Tower.Dy.Compact

end Bundled_DyZip74

/- DyZipBridge74 -/
section Bundled_DyZipBridge74

namespace FctCube8.K12
open Tower Tower.Dy Tower.Dy.Compact

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
private theorem dual_cut7_of {L : Type} [Field L] [CharZero L]
    {A : ValuationSubring L} {r s w l : L} (pl : Place A l)
    (F : Coeff.Facts A r s w l) : DualCut r s w (gamma7 r s w) := by
  intro i p u v c d x y z hn he
  cases i <;> cases p <;> cases u <;> cases v <;> cases c <;> cases d
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact (Compact.exclude pl F.he (Coeff.row7_4_768 F) (level_7_4 pl F.he) ck_7_4_768 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_128 F) (level_7_4 pl F.he) ck_7_4_128 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_896 F) (level_7_4 pl F.he) ck_7_4_896 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_32 F) (level_7_4 pl F.he) ck_7_4_32 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_800 F) (level_7_4 pl F.he) ck_7_4_800 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_160 F) (level_7_4 pl F.he) ck_7_4_160 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_928 F) (level_7_4 pl F.he) ck_7_4_928 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_16 F) (level_7_4 pl F.he) ck_7_4_16 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_784 F) (level_7_4 pl F.he) ck_7_4_784 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_144 F) (level_7_4 pl F.he) ck_7_4_144 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_912 F) (level_7_4 pl F.he) ck_7_4_912 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_48 F) (level_7_4 pl F.he) ck_7_4_48 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_816 F) (level_7_4 pl F.he) ck_7_4_816 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_176 F) (level_7_4 pl F.he) ck_7_4_176 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_944 F) (level_7_4 pl F.he) ck_7_4_944 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_4 F) (level_7_4 pl F.he) ck_7_4_4 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_772 F) (level_7_4 pl F.he) ck_7_4_772 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_132 F) (level_7_4 pl F.he) ck_7_4_132 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_900 F) (level_7_4 pl F.he) ck_7_4_900 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_36 F) (level_7_4 pl F.he) ck_7_4_36 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_804 F) (level_7_4 pl F.he) ck_7_4_804 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_164 F) (level_7_4 pl F.he) ck_7_4_164 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_932 F) (level_7_4 pl F.he) ck_7_4_932 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_20 F) (level_7_4 pl F.he) ck_7_4_20 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_788 F) (level_7_4 pl F.he) ck_7_4_788 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_148 F) (level_7_4 pl F.he) ck_7_4_148 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_916 F) (level_7_4 pl F.he) ck_7_4_916 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_52 F) (level_7_4 pl F.he) ck_7_4_52 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_820 F) (level_7_4 pl F.he) ck_7_4_820 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_180 F) (level_7_4 pl F.he) ck_7_4_180 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_948 F) (level_7_4 pl F.he) ck_7_4_948 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_2 F) (level_7_4 pl F.he) ck_7_4_2 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_770 F) (level_7_4 pl F.he) ck_7_4_770 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_130 F) (level_7_4 pl F.he) ck_7_4_130 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_898 F) (level_7_4 pl F.he) ck_7_4_898 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_34 F) (level_7_4 pl F.he) ck_7_4_34 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_802 F) (level_7_4 pl F.he) ck_7_4_802 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_162 F) (level_7_4 pl F.he) ck_7_4_162 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_930 F) (level_7_4 pl F.he) ck_7_4_930 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_18 F) (level_7_4 pl F.he) ck_7_4_18 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_786 F) (level_7_4 pl F.he) ck_7_4_786 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_146 F) (level_7_4 pl F.he) ck_7_4_146 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_914 F) (level_7_4 pl F.he) ck_7_4_914 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_50 F) (level_7_4 pl F.he) ck_7_4_50 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_818 F) (level_7_4 pl F.he) ck_7_4_818 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_178 F) (level_7_4 pl F.he) ck_7_4_178 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_946 F) (level_7_4 pl F.he) ck_7_4_946 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_6 F) (level_7_4 pl F.he) ck_7_4_6 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_774 F) (level_7_4 pl F.he) ck_7_4_774 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_134 F) (level_7_4 pl F.he) ck_7_4_134 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_902 F) (level_7_4 pl F.he) ck_7_4_902 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_38 F) (level_7_4 pl F.he) ck_7_4_38 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_806 F) (level_7_4 pl F.he) ck_7_4_806 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_166 F) (level_7_4 pl F.he) ck_7_4_166 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_934 F) (level_7_4 pl F.he) ck_7_4_934 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_22 F) (level_7_4 pl F.he) ck_7_4_22 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_790 F) (level_7_4 pl F.he) ck_7_4_790 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_150 F) (level_7_4 pl F.he) ck_7_4_150 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_918 F) (level_7_4 pl F.he) ck_7_4_918 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_54 F) (level_7_4 pl F.he) ck_7_4_54 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_822 F) (level_7_4 pl F.he) ck_7_4_822 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_182 F) (level_7_4 pl F.he) ck_7_4_182 hn he).elim
  · exact (Compact.exclude pl F.he (Coeff.row7_4_950 F) (level_7_4 pl F.he) ck_7_4_950 hn he).elim

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem dual_cut7 : DualCut (g (f b)) (g t) w0 (gamma7 (g (f b)) (g t) w0) := by
  obtain ⟨A,pl⟩ := dy_place
  exact dual_cut7_of pl (actualFacts pl.hlt pl.htwo)

end FctCube8.K12

end Bundled_DyZipBridge74

/- DyZip92 -/
section Bundled_DyZip92

namespace FctCube8.Tower.Dy.Compact
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_9_2_4 : test 119261928035755692679583092613166362542201815302917789845995125901681856261709840619983338206024987094024197 36695977864385092336419299965539995938608153784282226099927764700312199941151110251004862369882869545828358 128435922495444004657168495446653881675052590334213512106029436094990476964778063552089134985211352056856578 12
    (.f (.f (.f (.f (.f (.t 438896) (.t 45668)) (.f (.t 244323) (.t 47715))) (.f (.t 500194) (.t 106978))) (.f (.t 364897) (.t 233825))) (.f (.t 360672) (.t 229600)))
    (.f (.t 360688) (.t 360673)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_9_2_8 : test 100913939116379068730380165779635001304814007208807089247934548752971921594502923490141812273821479453327371 36695977864385092336419299965539995938608153784282226099927764700312199941151110251004862369882869545828358 18347988953552416528910720515717990779071992231831978862289118721616345816419106011147607865009087182798862 12
    (.f (.f (.f (.f (.f (.t 438896) (.t 45668)) (.f (.t 244323) (.t 47715))) (.f (.t 500194) (.t 106978))) (.f (.t 364897) (.t 233825))) (.f (.t 360672) (.t 229600)))
    (.f (.t 360688) (.t 360673)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_9_2_12 : test 91739944639602860467416775231931702556020126654123010191637143122963922633767902350899618605867507789070345 36695977864385092336419299965539995938608153784282226099927764700312199941151110251004862369882869545828358 73391955715954262443388088815151578053576600415212963812728920197609583588035619510964268303131215342338050 12
    (.f (.f (.f (.f (.f (.f (.f (.f (.t 7975792) (.f (.t 12170151) (.f (.f (.f (.t 87667815) (.t 20558951)) (.t 54113319)) (.t 3781607)))) (.t 3781414)) (.t 111333)) (.f (.t 766628) (.t 242340))) (.f (.t 244323) (.t 178787))) (.f (.f (.t 827938) (.t 303650)) (.f (.t 434722) (.t 959010)))) (.f (.f (.t 692705) (.t 168417)) (.f (.t 37345) (.t 561633)))) (.f (.f (.f (.t 164256) (.t 2261408)) (.f (.t 2785696) (.t 688544))) (.f (.f (.t 557472) (.t 2654624)) (.f (.t 2130336) (.t 33184)))))
    (.f (.f (.f (.f (.f (.t 63079088) (.t 63079077)) (.f (.t 29524708) (.t 96633572))) (.f (.t 12747363) (.t 12747363))) (.f (.f (.t 4358690) (.t 4358690)) (.f (.t 4358690) (.t 4358690)))) (.f (.f (.t 164321) (.t 164321)) (.f (.t 164321) (.t 164321)))) = true := by decide +kernel
end FctCube8.Tower.Dy.Compact

end Bundled_DyZip92
