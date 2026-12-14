import Mathlib

/- Adapted for a standalone positive-modulus statement with real part as sum.
Source https://github.com/czynb666/goldbach-19-8/tree/a1e203b0/lean
GoldbachTransfer, Goldbach19 and ExplicitEndpoint
Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
The first two sections adapt the local estimates and finite Fourier sums
from goldbach-proofs 6241919f, GrhGoldbachExceptionDensity.lean, under
Apache License 2.0 https://www.apache.org/licenses/LICENSE-2.0
The sections are extracted and namespaced here. -/

namespace HxModuli
section
open Finset Filter
open scoped Topology

/-- The local coefficient in the square of the major-arc model. -/
noncomputable def localTerm (n p : ℕ) : ℝ :=
  if p ∣ n then 1/((p:ℝ)-1) else -1/((p:ℝ)-1)^2

def primesThrough (P : ℕ) : Finset ℕ := (range (P+1)).filter Nat.Prime

private theorem sqrt_times_atom_le {n p : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) :
    Real.sqrt p * |localTerm n p| ≤ 4*(p:ℝ)^(-(3/2):ℝ) := by
  have hp₂ : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp₀ : 0 < (p:ℝ) := by linarith
  have hd : 0 < (p:ℝ)-1 := by linarith
  have he : (p:ℝ)^(-(3/2):ℝ) = Real.sqrt p/(p:ℝ)^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_two,← Real.rpow_sub hp₀]
    norm_num
  rw [he,localTerm,ite_eq_right h,abs_div,abs_neg,abs_one,abs_of_nonneg (sq_nonneg _)]
  rw [mul_one_div,mul_div_assoc']
  apply (div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos hp₀)).2
  have hh : (p:ℝ)^2 ≤ 4*((p:ℝ)-1)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp₂) (by linarith : 0 ≤ 3*(p:ℝ)-2)]
  nlinarith only [mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (p:ℝ))]

private theorem sqrt_times_atom_le_two {n p : ℕ} (hp : p.Prime) (h : p ∣ n) :
    Real.sqrt p * |localTerm n p| ≤ 2 := by
  have hp₂ : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hd : 0 < (p:ℝ)-1 := by linarith
  have hh : Real.sqrt p ≤ (p:ℝ) := (Real.sqrt_le_left (by positivity)).2 (by nlinarith [sq_nonneg ((p:ℝ)-1)])
  rw [localTerm,ite_eq_left h,abs_of_nonneg (one_div_pos.mpr hd).le,mul_one_div]
  apply (div_le_iff₀ hd).2
  linarith

private theorem prime_divisor_product_le {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) {ε : ℝ} (he : 0 < ε) :
    (∏ p ∈ S, if p ∣ n then (p:ℝ)^ε else 1) ≤ (n:ℝ)^ε := by
  let D := S.filter (fun p => p ∣ n)
  have hD : D ⊆ n.primeFactors := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hS p h.1,h.2,hn.ne'⟩
  rw [← Finset.prod_filter]
  have hprod : ∀ U : Finset ℕ, (∏ p ∈ U, (p:ℝ)^ε) = ((∏ p ∈ U, p : ℕ):ℝ)^ε := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert a U ha ih =>
      rw [Finset.prod_insert ha,Finset.prod_insert ha,ih,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  rw [hprod]
  apply Real.rpow_le_rpow (by positivity) _ he.le
  exact_mod_cast Nat.le_of_dvd hn ((Finset.prod_dvd_prod_of_subset _ _ id hD).trans (Nat.prod_primeFactors_dvd n))

/-- Rankin's estimate for the absolute local factors, uniform in the prime cutoff. -/
theorem weighted_euler_bound {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P : ℕ), 0 < n →
      (∏ p ∈ primesThrough P, (1+Real.sqrt p*|localTerm n p|)) ≤ C*(n:ℝ)^ε := by
  have htop := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp (htop.eventually_ge_atTop 3)
  let f := fun p : ℕ => 4*(p:ℝ)^(-(3/2):ℝ)
  have hf : Summable f := (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).mul_left 4
  let A := ∑' p, f p
  refine ⟨Real.exp A*3^K,by positivity,?_⟩
  intro n P hn
  let S := primesThrough P
  have hS : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  let b := fun p : ℕ => if p < K then (3:ℝ) else 1
  let c := fun p : ℕ => if p ∣ n then (p:ℝ)^ε else 1
  have fpos (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have b₁ (p : ℕ) : 1 ≤ b p := by dsimp [b]; split_ifs <;> norm_num
  have hpbound (p : ℕ) (hp : p ∈ S) :
      1+Real.sqrt p * |localTerm n p| ≤ Real.exp (f p)*b p*c p := by
    have hexp : 1 ≤ Real.exp (f p) := Real.one_le_exp (fpos p)
    by_cases hd : p ∣ n
    · have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast (hS p hp).one_le
      have hc : 1 ≤ c p := by simpa [c,hd] using Real.one_le_rpow hp₁ he.le
      have h₃ : 1+Real.sqrt p*|localTerm n p| ≤ 3 := by linarith [sqrt_times_atom_le_two (hS p hp) hd]
      apply h₃.trans
      by_cases hk : p < K
      · dsimp only [b]; rw [ite_eq_left hk]; nlinarith only [hexp,hc,mul_le_mul hexp hc (by norm_num) (Real.exp_pos _).le]
      · have := hK p (le_of_not_gt hk)
        simp only [b,ite_eq_right hk,mul_one,c,ite_eq_left hd] at *
        exact this.trans (le_mul_of_one_le_left (by positivity) hexp)
    · rw [show c p=1 by simp [c,hd],mul_one]
      exact ((add_le_add le_rfl (sqrt_times_atom_le (hS p hp) hd)).trans (by
        linarith only [Real.add_one_le_exp (f p)] : 1+f p ≤ Real.exp (f p))).trans
          (le_mul_of_one_le_right (Real.exp_pos _).le (b₁ p))
  have h₁ : ∏ p ∈ S, Real.exp (f p) ≤ Real.exp A := by
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.mpr (hf.sum_le_tsum S (fun i _ => fpos i))
  have h₂ : ∏ p ∈ S, b p ≤ (3:ℝ)^K := by
    dsimp [b]
    rw [← Finset.prod_filter,Finset.prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    simpa using Finset.card_le_card (show S.filter (fun p => p < K) ⊆ range K from
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
  have h₃ := prime_divisor_product_le hn S hS he
  calc
    _ ≤ ∏ p ∈ S, Real.exp (f p)*b p*c p := Finset.prod_le_prod₀ (fun p _ => by positivity) hpbound
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
    _ ≤ (Real.exp A*3^K)*(n:ℝ)^ε := by
      apply mul_le_mul (mul_le_mul h₁ h₂ (Finset.prod_nonneg fun p _ => (b₁ p).trans' zero_le_one)
        (Real.exp_pos _).le) h₃ _ (by positivity)
      apply Finset.prod_nonneg; intro p _; split_ifs <;> positivity

def modulusOf (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
noncomputable def localProduct (n : ℕ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, localTerm n p

theorem weighted_singular_sum (n P : ℕ) :
    (∑ s ∈ (primesThrough P).powerset, Real.sqrt (modulusOf s) * |localProduct n s|) =
      ∏ p ∈ primesThrough P, (1+Real.sqrt p*|localTerm n p|) := by
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp [modulusOf,localProduct]
  | insert a s ha ih =>
    have hs' := Finset.mem_powerset.mp hs
    have hh := ih (Finset.mem_powerset.mpr ((Finset.subset_insert _ _).trans hs'))
    simp only [modulusOf,localProduct,Finset.prod_insert ha,Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg a),abs_mul] at *
    linear_combination (Real.sqrt a * |localTerm n a|)*hh

end

section
open Complex Finset

/-- Fourier phase at a rational point of the unit circle. -/
noncomputable def rationalPhase (n q a : ℕ) : ℂ :=
  Complex.exp (-2*Real.pi*I*n*(a:ℂ)/q)

theorem complete_rational_sum {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (∑ a ∈ range q, rationalPhase n q a) = if q ∣ n then (q:ℂ) else 0 := by
  let z := Complex.exp (2*Real.pi*I*(((-1:ℤ):ℂ)/q))
  have hz : IsPrimitiveRoot z q := by
    simpa [z,mul_div_assoc] using Complex.isPrimitiveRoot_exp_of_isCoprime (-1) q hq.ne'
      (show IsCoprime (-1:ℤ) ↑q from ⟨-1,0,by ring⟩)
  have hp (a : ℕ) : rationalPhase n q a = (z^n)^a := by
    dsimp only [rationalPhase,z]
    rw [← exp_nat_mul,← exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hp]
  split_ifs with h
  · simp [(hz.pow_eq_one_iff_dvd n).mpr h]
  · have h₁ : z^n ≠ 1 := mt (hz.pow_eq_one_iff_dvd n).mp h
    have hq' : (z^n)^q = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    have hh := geom_sum_mul (z^n) q
    rw [hq',sub_self,mul_eq_zero] at hh
    exact hh.resolve_right (sub_ne_zero.mpr h₁)

private theorem phase_multiples {d k : ℕ} (hd : 0<d) (hk : 0<k) (n : ℕ) :
    (∑ a ∈ (range (d*k)).filter (fun a => d ∣ a), rationalPhase n (d*k) a) =
      if k∣n then (k:ℂ) else 0 := by
  have he : (range (d*k)).filter (fun a => d∣a) = (range k).image (fun j => d*j) := by
    ext a
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hlt,j,rfl⟩
      exact ⟨j,(Nat.mul_lt_mul_left hd).mp hlt,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hj hd,dvd_mul_right ..⟩
  rw [he,Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hd h)]
  apply Eq.trans _ (complete_rational_sum hk n)
  apply sum_congr rfl
  intro j _
  unfold rationalPhase
  congr 1
  push_cast
  have hh : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

private theorem support_prod_dvd {s : Finset ℕ} (h : ∀ p∈s, Nat.Prime p) (a : ℕ) :
    (∏ p ∈ s, p) ∣ a ↔ ∀ p∈s, p ∣ a := by
  constructor
  · intro hdiv p hp
    exact (dvd_prod_of_mem id hp).trans hdiv
  · classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert p S hp ih =>
      intro hall
      rw [prod_insert hp]
      have hP := h p (mem_insert_self ..)
      have hs q hq := h q (mem_insert_of_mem hq)
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact (Nat.coprime_primes hP (hs q hq)).mpr (fun e => hp (e ▸ hq))
      · exact hall p (mem_insert_self ..)
      · exact ih hs (fun q hq => hall q (mem_insert_of_mem hq))

private theorem primitive_ind {S : Finset ℕ} (h : ∀ p∈S, Nat.Prime p) (a : ℕ) :
    (if a.Coprime (∏ p ∈ S,p) then (1:ℂ) else 0) =
      ∑ s ∈ S.powerset, if (∏ p∈s,p) ∣ a then (-1:ℂ)^s.card else 0 := by
  let f := fun p : ℕ => if p∣a then (-1:ℂ) else 0
  have he : (if a.Coprime (∏ p∈S,p) then (1:ℂ) else 0) = ∏ p∈S, (1+f p) := by
    by_cases hc : a.Coprime (∏ p∈S,p)
    · rw [ite_eq_left hc]
      symm
      apply prod_eq_one
      intro p hp
      have hd := (h p hp).coprime_iff_not_dvd.mp ((Nat.coprime_prod_right_iff.mp hc p hp).symm)
      simp [f,hd]
    · rw [ite_eq_right hc]
      rw [Nat.coprime_prod_right_iff] at hc
      push Not at hc
      obtain ⟨p,hp,hh⟩ := hc
      have hd : p ∣ a := by
        by_contra hd
        exact hh (((h p hp).coprime_iff_not_dvd.mpr hd).symm)
      symm
      exact prod_eq_zero hp (by simp [f,hd])
  rw [he,Finset.prod_one_add]
  apply sum_congr rfl
  intro s hs
  have hs' := mem_powerset.mp hs
  simp only [f,Finset.prod_ite_zero,prod_const]
  simp only [support_prod_dvd (fun p hp => h p (hs' hp)) a]

/-- The Ramanujan sum at a squarefree denominator, including the denominator
one. The proof expands the coprimality condition over prime divisors and
sums complete geometric progressions. -/
theorem squarefree_ramanujan_sum (S : Finset ℕ) (hS : ∀ p∈S, Nat.Prime p) (n : ℕ) :
    (∑ a ∈ (range (∏ p∈S,p)).filter (fun a => a.Coprime (∏ p∈S,p)),
      rationalPhase n (∏ p∈S,p) a) =
      ∏ p∈S, ((if p∣n then (p:ℂ) else 0) - 1) := by
  classical
  let Q := fun s : Finset ℕ => ∏ p∈s,p
  let g := fun p : ℕ => if p∣n then (p:ℂ) else 0
  have hsplit : (∏ p∈S, (g p-1)) = ∑ s ∈ S.powerset, (-1:ℂ)^s.card * ∏ p∈S\s,g p := by
    simpa only [sub_eq_add_neg,add_comm _ (-1:ℂ),prod_const] using
      (Finset.prod_add (fun _ : ℕ => (-1:ℂ)) g S)
  rw [show (∏ p∈S, ((if p∣n then (p:ℂ) else 0)-1)) = (∏ p∈S,(g p-1)) from rfl,hsplit,sum_filter]
  have hterm (a : ℕ) : (if a.Coprime (Q S) then rationalPhase n (Q S) a else 0) =
      ∑ s ∈ S.powerset, (-1:ℂ)^s.card * (if Q s∣a then rationalPhase n (Q S) a else 0) := by
    have h := congrArg (fun z : ℂ => z * rationalPhase n (Q S) a) (primitive_ind hS a)
    change (if a.Coprime (Q S) then (1:ℂ) else 0)*_ = _ at h
    rw [sum_mul] at h
    calc
      _ = (if a.Coprime (Q S) then (1:ℂ) else 0)*rationalPhase n (Q S) a := by split_ifs <;> simp
      _ = _ := h
      _ = _ := by
        apply sum_congr rfl
        intro s _
        change (if Q s ∣ a then _ else _) * _ = _
        by_cases hd : Q s∣a <;> simp [hd]
  change (∑ a ∈ range (Q S), (if a.Coprime (Q S) then rationalPhase n (Q S) a else 0)) = _
  simp_rw [hterm]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [← mul_sum,← sum_filter]
  apply congrArg ((-1:ℂ)^s.card * ·)
  have hs' := mem_powerset.mp hs
  let t := S\s
  have ht : t ⊆ S := sdiff_subset
  have hfactor : Q S = Q s*Q t := (Finset.prod_sdiff hs' : Q t*Q s = Q S).symm.trans (mul_comm ..)
  have hq {s : Finset ℕ} (hs : s ⊆ S) : 0 < Q s :=
    prod_pos (fun p hp => (hS p (hs hp)).pos)
  rw [hfactor,phase_multiples (hq hs') (hq ht)]
  simp only [g,Finset.prod_ite_zero]
  simp only [show Q t ∣ n ↔ ∀ p∈t,p∣n from support_prod_dvd (fun p hp => hS p (ht hp)) n]
  split_ifs
  · dsimp [Q,t]; push_cast; rfl
  · rfl

end

open Finset ArithmeticFunction Filter
open scoped Topology

/-- The q-th term of the singular series with phase exp(-2πi n a/q).
The term at q = 0 vanishes and the term at q = 1 is included. -/
noncomputable def ramanujanMass (n q : ℕ) : ℂ :=
  (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) ^ 2 *
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), rationalPhase n q a

/-- The real-valued singular series. `singularSeries_hasSum` identifies its
complexification with the full absolutely convergent series for n > 0. -/
noncomputable def singularSeries (n : ℕ) : ℝ :=
  ∑' q : ℕ, (ramanujanMass n q).re

-- Adapted from the private prime-support computations in
-- Conjectures.Goldbach.GrhGoldbachExceptionDensity. We also need the
-- reindexing for absolute values to control the infinite sum.
private theorem totient_primeSupport {S : Finset ℕ} (hS : ∀ p∈S, Nat.Prime p) :
    (modulusOf S).totient = ∏ p∈S,(p-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [modulusOf]
  | insert p S hp ih =>
    have hP := hS p (mem_insert_self ..)
    have hS' q hq := hS q (mem_insert_of_mem hq)
    change (∏ q ∈ insert p S,q).totient = _
    rw [prod_insert hp,prod_insert hp,Nat.totient_mul,Nat.totient_prime hP,← ih hS']
    · rfl
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hP (hS' q hq)).mpr (fun e => hp (e ▸ hq))

private theorem ramanujanMass_support (n : ℕ) {S : Finset ℕ} (hS : ∀ p∈S, Nat.Prime p) :
    ramanujanMass n (modulusOf S) = (localProduct n S : ℂ) := by
  let q := modulusOf S
  have hF : q.primeFactors = S := Nat.primeFactors_prod hS
  have hsquare : Squarefree q := by
    have hh := Nat.squarefree_prod_primeFactors q
    rw [hF] at hh
    exact hh
  have hμ : (((moebius q:ℤ):ℂ))^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree hsquare
  have hφ : (q.totient:ℂ) = ∏ p∈S, ((p:ℂ)-1) := by
    rw [show q.totient = ∏ p∈S,(p-1) from totient_primeSupport hS,Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (hS p hp).one_le,Nat.cast_one]
  have hR : (∑ a ∈ (range q).filter (fun a => a.Coprime q), rationalPhase n q a) =
      ∏ p∈S, ((if p∣n then (p:ℂ) else 0)-1) := squarefree_ramanujan_sum S hS n
  change (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) ^ 2 * _ = _
  rw [div_pow,hμ,hR,hφ,← Finset.prod_pow]
  unfold localProduct
  push_cast
  rw [one_div_mul_eq_div,← Finset.prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  by_cases h : p∣n
  · simp [localTerm,h,field]
  · simp [localTerm,h]

private theorem ramanujanMass_nonSquarefree (n : ℕ) {q : ℕ} (h : ¬Squarefree q) :
    ramanujanMass n q = 0 := by
  simp [ramanujanMass,moebius_eq_zero_of_not_squarefree h]

theorem sum_by_support (n P : ℕ) (f : ℂ → ℝ) (hf : f 0 = 0) :
    (∑ q ∈ range (P + 1), f (ramanujanMass n q)) =
    ∑ s ∈ (primesThrough P).powerset,
      if modulusOf s ≤ P then f (localProduct n s : ℂ) else 0 := by
  classical
  let T := (range (P + 1)).filter Squarefree
  let U := ((primesThrough P).powerset).filter (fun s => modulusOf s ≤ P)
  have hprime {s : Finset ℕ} (hs : s ∈ U) : ∀ p ∈ s, Nat.Prime p :=
    fun _ hp => (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs).1) hp)).2
  have hF {s : Finset ℕ} (hs : s ∈ U) : (modulusOf s).primeFactors = s :=
    Nat.primeFactors_prod (hprime hs)
  have heq : T = U.image modulusOf := by
    ext q
    constructor
    · intro h
      obtain ⟨hi,hsq⟩ := mem_filter.mp h
      have hqu : q ≤ P := Nat.le_of_lt_succ (mem_range.mp hi)
      have he : modulusOf q.primeFactors = q := Nat.prod_primeFactors_of_squarefree hsq
      refine mem_image.mpr ⟨q.primeFactors,mem_filter.mpr ⟨mem_powerset.mpr ?_,by rwa [he]⟩,he⟩
      intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hqu)),
        (Nat.mem_primeFactors.mp hp).1⟩
    · intro h
      obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      have hsqp := Nat.squarefree_prod_primeFactors (modulusOf s)
      rw [hF hs] at hsqp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2),hsqp⟩
  have hinj : Set.InjOn modulusOf (U : Set (Finset ℕ)) := by
    intro s hs t ht he
    exact (hF hs).symm.trans ((congrArg Nat.primeFactors he).trans (hF ht))
  calc
    _ = ∑ q ∈ T, f (ramanujanMass n q) := by
      symm
      apply sum_subset (filter_subset ..)
      intro q hq hnq
      have hs : ¬Squarefree q := fun h => hnq (mem_filter.mpr ⟨hq,h⟩)
      rw [ramanujanMass_nonSquarefree n hs, hf]
    _ = ∑ s ∈ U, f (ramanujanMass n (modulusOf s)) := by rw [heq,sum_image hinj]
    _ = ∑ s ∈ U, f (localProduct n s : ℂ) :=
      sum_congr rfl (fun _ hs => by rw [ramanujanMass_support n (hprime hs)])
    _ = _ := sum_filter ..

/-- Absolute convergence follows from the uniform weighted Euler-product bound. -/
theorem ramanujanMass_summable {n : ℕ} (hn : 0 < n) :
    Summable (ramanujanMass n) := by
  obtain ⟨C, hC, hbound⟩ := weighted_euler_bound (show (0 : ℝ) < 1 by norm_num)
  refine summable_norm_iff.mp (summable_of_sum_range_le (c := C * (n : ℝ) ^ (1 : ℝ))
    (fun _ => norm_nonneg _) ?_)
  rintro (_ | P)
  · rw [range_zero, sum_empty]
    positivity
  rw [sum_by_support n P (fun z => ‖z‖) (by simp)]
  refine le_trans ?_ ((weighted_singular_sum n P).le.trans (hbound n P hn))
  refine sum_le_sum fun s hs => ?_
  have hprime : ∀ p ∈ s, Nat.Prime p :=
    fun _ hp => (mem_filter.mp ((mem_powerset.mp hs) hp)).2
  have hpos : 1 ≤ modulusOf s := prod_pos fun p hp => (hprime p hp).pos
  have hsq : 1 ≤ Real.sqrt (modulusOf s) := Real.one_le_sqrt.mpr (by exact_mod_cast hpos)
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) hsq
  · positivity

/-- The real part in the definition discards nothing. -/
theorem singularSeries_hasSum {n : ℕ} (hn : 0 < n) :
    HasSum (ramanujanMass n) (singularSeries n : ℂ) := by
  have heq : (singularSeries n : ℂ) = ∑' q : ℕ, ramanujanMass n q := by
    rw [singularSeries, Complex.ofReal_tsum]
    refine tsum_congr fun q => ?_
    by_cases hq : Squarefree q
    · have hprime : ∀ p ∈ q.primeFactors, Nat.Prime p :=
        fun _ hp => (Nat.mem_primeFactors.mp hp).1
      have h := ramanujanMass_support n hprime
      rw [show modulusOf q.primeFactors = q from Nat.prod_primeFactors_of_squarefree hq] at h
      rw [h, Complex.ofReal_re]
    · simp [ramanujanMass_nonSquarefree n hq]
  rw [heq]
  exact (ramanujanMass_summable hn).hasSum

theorem positive_phase {n : ℕ} (hn : 0 < n) :
    HasSum (fun q : ℕ =>
      (((moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          Complex.exp (2 * Real.pi * Complex.I * n * (a : ℂ) / q))
      (singularSeries n : ℂ) := by
  simpa only [ramanujanMass, rationalPhase, Complex.star_def,
    map_mul, map_div₀, map_pow, map_sum, map_intCast, map_natCast, map_neg,
    map_ofNat, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul,
    mul_neg, neg_neg, div_pow] using (singularSeries_hasSum hn).star

noncomputable def term (n q : ℕ) : ℂ :=
  (((moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
    ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      Complex.exp (2 * Real.pi * Complex.I * n * (a : ℂ) / q)

noncomputable def S (n : ℕ) : ℝ := (∑' q : ℕ+, term n q).re

theorem positive_moduli {n : ℕ} (hn : 0 < n) :
    HasSum (fun q : ℕ+ => term n q) (singularSeries n : ℂ) := by
  rw [hasSum_pnat_iff (f := term n), show term n 0 = 0 by simp [term], add_zero]
  exact positive_phase hn

end HxModuli

theorem Conjectures.Goldbach.Hx1454PositiveModuli : (by
  classical
  exact
    let term := fun (n q : ℕ) => (((ArithmeticFunction.moebius q : ℤ) : ℂ)^2 / (q.totient : ℂ)^2) *
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), Complex.exp (2 * Real.pi * Complex.I * n * (a : ℂ) / q)
    let S := fun n : ℕ => (∑' q : ℕ+, term n q).re
    ∀ n : ℕ, 0 < n → HasSum (fun q : ℕ+ => term n q) (S n : ℂ)) := by
  intro f S n hn
  have h := HxModuli.positive_moduli hn
  change HasSum (fun q : ℕ+ => HxModuli.term n q)
    (((∑' q : ℕ+, HxModuli.term n q).re : ℝ) : ℂ)
  rw [h.tsum_eq, Complex.ofReal_re]
  exact h
