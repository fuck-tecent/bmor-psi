import Conjectures.Goldbach.GrhGoldbachExceptionDensity

/-
Adapted from Goldbach19/GoldbachTransfer.lean, goldbach-19-8, commit a1e203b0
https://github.com/czynb666/goldbach-19-8/blob/a1e203b0e313cec3c4027392e8e6724ce1237891/lean/Goldbach19/GoldbachTransfer.lean
Changes include restricting to the lower bound, changing the namespace,
conjugating the phase and reindexing the series over positive moduli.
Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang

The original manuscript, formal proof modules, examples, verification scripts and
documentation in this repository are licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0).

https://creativecommons.org/licenses/by/4.0/
https://creativecommons.org/licenses/by/4.0/legalcode.en

Please credit all five authors, identify any changes, and link to the
license. This license covers the rights the contributors can grant. There
is no warranty of correctness.

-/

namespace HxLowerAux

open Finset ArithmeticFunction GoldbachDensity GoldbachDensityTransfer Filter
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

/-- The finite product truncation is also the complex Ramanujan sum
over all denominators up through P, with the negative phase. -/
theorem sum_ramanujanMass (n P : ℕ) :
    ∑ q ∈ range (P + 1), ramanujanMass n q = (truncatedSingular n P : ℂ) := by
  apply Complex.ext
  · rw [Complex.re_sum, sum_by_support n P Complex.re (by simp)]
    simp only [Complex.ofReal_re, truncatedSingular]
  · rw [Complex.im_sum, sum_by_support n P Complex.im (by simp)]
    simp

/-- The finite denominator truncations tend to the exact singular series. -/
theorem truncatedSingular_tendsto {n : ℕ} (hn : 0 < n) :
    Tendsto (truncatedSingular n) atTop (𝓝 (singularSeries n)) := by
  have hs := Complex.hasSum_re (singularSeries_hasSum hn)
  rw [Complex.ofReal_re] at hs
  refine (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr' ?_
  refine Eventually.of_forall fun P => ?_
  change (∑ q ∈ range (P + 1), (ramanujanMass n q).re) = truncatedSingular n P
  rw [sum_by_support n P Complex.re (by simp)]
  simp only [Complex.ofReal_re, truncatedSingular]

/-- An absolute floor for every positive even n, obtained by passing
to the limit for fixed n in the finite singular-series lower bound. -/
theorem singularSeries_lower {n : ℕ} (hn : 0 < n) (he : Even n) :
    1 / 2 ≤ singularSeries n := by
  obtain ⟨P₀,hP₀⟩ := truncated_singular_positive
  refine ge_of_tendsto (truncatedSingular_tendsto hn) ?_
  filter_upwards [eventually_ge_atTop P₀, eventually_ge_atTop n] with P hP hpn
  have h1 : 1 ≤ P := by omega
  exact hP₀ P hP n hn (hpn.trans (le_self_pow₀ h1 (by norm_num))) he

end HxLowerAux

open HxLowerAux GoldbachDensity

theorem Conjectures.Goldbach.Hx1454Lower : (by
  classical
  exact
    let term := fun (n q : ℕ) => (((ArithmeticFunction.moebius q : ℤ) : ℂ)^2 / (q.totient : ℂ)^2) *
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), Complex.exp (2 * Real.pi * Complex.I * n * (a : ℂ) / q)
    let S := fun n : ℕ => (∑' q : ℕ+, term n q).re
    ∀ n : ℕ, 0 < n → Even n → 1/2 ≤ S n) := by
  classical
  intro term S n hn he
  have hterm (q : ℕ) : term n q = starRingEnd ℂ (ramanujanMass n q) := by
    simp only [term, ramanujanMass, rationalPhase, div_pow, map_mul, map_div₀, map_pow,
      map_intCast, map_natCast, map_sum, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I, map_neg, map_ofNat, mul_neg, neg_mul, neg_neg]
  have hzero : ramanujanMass n 0 = 0 := by simp [ramanujanMass]
  have hsum := (singularSeries_hasSum hn).tsum_eq
  rw [(ramanujanMass_summable hn).tsum_eq_zero_add, hzero, zero_add] at hsum
  change 1 / 2 ≤ (∑' q : ℕ+, term n q).re
  rw [tsum_pnat_eq_tsum_succ (f := term n)]
  simp only [hterm, ← Complex.conj_tsum, Complex.conj_re, hsum, Complex.ofReal_re]
  exact singularSeries_lower hn he
