import Mathlib

noncomputable section
open Finset Real
namespace SigmaSources

/-! Decompose each divisor sum into its radical and its excess valuations. -/

def R (m : ℕ) : ℕ := ∏ q ∈ m.primeFactors, q
def L (m : ℕ) : ℝ := ∑ q ∈ m.primeFactors, ((m.factorization q : ℝ)-1) * log q
def A (N p : ℕ) := (p ^ N.factorization p).divisors.sum id
def T (N q : ℕ) := (N.primeFactors.filter fun p => q ∣ A N p).card

variable {N p q m : ℕ}

lemma rpos (m : ℕ) : 0 < R m :=
  prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos

lemma rle (hm : 0 < m) : log (R m) ≤ log m :=
  log_le_log (by exact_mod_cast rpos m)
    (by exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))

lemma logr (m : ℕ) : log (R m) = ∑ q ∈ m.primeFactors, log q := by
  rw [R, Nat.cast_prod]
  exact log_prod fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero

lemma logn (hm : 0 < m) :
    log m = ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * log q := by
  have he : (m : ℝ) = ∏ q ∈ m.primeFactors, (q : ℝ) ^ m.factorization q := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hm.ne')
  have h : ∀ q ∈ m.primeFactors, (q : ℝ) ^ m.factorization q ≠ 0 := by
    intro q hq
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero)
  exact (congrArg log he).trans (by rw [log_prod h]; simp only [log_pow])

lemma log_split (hm : 0 < m) : log m = log (R m) + L m := by
  rw [logn hm, logr, L, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  ring

lemma one_le_exp (hq : q ∈ m.primeFactors) : (1 : ℝ) ≤ m.factorization q := by
  have h : m.factorization q ≠ 0 := by
    obtain ⟨hp, hd, hm⟩ := Nat.mem_primeFactors.mp hq
    rw [Ne, Nat.factorization_eq_zero_iff]
    exact not_or.mpr ⟨not_not.mpr hp, not_or.mpr ⟨not_not.mpr hd, hm⟩⟩
  exact_mod_cast (show 1 ≤ m.factorization q by omega)

lemma nonnegL (m : ℕ) : 0 ≤ L m :=
  sum_nonneg fun q hq => mul_nonneg (sub_nonneg.mpr (one_le_exp hq)) (log_natCast_nonneg q)

lemma apos (N : ℕ) (hp : Nat.Prime p) : 0 < A N p := by
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ hp.ne_zero), by simp⟩

lemma aprod (hn : 0 < N) (hp : N.Perfect) :
    ∏ p ∈ N.primeFactors, A N p = 2*N := by
  rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp hp,
    ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
  refine prod_congr rfl fun p hp' => ?_
  rw [A, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp')]
  simp

lemma total (hn : 0 < N) (hp : N.Perfect) :
    log (2*(N:ℝ)) = (∑ p ∈ N.primeFactors, log (R (A N p))) +
      ∑ p ∈ N.primeFactors, L (A N p) := by
  have he : 2*(N:ℝ) = ∏ p ∈ N.primeFactors, (A N p : ℝ) := by
    exact_mod_cast (aprod hn hp).symm
  rw [he, log_prod, ← sum_add_distrib]
  · exact sum_congr rfl fun p h => log_split (apos N (Nat.prime_of_mem_primeFactors h))
  · intro p h
    exact_mod_cast (apos N (Nat.prime_of_mem_primeFactors h)).ne'

/-! Count the repeated prime factors by target, then sum by source. -/

def excess (m q : ℕ) : ℝ :=
  ((m.factorization q : ℝ) - (if q ∣ m then 1 else 0)) * log q

lemma sub_excess (hm : 0 < m) (U : Finset ℕ) (hU : ∀ q ∈ U, Nat.Prime q) :
    ∑ q ∈ U, excess m q ≤ L m := by
  let f (q : ℕ) := ((m.factorization q : ℝ)-1) * log q
  have hsub : U.filter (fun q => q ∣ m) ⊆ m.primeFactors := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hU q h1, h2, hm.ne'⟩
  calc
    _ = ∑ q ∈ U.filter (fun q => q ∣ m), f q := by
      rw [sum_filter]
      refine sum_congr rfl fun q _ => ?_
      by_cases hd : q ∣ m
      · simp [excess, hd, f]
      · simp [excess, hd, Nat.factorization_eq_zero_of_not_dvd hd]
    _ ≤ L m := sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
      mul_nonneg (sub_nonneg.mpr (one_le_exp hq)) (log_natCast_nonneg q)

lemma column (hn : 0 < N) (hp : N.Perfect) (q : ℕ) (h : 2 * T N q ≤ N.factorization q) :
    (N.factorization q : ℝ) * log q ≤ 2 * ∑ p ∈ N.primeFactors, excess (A N p) q := by
  have ha : ∀ p ∈ N.primeFactors, A N p ≠ 0 :=
    fun p h => (apos N (Nat.prime_of_mem_primeFactors h)).ne'
  have hval : ∑ p ∈ N.primeFactors, (A N p).factorization q =
      Nat.factorization 2 q + N.factorization q := by
    rw [← Nat.factorization_prod_apply ha, aprod hn hp,
      Nat.factorization_mul (by decide : 2 ≠ 0) hn.ne']
    rfl
  have ht : (∑ p ∈ N.primeFactors, if q ∣ A N p then (1 : ℝ) else 0) = T N q := by
    rw [← sum_filter]
    simp [T]
  unfold excess
  rw [← sum_mul, sum_sub_distrib, ht, ← Nat.cast_sum, hval, Nat.cast_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg q)
  have h' : 2 * (T N q : ℝ) ≤ N.factorization q := by exact_mod_cast h
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.factorization 2 q)]

lemma few_sources (hn : 0 < N) (hp : N.Perfect) :
    (∑ q ∈ N.primeFactors.filter (fun q => 2*T N q ≤ N.factorization q),
      (N.factorization q : ℝ)*log q) ≤ 2 * ∑ p ∈ N.primeFactors, L (A N p) := by
  refine (sum_le_sum (fun q hq => column hn hp q (mem_filter.mp hq).2)).trans ?_
  rw [← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun p h => sub_excess (apos N (Nat.prime_of_mem_primeFactors h)) _
    fun q hq => Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1

/-! Apply the assumed abc inequality to 1 + (p-1) A = p^(e+1). -/

lemma logr_mul (hm : m ≠ 0) (hn : N ≠ 0) : log (R (m*N)) ≤ log (R m) + log (R N) := by
  rw [logr, Nat.primeFactors_mul hm hn, logr, logr, ← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun q _ => log_natCast_nonneg q)

lemma logr_pow (hp : Nat.Prime p) (e : ℕ) : log (R (p^(e+1))) = log p := by
  rw [logr, Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hp, sum_singleton]

def Bound (δ C : ℝ) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
    ((x+y : ℕ) : ℝ) ≤ C * (R (x*y*(x+y)) : ℝ)^(1+δ)

lemma local_bound {δ C : ℝ} (hδ : 0 < δ) (hc : 0 < C) (habc : Bound δ C)
    (N : ℕ) (hp : Nat.Prime p) :
    (N.factorization p : ℝ) * log p ≤
      log C + (1+δ) * log (R (A N p)) + (1+2*δ) * log p := by
  let e := N.factorization p
  let y := A N p * (p-1)
  have hy : 0 < y := Nat.mul_pos (apos N hp) (Nat.sub_pos_of_lt hp.one_lt)
  have he : 1 + y = p^(e+1) := by
    have hg : y = p^(e+1)-1 := by
      unfold y A
      rw [Nat.sum_divisors_prime_pow hp]
      exact geom_sum_mul_of_one_le hp.one_lt.le _
    have hge := Nat.one_le_pow (e+1) p hp.pos
    omega
  have hr : log (R (y * p^(e+1))) ≤ log (R (A N p)) + 2 * log p := by
    have h1 := logr_mul hy.ne' (pow_ne_zero (e+1) hp.ne_zero)
    rw [logr_pow hp e] at h1
    have h2 := logr_mul (apos N hp).ne' (Nat.sub_ne_zero_of_lt hp.one_lt)
    have h3 := rle (Nat.sub_pos_of_lt hp.one_lt)
    have h4 : log ((p-1 : ℕ) : ℝ) ≤ log p :=
      log_le_log (by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt)
        (by exact_mod_cast Nat.sub_le p 1)
    change log (R y) ≤ _ at h2
    linarith only [h1,h2,h3,h4]
  have h := habc 1 y (by decide) hy (Nat.coprime_one_left _)
  rw [he, one_mul, Nat.cast_pow] at h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hR : (0 : ℝ) < (R (y*p^(e+1)) : ℝ) := by exact_mod_cast rpos _
  have hl := log_le_log (by positivity) h
  rw [log_mul hc.ne' (by positivity), log_rpow hR, log_pow, Nat.cast_add, Nat.cast_one] at hl
  change (e : ℝ)*log p ≤ _
  linarith only [hl, mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1+δ)]

/-! The constant in abc occurs once per source. All but a bounded
set of primes absorb that cost in a small multiple of their logarithm. -/

lemma absorb {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ,
      (∑ _p ∈ N.primeFactors, log C) ≤ δ * log (R N) + D := by
  obtain ⟨K, hK⟩ := exists_nat_gt (exp (log C / δ))
  refine ⟨K * |log C|, by positivity, fun N => ?_⟩
  let g (p : ℕ) := if p < K then |log C| else 0
  have hg : ∑ p ∈ N.primeFactors, g p ≤ K * |log C| := by
    unfold g
    rw [← sum_filter]
    have sub : N.primeFactors.filter (fun p => p < K) ⊆ range K := by
      intro p h
      exact mem_range.mpr (mem_filter.mp h).2
    apply (sum_le_sum_of_subset_of_nonneg (f := fun _ => |log C|) sub
      (fun _ _ _ => abs_nonneg _)).trans
    simp
  rw [logr, mul_sum]
  apply le_trans _ (add_le_add_right hg _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  unfold g
  by_cases h : p < K
  · rw [ite_eq_left h]
    exact (le_abs_self _).trans (le_add_of_nonneg_left
      (mul_nonneg hδ.le (log_natCast_nonneg p)))
  · rw [ite_eq_right h, add_zero, mul_comm, ← div_le_iff₀ hδ]
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    exact (le_log_iff_exp_le hpos).mpr (hK.le.trans (by exact_mod_cast le_of_not_gt h))

lemma all_sources {δ C D : ℝ} (hδ : 0 < δ) (hc : 0 < C) (habc : Bound δ C)
    (hd : ∀ N : ℕ, (∑ _p ∈ N.primeFactors, log C) ≤ δ * log (R N) + D)
    (hn : 0 < N) :
    log N ≤ D + (1 + δ) * (∑ p ∈ N.primeFactors, log (R (A N p))) +
      (1 + 3*δ) * log (R N) := by
  have h := sum_le_sum (s := N.primeFactors) fun p h =>
    local_bound hδ hc habc N (Nat.prime_of_mem_primeFactors h)
  rw [← logn hn, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← logr] at h
  linarith only [h, hd N]

end SigmaSources
open SigmaSources

theorem Conjectures.OddPerfect.RedPerfectHighExponentsFewSources : (by
  classical
  exact
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ,
      0 < x → 0 < y → Nat.Coprime x y →
        ((x+y : ℕ) : ℝ) ≤ C * (rad (x*y*(x+y)) : ℝ)^(1+ε)) →

    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, Odd N → N.Perfect →
      let P := N.primeFactors
      let A := fun p : ℕ => (p^(N.factorization p)).divisors.sum id
      let t := fun q : ℕ => (P.filter fun p => q ∣ A p).card
      let B := ∑ p ∈ P, ∑ q ∈ (A p).primeFactors,
        (((A p).factorization q : ℝ)-1)*Real.log q
      Real.log (2*(N:ℝ)) = (∑ p ∈ P, Real.log (rad (A p))) + B ∧
      B ≤ Real.log (rad N) + ε*Real.log N + C ∧
      (∑ q ∈ P.filter (fun q => 2*t q ≤ N.factorization q),
        (N.factorization q : ℝ)*Real.log q) ≤ 2*B) := by
  intro rad habc ε hε
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C, hc, hC⟩ := habc δ hδ
  obtain ⟨D, hd, hD⟩ := absorb hδ C
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨D + (1+δ)*log 2, by positivity, ?_⟩
  intro N ho hp P F t B
  have hn : 0 < N := ho.pos
  have he := total hn hp
  refine ⟨he, ?_, few_sources hn hp⟩
  have hl := all_sources hδ hc hC hD hn
  have hnn : 0 ≤ B := sum_nonneg (fun p _ => nonnegL (A N p))
  change log (2*(N:ℝ)) = (∑ p ∈ N.primeFactors, log (R (A N p))) + B at he
  rw [log_mul (by norm_num) (by positivity)] at he
  change B ≤ log (R N) + ε*log N + (D + (1+δ)*log 2)
  have hε' : ε = 4*δ := by unfold δ; ring
  rw [hε']
  linarith only [hl, he, congrArg (fun y : ℝ => δ*y) he,
    mul_nonneg hδ.le hnn, mul_le_mul_of_nonneg_left (rle hn) hδ.le]
