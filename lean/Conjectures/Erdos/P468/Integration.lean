import Mathlib

/-!
# Erdős problem 468. Unboundedly many new sums of initial nonunit divisors

For a large parameter y, choose n = A P with A the square of lcm(1,…,y)
and P prime in [X,2X], congruent to 1 modulo 4. Deleting the j largest
divisors gives K distinct prefixes. The congruence forces any collision
into one of two exceptional sets. A finite exponential moment and a uniform
two-residue sieve bound their sizes. The surviving P works for all j.

The last theorem is the frozen statement, including its quantification over
all smaller natural numbers. The two auxiliary sets and all estimates are
defined and proved below.
-/

/-! ## Finite prefixes, prime estimates and the two appendices -/

section P468Integration

section P468Boundary

open Finset
namespace P468Check

def cutSum (n c : ℕ) : ℕ := (n.divisors.filter (fun d => 1 < d ∧ d ≤ c)).sum id
def D (n : ℕ) : Set ℕ := {s | ∃ c : ℕ, 1 < c ∧ c ∣ n ∧ s = cutSum n c}
def Fresh (n : ℕ) : Set ℕ := {s | s ∈ D n ∧ ∀ m : ℕ, m < n → s ∉ D m}

theorem D_zero : D 0 = {0} := by
  ext s
  change (∃ c : ℕ, 1 < c ∧ c ∣ 0 ∧ s = cutSum 0 c) ↔ s = 0
  constructor
  · rintro ⟨c, _, _, rfl⟩
    simp [cutSum]
  · rintro rfl
    exact ⟨2, by decide, dvd_zero _, by simp [cutSum]⟩

theorem D_one : D 1 = ∅ := by
  ext s
  simp [D, Nat.dvd_one]

theorem zero_case : ∃ n : ℕ, 0 ≤ (Fresh n).ncard := ⟨1, Nat.zero_le _⟩

theorem D_pos {n a : ℕ} (hn : 0 < n) (ha : a ∈ D n) : 1 < a := by
  obtain ⟨c, hc, hd, rfl⟩ := ha
  apply lt_of_lt_of_le hc
  have hmem : c ∈ n.divisors.filter (fun d => 1 < d ∧ d ≤ c) :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,hc,le_rfl⟩
  exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem

theorem D_finite (n : ℕ) : (D n).Finite := by
  by_cases hn : n = 0
  · rw [hn, D_zero]
    exact Set.finite_singleton _
  refine ((n.divisors.finite_toSet).image (cutSum n)).subset ?_
  rintro s ⟨c, _, hc, rfl⟩
  exact ⟨c, Nat.mem_divisors.mpr ⟨hc, hn⟩, rfl⟩

theorem with_one {n c : ℕ} (hn : 0 < n) (hc : 1 < c) :
    (n.divisors.filter (fun d => d ≤ c)).sum id = 1 + cutSum n c := by
  have eq : (n.divisors.filter (fun d => d ≤ c)) =
      insert 1 (n.divisors.filter (fun d => 1 < d ∧ d ≤ c)) := by
    ext d
    simp only [mem_insert, mem_filter]
    constructor
    · rintro ⟨hd, hle⟩
      have := Nat.pos_of_mem_divisors hd
      by_cases h : d = 1
      · exact .inl h
      · exact .inr ⟨hd, by omega, hle⟩
    · rintro (rfl | ⟨hd, _, hle⟩)
      · exact ⟨Nat.one_mem_divisors.mpr hn.ne', hc.le⟩
      · exact ⟨hd, hle⟩
  rw [eq, sum_insert (by simp)]
  rfl

/-- The top block is exactly the image of 1,...,j under i ↦ n/i. -/
theorem cut_top {n j : ℕ} (hl : j+1 < n) (hd : ∀ i ∈ Icc 1 (j+1), i ∣ n) :
    let c := n / (j+1)
    1 < c ∧ c ∣ n ∧
    1 + cutSum n c + (∑ i ∈ Icc 1 j, n / i) = n.divisors.sum id := by
  have hn : 0 < n := by omega
  have hd₁ := hd (j+1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hc : 1 < n / (j+1) := (Nat.lt_div_iff_mul_lt' hd₁ _).mpr (by simpa)
  let c := n / (j+1)
  refine ⟨hc, Nat.div_dvd_of_dvd hd₁, ?_⟩
  have hcut : (n.divisors.filter (fun d => ¬ d ≤ c)).sum id =
      ∑ i ∈ Icc 1 j, n / i := by
    rw [sum_filter, ← Nat.sum_div_divisors n (fun i => if ¬ i ≤ c then id i else 0)]
    change (∑ i ∈ n.divisors, if ¬ n / i ≤ c then n / i else 0) = _
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    rw [mem_filter, mem_Icc, not_le]
    constructor
    · rintro ⟨hi, hlo⟩
      have ht := (Nat.div_lt_div_left hn.ne' hd₁ (Nat.dvd_of_mem_divisors hi)).mp hlo
      exact ⟨Nat.pos_of_mem_divisors hi, by omega⟩
    · rintro ⟨hi,hij⟩
      have hdi := hd i (mem_Icc.mpr ⟨hi, by omega⟩)
      exact ⟨Nat.mem_divisors.mpr ⟨hdi,hn.ne'⟩, (Nat.div_lt_div_left hn.ne' hd₁ hdi).mpr
        (by omega)⟩
  change 1 + cutSum n c + _ = _
  rw [← with_one hn hc, ← hcut]
  exact sum_filter_add_sum_filter_not _ _ _

theorem fresh_card {n k : ℕ} (s : ℕ → ℕ)
    (hs : ∀ j ∈ Icc 1 k, s j ∈ D n ∧ 0 < s j)
    (hi : Set.InjOn s ↑(Icc 1 k))
    (hex : ∀ j ∈ Icc 1 k, ∀ m : ℕ, 0 < m → m < n → s j ∉ D m) :
    k ≤ (Fresh n).ncard := by
  have hf : (Fresh n).Finite := (D_finite n).subset (fun _ h => h.1)
  have sub : ↑((Icc 1 k).image s) ⊆ Fresh n := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    refine ⟨(hs j hj).1, fun m hmn => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [D_zero, Set.mem_singleton_iff]
      exact (hs j hj).2.ne'
    · exact hex j hj m hm hmn
  have h := Set.ncard_le_ncard sub hf
  rw [Set.ncard_coe_finset, card_image_of_injOn hi, Nat.card_Icc] at h
  simpa using h

/-- The two bad sets must cover collisions at every j before P is selected. -/
theorem finish {k K A : ℕ} (P E₁ E₂ : Finset ℕ) (s : ℕ → ℕ → ℕ)
    (hk : k ≤ K) (hcount : E₁.card + E₂.card < P.card)
    (hs : ∀ p ∈ P, ∀ j ∈ Icc 1 K, s p j ∈ D (A*p) ∧ 0 < s p j)
    (hi : ∀ p ∈ P, Set.InjOn (s p) ↑(Icc 1 K))
    (hc : ∀ p ∈ P, ∀ j ∈ Icc 1 K, ∀ m : ℕ, 0 < m → m < A*p →
      s p j ∈ D m → p ∈ E₁ ∪ E₂) :
    ∃ n, k ≤ (Fresh n).ncard := by
  obtain ⟨p,hp,he⟩ := exists_mem_notMem_of_card_lt_card
    ((card_union_le E₁ E₂).trans_lt hcount)
  exact ⟨A*p, hk.trans (fresh_card (s p) (hs p hp) (hi p hp)
    (fun j hj m hm hmn h => he (hc p hp j hj m hm hmn h)))⟩

-- Only a conversion of a hypothesis to the frozen type.
theorem to_frozen (h : ∀ k : ℕ, ∃ n, k ≤ (Fresh n).ncard) :
(
letI := Classical.propDecidable;
let D (n : ℕ) : Set ℕ :=
  {s : ℕ | ∃ c : ℕ, 1 < c ∧ c ∣ n ∧
    s = (n.divisors.filter (fun d => 1 < d ∧ d ≤ c)).sum id};
∀ k : ℕ, ∃ n : ℕ, k ≤ Set.ncard {s : ℕ | s ∈ D n ∧ ∀ m : ℕ, m < n → s ∉ D m}
) := by
  let := Classical.propDecidable
  have hk (n c : ℕ) :
      (n.divisors.filter (fun d => 1 < d ∧ d ≤ c)).sum id = cutSum n c := by
    unfold cutSum
    congr 1
    ext d
    simp only [mem_filter]
  simp only [hk]
  exact h

end P468Check
end P468Boundary
section P468Dyadic

open Finset Filter Topology
namespace P468Check

def ap (n : ℕ) : Finset ℕ :=
  (Ioc 0 n).filter fun p => p.Prime ∧ p ≡ 1 [MOD 4]

noncomputable def pi4 (x : ℝ) : ℝ := (ap ⌊x⌋₊).card

theorem ap_limit : Tendsto (fun x : ℝ => pi4 x * Real.log x / x) atTop (𝓝 (1/2)) := by
  have h := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 4) (a := 1) (by decide)
  rw [show Nat.totient 4 = 2 by decide, Nat.cast_ofNat, ← one_div] at h
  exact h

theorem diff_limit :
    Tendsto (fun x : ℝ => (pi4 (2*x) - pi4 x) * Real.log x / x) atTop (𝓝 (1/2)) := by
  have h₂ : Tendsto (fun x : ℝ => 2*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h₀ : Tendsto (fun x : ℝ => Real.log 2 / Real.log (2*x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp h₂)
  have h := (((ap_limit.comp h₂).const_mul 2).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h₀)).sub ap_limit
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hpos : 0 < x := by linarith
  have hl := Real.log_pos (show 1 < 2*x by linarith)
  field_simp
  rw [Real.log_mul (by norm_num) hpos.ne']
  ring

def candidates (X : ℕ) : Finset ℕ :=
  (Icc X (2*X)).filter fun p => p.Prime ∧ p ≡ 1 [MOD 4]

theorem dyadic_lower :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / (4 * Real.log X) ≤ ((candidates X).card : ℝ) := by
  have hl := (diff_limit.comp tendsto_natCast_atTop_atTop).eventually_const_lt
    (show (1/4 : ℝ) < 1/2 by norm_num)
  filter_upwards [hl, eventually_gt_atTop (1 : ℕ)] with X hx hX
  have hpos : (0 : ℝ) < X := by positivity
  have hlog := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast hX)
  have hs : ap X ⊆ ap (2*X) := by
    intro p hp
    simp only [ap, mem_filter, mem_Ioc] at *
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have sub : ap (2*X) \ ap X ⊆ candidates X := by
    intro p hp
    have hp := Finset.mem_sdiff.mp hp
    simp only [ap, candidates, mem_filter, mem_Ioc, mem_Icc] at hp ⊢
    have : ¬ p ≤ X := fun h => hp.2 ⟨⟨hp.1.1.1,h⟩, hp.1.2⟩
    exact ⟨⟨by omega, hp.1.1.2⟩, hp.1.2⟩
  have hcard : pi4 (2*(X:ℝ)) - pi4 X ≤ ((candidates X).card : ℝ) := by
    unfold pi4
    rw [show 2*(X:ℝ) = ((2*X:ℕ):ℝ) by push_cast; rfl, Nat.floor_natCast,
      Nat.floor_natCast, ← Nat.cast_sub (card_le_card hs), ← card_sdiff_of_subset hs]
    exact_mod_cast card_le_card sub
  apply le_trans _ hcard
  simp only [Function.comp_apply] at hx
  field_simp at hx ⊢
  linarith
end P468Check
end P468Dyadic
section P468Bonferroni

open Finset
namespace P468Check

def trunc (T : Finset ℕ) (a : ℕ) : ℤ :=
  ∑ J ∈ T.powerset, if J.card ≤ a then (-1 : ℤ) ^ J.card else 0

theorem trunc_formula (T : Finset ℕ) (a : ℕ) :
    trunc T a = ∑ i ∈ range (a+1), (-1 : ℤ)^i * (T.card.choose i : ℤ) := by
  unfold trunc
  rw [sum_powerset_apply_card (fun i => if i ≤ a then (-1 : ℤ)^i else 0)]
  simp only [nsmul_eq_mul, mul_ite, mul_zero, ← sum_filter]
  let S := (range (T.card + 1)).filter fun i => i ≤ a
  have hs : S ⊆ range (a+1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  conv_rhs => enter [2,i]; rw [mul_comm]
  apply sum_subset hs
  intro i hi hn
  have h : T.card < i := by
    by_contra! he
    exact hn (mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa using hi⟩)
  simp [Nat.choose_eq_zero_of_lt h]

theorem trunc_nonempty {T : Finset ℕ} (h : T.Nonempty) (a : ℕ) :
    trunc T a = (-1 : ℤ)^a * ((T.card - 1).choose a : ℤ) := by
  rw [trunc_formula, ← Int.alternating_sum_range_choose_eq_choose]
  rw [Nat.sub_add_cancel (card_pos.mpr h)]

theorem bonferroni (T : Finset ℕ) (h : ℕ) :
    trunc T (2*h+1) ≤ (if T = ∅ then (1 : ℤ) else 0) ∧
      (if T = ∅ then (1 : ℤ) else 0) ≤ trunc T (2*h) := by
  rcases T.eq_empty_or_nonempty with ht | ht
  · simp [ht, trunc]
  · rw [ite_eq_right ht.ne_empty, trunc_nonempty ht, trunc_nonempty ht, pow_succ, pow_mul]
    simp
end P468Check
end P468Bonferroni
section P468Moment

open Finset
namespace P468Check

theorem pos_moment (Z : ℕ) (R : Finset ℕ) (a : ℕ → ℝ)
    (hp : ∀ p ∈ R, p.Prime) (ha : ∀ p ∈ R, 0 ≤ a p) :
    (∑ m ∈ Ioc 0 Z, ∏ p ∈ R, (1 + if p ∣ m then a p else 0)) ≤
    (Z:ℝ) * ∏ p ∈ R, (1 + a p / p) := by
  have hd (J : Finset ℕ) (hJ : J ⊆ R) (m : ℕ) :
      (∀ p ∈ J, p ∣ m) ↔ (∏ p ∈ J, p) ∣ m := by
    constructor
    · apply Finset.prod_dvd_of_isRelPrime (s := id)
      intro p h₁ q h₂ hne
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hp p (hJ h₁)) (hp q (hJ h₂))).mpr hne)
    · exact fun h p hpm => (Finset.dvd_prod_of_mem id hpm).trans h
  simp_rw [prod_one_add, prod_ite_zero]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun J hJ => ?_
  have hj := mem_powerset.mp hJ
  simp_rw [hd J hj]
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul,
      prod_div_distrib, ← Nat.cast_prod]
  calc
    _ ≤ (Z:ℝ) / ((∏ p ∈ J, p : ℕ) : ℝ) * (∏ p ∈ J, a p) :=
      mul_le_mul_of_nonneg_right Nat.cast_div_le
        (prod_nonneg (fun p h => ha p (hj h)))
    _ = _ := by ring

theorem exp_moment (Z : ℕ) (R : Finset ℕ) (lam : ℝ)
    (hp : ∀ p ∈ R, p.Prime) (hl : 0 ≤ lam) :
    (∑ m ∈ Ioc 0 Z, Real.exp (lam * ∑ p ∈ R with p ∣ m, (1:ℝ) / p)) ≤
    (Z:ℝ) * Real.exp (∑ p ∈ R, (Real.exp (lam / p) - 1) / p) := by
  let a := fun p : ℕ => Real.exp (lam / p) - 1
  have ha (p : ℕ) (_ : p ∈ R) : 0 ≤ a p :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  refine le_trans (le_of_eq ?_) ((pos_moment Z R a hp ha).trans ?_)
  · refine sum_congr rfl fun m _ => ?_
    rw [mul_sum, Real.exp_sum, prod_filter]
    apply prod_congr rfl
    intro p _
    by_cases h : p ∣ m <;> simp [a, h, div_eq_mul_inv]
  · rw [Real.exp_sum]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply prod_le_prod₀
    · intro p h
      have := ha p h
      positivity
    · intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
end P468Check
end P468Moment
section P468Mertens

-- P468FiniteEuler
open Finset
open ArithmeticFunction (sigma sigma_eq_sum_div sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul)
noncomputable section
namespace P468Finite

def factor (p : ℕ) := (1 - 1 / (p : ℝ))⁻¹
def loss (p e : ℕ) := 1 / (p : ℝ)^(e+1)

theorem factor_ge {p : ℕ} (hp : p.Prime) : 1 ≤ factor p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp' : 0 < (p:ℝ) := by linarith
  have h₀ : 0 < 1 - 1 / (p:ℝ) := sub_pos.mpr ((div_lt_one hp').mpr h)
  unfold factor
  rw [← one_div, le_div_iff₀ h₀, one_mul]
  exact sub_le_self _ (by positivity)

theorem geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (∑ i ∈ range (e+1), (p:ℝ)^i) / (p:ℝ)^e =
      factor p * (1 - loss p e) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp' : 0 < (p:ℝ) := by linarith
  have h₀ : 0 < 1 - 1 / (p:ℝ) := sub_pos.mpr ((div_lt_one hp').mpr h)
  have hs : (p:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr h.ne'
  unfold factor loss
  rw [geom_sum_eq h.ne', pow_succ]
  field_simp

theorem sigma_product {n : ℕ} (hn : n ≠ 0) :
    (sigma 1 n : ℝ) / n =
    ∏ p ∈ n.primeFactors, factor p * (1 - loss p (n.factorization p)) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  push_cast
  have hp : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p :=
    by exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  conv_lhs => rhs; rw [hp]
  rw [← prod_div_distrib]
  refine prod_congr rfl fun p h => ?_
  simpa using geom (Nat.prime_of_mem_primeFactors h) (n.factorization p)

theorem divisor_recip {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, 1 / (d:ℝ)) = (sigma 1 n : ℝ) / n := by
  rw [sigma_eq_sum_div, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun i h => ?_
  have hi := Nat.pos_of_mem_divisors h
  rw [pow_one, Nat.cast_div (Nat.dvd_of_mem_divisors h) (by positivity)]
  field_simp

theorem divisor_le {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, 1 / (d:ℝ)) ≤ ∏ p ∈ n.primeFactors, factor p := by
  rw [divisor_recip hn, sigma_product hn]
  apply prod_le_prod₀
  · intro p h
    rw [← geom (Nat.prime_of_mem_primeFactors h)]
    positivity
  · intro p h
    have hfp := factor_ge (Nat.prime_of_mem_primeFactors h)
    exact mul_le_of_le_one_right (by linarith) (sub_le_self _ (by unfold loss; positivity))

/-- Only a finite denominator set is needed. N is an auxiliary common multiple. -/
theorem finite_euler (T R : Finset ℕ) (hp : ∀ p ∈ R, p.Prime)
    (ht : ∀ d ∈ T, d ≠ 0 ∧ d.primeFactors ⊆ R) :
    (∑ d ∈ T, 1 / (d:ℝ)) ≤ ∏ p ∈ R, factor p := by
  let N := ∏ d ∈ T, d
  have hn : N ≠ 0 := prod_ne_zero_iff.mpr fun d hd => (ht d hd).1
  have sub : T ⊆ N.divisors :=
    fun d hd => Nat.mem_divisors.mpr ⟨dvd_prod_of_mem id hd, hn⟩
  have ps : N.primeFactors ⊆ R := by
    intro p h
    obtain ⟨pp, hd, _⟩ := Nat.mem_primeFactors.mp h
    obtain ⟨a, ha, hpa⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff id).mp hd
    exact (ht a ha).2 (Nat.mem_primeFactors.mpr ⟨pp, hpa, (ht a ha).1⟩)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    ((divisor_le hn).trans ?_)
  exact prod_le_prod_of_subset_of_one_le₀ ps
    (fun p h => zero_le_one.trans (factor_ge (hp p (ps h))))
    (fun p h _ => factor_ge (hp p h))

theorem full_harmonic (T R : Finset ℕ) (u : ℕ) (hp : ∀ p ∈ R, p.Prime)
    (ht : ∀ d ∈ T, u < d ∧ d.primeFactors ⊆ R) (hu : u.primesLE ⊆ R) :
    (∑ d ∈ T, 1 / (d:ℝ)) + (harmonic u:ℝ) ≤ ∏ p ∈ R, factor p := by
  have dis : Disjoint T (Icc 1 u) := disjoint_left.mpr fun d hd hi =>
    (not_le.mpr (ht d hd).1) (mem_Icc.mp hi).2
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [← sum_union dis]
  simp only [← one_div]
  apply finite_euler _ R hp
  intro d hd
  rcases mem_union.mp hd with h | h
  · exact ⟨(Nat.zero_le u |>.trans_lt (ht d h).1).ne', (ht d h).2⟩
  · obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp h
    refine ⟨by omega, fun p hpd => hu (Nat.mem_primesLE.mpr ⟨?_, Nat.prime_of_mem_primeFactors hpd⟩)⟩
    exact (Nat.le_of_dvd hd₁ (Nat.mem_primeFactors.mp hpd).2.1).trans hd₂

theorem W_lower_real (t : ℝ) (ht : 0 ≤ t) :
    Real.log t ≤ ∏ p ∈ (⌊t⌋₊).primesLE, (1 - 1 / (p:ℝ))⁻¹ := by
  apply (log_le_harmonic_floor t ht).trans
  have h := full_harmonic ∅ (⌊t⌋₊).primesLE ⌊t⌋₊ (fun _ h => Nat.prime_of_mem_primesLE h)
    (by simp) (Subset.refl _)
  simpa [factor] using h
end P468Finite
end

-- P468WUpper

/- An upper bound from finite sums and products. -/
open Finset Real
noncomputable section
namespace P468Upper

def den (J : Finset ℕ) := ∏ p ∈ J, p
def mass (S : Finset ℕ) : ℝ := ∑ J ∈ S.powerset, 1 / (den J:ℝ)
def moment (S : Finset ℕ) : ℝ := ∑ J ∈ S.powerset, log (den J) / (den J:ℝ)

theorem log_sum {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primesLE, log (p:ℝ) / p) ≤ 2 * log n := by
  have count (m : ℕ) (hm : m ∈ Ioc 0 n) :
      (∑ p ∈ n.primesLE with p ∣ m, log (p:ℝ)) ≤ log n := by
    obtain ⟨hm₀,hmn⟩ := mem_Ioc.mp hm
    have he : n.primesLE.filter (fun p => p ∣ m) = m.primeFactors := by
      ext p
      simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
      exact ⟨fun h => ⟨h.1.2,h.2,hm₀.ne'⟩,
        fun h => ⟨⟨(Nat.le_of_dvd hm₀ h.2.1).trans hmn,h.1⟩,h.2.1⟩⟩
    rw [he, ← log_prod (fun p h => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero),
      ← Nat.cast_prod]
    apply log_le_log
    · exact Nat.cast_pos.mpr (prod_pos fun p h => (Nat.prime_of_mem_primeFactors h).pos)
    · exact_mod_cast (Nat.le_of_dvd hm₀ (Nat.prod_primeFactors_dvd m)).trans hmn
  have hcnt := sum_le_sum count
  simp_rw [sum_filter] at hcnt
  rw [sum_comm] at hcnt
  simp_rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, Nat.card_Ioc,
    Nat.sub_zero] at hcnt
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  rw [mul_sum, mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcnt (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
  have hpos : (0:ℝ) < p := Nat.cast_pos.mpr hpr.pos
  have h1 : 1 ≤ n / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by simpa using hle)
  have h2 : n ≤ 2 * (n / p) * p := by
    have hx := Nat.mod_add_div n p
    have hy := Nat.mod_lt n hpr.pos
    have hz := Nat.mul_le_mul_left p h1
    rw [mul_assoc, mul_comm (n/p)]
    omega
  have h3 : (n:ℝ) / p ≤ 2 * ((n/p:ℕ):ℝ) := (div_le_iff₀ hpos).mpr (by exact_mod_cast h2)
  convert mul_le_mul_of_nonneg_right h3 (log_natCast_nonneg p) using 1 <;> ring

theorem mass_nonneg (S : Finset ℕ) : 0 ≤ mass S := sum_nonneg (fun _ _ => by positivity)

theorem den_pos {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) {J : Finset ℕ}
    (h : J ∈ S.powerset) : 0 < den J :=
  prod_pos (fun p h' => (hp p (mem_powerset.mp h h')).pos)

theorem moment_le (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    moment S ≤ mass S * ∑ p ∈ S, log (p:ℝ) / p := by
  induction S using Finset.induction_on with
  | empty => simp [moment, den]
  | @insert p S h ih =>
    have pp := hp p (mem_insert_self ..)
    have hp' : ∀ q ∈ S, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have ppos : 0 < (p:ℝ) := Nat.cast_pos.mpr pp.pos
    have hd (J : Finset ℕ) (hj : J ∈ S.powerset) : den (insert p J) = p * den J :=
      prod_insert (fun hh => h (mem_powerset.mp hj hh))
    have m1 : mass (insert p S) = mass S + mass S / p := by
      unfold mass
      rw [sum_powerset_insert h, sum_div]
      congr 1
      apply sum_congr rfl
      intro J hj
      rw [hd J hj, Nat.cast_mul]
      ring
    have m2 : moment (insert p S) = moment S +
        (log p / p * mass S + moment S / p) := by
      unfold moment mass
      rw [sum_powerset_insert h, mul_sum, sum_div]
      congr 1
      rw [← sum_add_distrib]
      refine sum_congr rfl fun J hj => ?_
      rw [hd J hj, Nat.cast_mul, log_mul ppos.ne' (Nat.cast_pos.mpr (den_pos hp' hj)).ne']
      ring
    rw [m1,m2,sum_insert h]
    have im := ih hp'
    have hn := div_nonneg (log_natCast_nonneg p) ppos.le
    have hle := div_le_div_of_nonneg_right im ppos.le
    have hpos := mul_nonneg (div_nonneg (mass_nonneg S) ppos.le) hn
    simp only [div_eq_mul_inv] at im hle hpos ⊢
    linarith only [im, hle, hpos]

theorem mass_le {n : ℕ} (hn : 2 ≤ n) :
    mass n.primesLE ≤ 2 * (1 + 4 * log n) := by
  let S := n.primesLE
  let small := S.powerset.filter (fun J => den J ≤ n^4)
  have hp : ∀ p ∈ S, p.Prime := fun _ h => Nat.prime_of_mem_primesLE h
  have lpos : 0 < log n := log_pos (by exact_mod_cast hn : (1:ℝ) < n)
  have hm : moment S ≤ mass S * (2 * log n) :=
    (moment_le S hp).trans (mul_le_mul_of_nonneg_left (log_sum (by omega)) (mass_nonneg _))
  have ht : (∑ J ∈ small, 1 / (den J:ℝ)) ≤ 1 + 4 * log n := by
    have inj : Set.InjOn den ↑small := by
      intro J hJ I hI eq
      have hd {T : Finset ℕ} (h : T ∈ small) : (den T).primeFactors = T :=
        Nat.primeFactors_prod (fun p h' => hp p ((mem_powerset.mp (mem_filter.mp h).1) h'))
      rw [← hd hJ, eq, hd hI]
    have hs : small.image den ⊆ Icc 1 (n^4) := by
      intro d hd
      obtain ⟨J,hJ,rfl⟩ := mem_image.mp hd
      obtain ⟨hj,hb⟩ := mem_filter.mp hJ
      exact mem_Icc.mpr ⟨den_pos hp hj, hb⟩
    have hhar := harmonic_le_one_add_log (n^4)
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hhar
    simp only [Rat.cast_inv, Rat.cast_natCast, Nat.cast_pow, log_pow, Nat.cast_ofNat] at hhar
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (d:ℝ)⁻¹)
      hs (fun _ _ _ => by positivity)
    rw [sum_image inj] at hle
    simp only [one_div]
    exact hle.trans hhar
  have hmark : 4 * log n * mass S ≤
      4 * log n * (∑ J ∈ small, 1 / (den J:ℝ)) + moment S := by
    unfold small mass moment
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun J hJ => ?_
    by_cases he : den J ≤ n^4
    · rw [ite_eq_left he]
      exact le_add_of_nonneg_right (div_nonneg (log_natCast_nonneg _) (by positivity))
    · rw [ite_eq_right he, mul_zero, zero_add, mul_one_div]
      have l := Real.log_le_log (show (0:ℝ) < (n:ℝ)^4 by positivity)
        (show (n:ℝ)^4 ≤ den J by exact_mod_cast le_of_not_ge he)
      rw [log_pow, Nat.cast_ofNat] at l
      exact div_le_div_of_nonneg_right l (by positivity)
  apply le_of_mul_le_mul_left _ lpos
  change log n * mass S ≤ _
  linarith only [hmark,hm,mul_le_mul_of_nonneg_left ht (show 0 ≤ 4 * log n by positivity)]

theorem mass_prod (S : Finset ℕ) : (∏ p ∈ S, (1 + 1/(p:ℝ))) = mass S := by
  rw [prod_one_add]
  simp only [mass, den, one_div, prod_inv_distrib, Nat.cast_prod]

theorem local_factor {p : ℕ} (hp : p.Prime) :
    (1 - 1 / (p:ℝ))⁻¹ ≤ (1 + 1 / (p:ℝ)) * exp (2 * ((p:ℝ)^2)⁻¹) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < (p:ℝ) := by linarith
  have h₀ : 0 < 1 - 1 / (p:ℝ) := sub_pos.mpr ((div_lt_one hpos).mpr (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  field_simp
  rw [div_le_iff₀ (show 0 < (p:ℝ)-1 by linarith)]
  nlinarith

theorem W_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (∏ p ∈ n.primesLE, (1 - 1 / (p:ℝ))⁻¹) ≤ C * log n := by
  let B := ∑' p : ℕ, ((p:ℝ)^2)⁻¹
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(2 * (1 / log 2 + 4)) * exp (2 * B), by positivity, fun n hn => ?_⟩
  have hS : Summable (fun p : ℕ => ((p:ℝ)^2)⁻¹) := summable_nat_pow_inv.mpr (by decide)
  have hB : ∑ p ∈ n.primesLE, ((p:ℝ)^2)⁻¹ ≤ B :=
    hS.sum_le_tsum _ (fun _ _ => by positivity)
  have hle := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ n by exact_mod_cast hn)
  have hl' : 1 ≤ (1 / log 2) * log n := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h₂, one_mul]
    exact hle
  have hm := mass_le hn
  apply le_trans (prod_le_prod₀ _ (fun p h => local_factor (Nat.prime_of_mem_primesLE h)))
  · rw [prod_mul_distrib, mass_prod, ← Real.exp_sum, ← mul_sum, mul_right_comm _ (exp _)]
    exact mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith)) (exp_pos _).le
      (by linarith [mass_nonneg n.primesLE])
  · intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by linarith)).mpr h.le))

theorem W_upper_real :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      (∏ p ∈ (⌊t⌋₊).primesLE, (1 - 1 / (p:ℝ))⁻¹) ≤ C * log t := by
  obtain ⟨C,hC,h⟩ := W_upper
  refine ⟨C,hC,fun t ht => ?_⟩
  have hfl : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; exact ht)
  apply le_trans (h _ hfl)
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact log_le_log (by positivity) (Nat.floor_le (by linarith))
end P468Upper
end

-- P468LogGap

open Finset Filter Real
namespace P468Check

noncomputable def weight (p : ℕ) : ℝ := (1 - 1 / (p:ℝ))⁻¹
noncomputable def W (s : Finset ℕ) : ℝ := ∏ p ∈ s, weight p
noncomputable def recip (s : Finset ℕ) : ℝ := ∑ p ∈ s, 1 / (p:ℝ)

theorem log_local {p : ℕ} (hp : p.Prime) :
    0 < weight p ∧ 0 ≤ log (weight p) - 1 / p ∧
    log (weight p) - 1 / p ≤ 2 * ((p:ℝ)^2)⁻¹ := by
  let x := (1:ℝ) / p
  have hhalf : x ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)
  have ht : 0 < 1-x := by linarith
  have h₁ := log_le_sub_one_of_pos ht
  have h₂ := log_le_sub_one_of_pos (inv_pos.mpr ht)
  refine ⟨inv_pos.mpr ht, ?_, ?_⟩
  · change 0 ≤ log (1-x)⁻¹ - x
    rw [log_inv]
    linarith
  · have hpow : ((p:ℝ)^2)⁻¹ = x^2 := by simp [x]
    rw [hpow]
    change log (1-x)⁻¹ - x ≤ 2*x^2
    apply le_trans (sub_le_sub_right h₂ x)
    rw [inv_eq_one_div, sub_le_iff_le_add, sub_le_iff_le_add, div_le_iff₀ ht]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

theorem log_gap : ∃ M : ℝ, ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
    0 ≤ log (W s) - recip s ∧ log (W s) - recip s ≤ M := by
  have hsum : Summable (fun p : ℕ => ((p:ℝ)^2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide)
  refine ⟨2 * ∑' p : ℕ, ((p:ℝ)^2)⁻¹, fun s hs => ?_⟩
  unfold W recip
  rw [log_prod (fun p h => (log_local (hs p h)).1.ne'), ← sum_sub_distrib]
  refine ⟨sum_nonneg (fun p h => (log_local (hs p h)).2.1), ?_⟩
  calc
    _ ≤ ∑ p ∈ s, 2 * ((p:ℝ)^2)⁻¹ :=
      sum_le_sum (fun p h => (log_local (hs p h)).2.2)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum s (fun _ _ => by positivity)) (by norm_num)

theorem reciprocal_of_W (S : ℝ → Finset ℕ) (hp : ∀ t, ∀ p ∈ S t, p.Prime)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ t : ℝ in atTop, c * log t ≤ W (S t) ∧ W (S t) ≤ C * log t) :
    ∃ D : ℝ, ∀ᶠ t : ℝ in atTop, |recip (S t) - log (log t)| ≤ D := by
  obtain ⟨M,hM⟩ := log_gap
  refine ⟨max (M - log c) (log C), ?_⟩
  filter_upwards [h, eventually_gt_atTop 1] with t hh ht
  have lt := log_pos ht
  have lo := log_le_log (mul_pos hc lt) hh.1
  have hi := log_le_log ((mul_pos hc lt).trans_le hh.1) hh.2
  rw [log_mul hc.ne' lt.ne'] at lo
  rw [log_mul hC.ne' lt.ne'] at hi
  have gap := hM (S t) (hp t)
  rw [abs_le]
  constructor
  · linarith [le_max_left (M - log c) (log C)]
  · linarith [le_max_right (M - log c) (log C)]
end P468Check
namespace P468Check
open Filter Real
noncomputable def primesAt (t : ℝ) : Finset ℕ := (⌊t⌋₊).primesLE

theorem W_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      log t ≤ W (primesAt t) ∧ W (primesAt t) ≤ C * log t := by
  obtain ⟨C,hC,h⟩ := P468Upper.W_upper_real
  exact ⟨C,hC,fun t ht => ⟨P468Finite.W_lower_real t (by linarith),h t ht⟩⟩

theorem prime_reciprocal :
    ∃ D : ℝ, ∀ᶠ t : ℝ in atTop,
      |(∑ p ∈ (⌊t⌋₊).primesLE, 1 / (p:ℝ)) - log (log t)| ≤ D := by
  obtain ⟨C,hC,h⟩ := W_bounds
  apply reciprocal_of_W primesAt (fun _ _ hp => Nat.prime_of_mem_primesLE hp)
    (c := 1) (by norm_num) hC
  filter_upwards [eventually_ge_atTop 2] with t ht
  rw [one_mul]
  exact h t ht

end P468Check

namespace P468Check
open P468Finite
open Real

theorem dvd_base {i y : ℕ} (hi : i ∈ Icc 1 y) : i ∣ (Nat.lcmUpto y)^2 := by
  have hd : i ∣ Nat.lcmUpto y := Finset.dvd_lcm (f := id) hi
  exact hd.trans (dvd_pow_self _ (by decide))

theorem base_bounds {y : ℕ} (hy : 1 ≤ y) :
    y^2 ≤ (Nat.lcmUpto y)^2 ∧
      log (((Nat.lcmUpto y)^2 : ℕ) : ℝ) ≤ 2 * (log 4 + 4) * y := by
  have hd : y ∣ Nat.lcmUpto y := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hy,le_rfl⟩)
  refine ⟨Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.lcmUpto_pos y) hd) _, ?_⟩
  rw [Nat.cast_pow, log_pow, Nat.cast_ofNat, ← Chebyshev.psi_eq_log_lcmUpto]
  linarith [Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) y)]

theorem ratio_eq (y : ℕ) :
    let A := (Nat.lcmUpto y)^2
    (sigma 1 A : ℝ) / A = W y.primesLE *
      ∏ p ∈ y.primesLE, (1 - 1 / (p:ℝ)^(2 * Nat.log p y + 1)) := by
  dsimp only
  rw [sigma_product (pow_ne_zero _ (Nat.lcmUpto_ne_zero y)), Nat.primeFactors_pow _
      (by decide : (2:ℕ) ≠ 0), Nat.primeFactors_lcmUpto, prod_mul_distrib]
  refine congrArg (fun z => W y.primesLE * z) ?_
  refine prod_congr rfl fun p hp => ?_
  simp [loss, Nat.factorization_pow, Nat.factorization_lcmUpto y
    (Nat.prime_of_mem_primesLE hp)]

theorem prod_error (s : Finset ℕ) (u : ℕ → ℝ) (hu : ∀ p ∈ s, 0 ≤ u p ∧ u p ≤ 1) :
    0 ≤ 1 - ∏ p ∈ s, (1 - u p) ∧ 1 - ∏ p ∈ s, (1 - u p) ≤ ∑ p ∈ s, u p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    have h := hu p (mem_insert_self ..)
    have ih' := ih (fun i hi => hu i (mem_insert_of_mem hi))
    rw [prod_insert hn, sum_insert hn]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h.2) ih'.1]
    · nlinarith [mul_nonneg h.1 ih'.1]

theorem ratio_gap (y : ℕ) :
    let A := (Nat.lcmUpto y)^2
    let R := (sigma 1 A : ℝ) / A
    0 ≤ W y.primesLE - R ∧ W y.primesLE - R ≤ W y.primesLE *
      ∑ p ∈ y.primesLE, 1 / (p:ℝ)^(2 * Nat.log p y + 1) := by
  dsimp only
  have eq := ratio_eq y
  dsimp only at eq
  rw [eq, ← mul_one_sub]
  have hw : 0 ≤ W y.primesLE := prod_nonneg (fun p hp =>
    (log_local (Nat.prime_of_mem_primesLE hp)).1.le)
  have he := prod_error y.primesLE (fun p => 1 / (p:ℝ)^(2 * Nat.log p y + 1))
    (by
      intro p hp
      have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
      exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
        (one_le_pow₀ h) |>.trans (by norm_num)⟩)
  exact ⟨mul_nonneg hw he.1, mul_le_mul_of_nonneg_left he.2 hw⟩

end P468Check
end P468Mertens
section P468Interfaces

/- The following estimates are stated as propositions. Their uniform constants
   precede the moving parameters. -/
open Filter Finset Real Asymptotics
noncomputable section
namespace P468Spec

def A (y : ℕ) := (Nat.lcmUpto y)^2
def L (y : ℕ) := log (y:ℝ)
def U (y : ℕ) := log (L y)
def V (y m : ℕ) := ∑ p ∈ m.primeFactors with y < p, (1:ℝ) / p
def K (y : ℕ) := ⌊(L y) ^ (1/4 : ℝ)⌋₊
def X (y : ℕ) := ⌈exp ((A y : ℝ)^2)⌉₊
def N (y : ℕ) := 2 * A y * X y
def omegaBad (y : ℕ) (Z : ℝ) : Finset ℕ := by
  classical
  exact (Ioc 0 ⌊Z⌋₊).filter (fun m => √(U y) / L y < V y m)

def AppendixA : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ y : ℕ in atTop, ∀ Z : ℝ, 1 ≤ Z →
    ((omegaBad y Z).card : ℝ) ≤ Z / (A y : ℝ) ^ c

def h (M : ℝ) := ⌈10 * log (log M)⌉₊
def z (M : ℝ) := M ^ (1 / (8 * (h M : ℝ)))
def delta (B C : ℕ) (D : ℤ) : ℕ := 2 * B * C * D.natAbs

-- C positive makes the q-projection injective on pairs.
def qSet (M Y : ℝ) (B C : ℕ) (D : ℤ) : Finset ℕ := by
  classical
  exact (Ioc 0 ⌊Y⌋₊).filter fun q => q.Prime ∧ z M < q ∧
    ∃ P : ℕ, P.Prime ∧ z M < P ∧ (C:ℤ) * P = (B:ℤ) * q + D

def AppendixB : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℝ in atTop,
    ∀ Y : ℝ, M ^ (3/4 : ℝ) ≤ Y → Y ≤ M →
    ∀ B C : ℕ, ∀ D : ℤ, 0 < B → 0 < C → D ≠ 0 → (delta B C D : ℝ) ≤ M^4 →
      ((qSet M Y B C D).card : ℝ) ≤ c * Y * (log (log M))^4 / (log M)^2

def finiteEuler (t : ℝ) : ℝ := ∏ p ∈ (⌊t⌋₊).primesLE, (1 - 1 / (p:ℝ))⁻¹
def WBounds : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
    c * log t ≤ finiteEuler t ∧ finiteEuler t ≤ C * log t

def sig (n : ℕ) := (ArithmeticFunction.sigma 1) n
def removed (n j : ℕ) := ∑ i ∈ Icc 1 j, n / i
def coeff (y j : ℕ) := sig (A y) - removed (A y) j
def target (y P j : ℕ) := sig (A y) + coeff y j * P
def offset (y b : ℕ) : ℤ := (sig b:ℤ) - (sig (A y):ℤ)

def r (y : ℕ) : ℝ := (sig (A y):ℝ) / A y
def LossSum : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℕ in atTop,
    (∑ p ∈ y.primesLE, (1:ℝ) / (p:ℝ)^(2 * Nat.log p y + 1)) ≤ C / y

def RGap : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℕ in atTop,
    0 ≤ finiteEuler y - r y ∧ finiteEuler y - r y ≤ C * L y / y

def badEstimates (P₁ P₂ : ℕ → Finset ℕ) : Prop :=
  ((fun y => ((P₁ y).card : ℝ)) =O[atTop]
    (fun y => (K y:ℝ) * X y / (A y:ℝ)^6)) ∧
  ((fun y => ((P₂ y).card : ℝ)) =O[atTop]
    (fun y => (K y:ℝ) * X y * (log (A y))^4 / (A y:ℝ)^3))

end P468Spec
end
end P468Interfaces

open Filter Real Finset
-- The product estimate discharges the order-of-growth interface.
theorem P468Check.bounds_spec : P468Spec.WBounds := by
  obtain ⟨C, hC, h⟩ := P468Check.W_bounds
  refine ⟨1, C, by norm_num, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  rw [one_mul]
  exact h t ht

namespace P468Check

open Filter Finset

/-- Sum the forward differences on a finite interval. The application to
    reciprocal squares below also supplies the uniform tail in Appendix A. -/
private theorem sum_le_telescoping {m n : ℕ} (hmn : m ≤ n) (f g : ℕ → ℝ)
    (hn : 0 ≤ g n) (h : ∀ i ∈ Ico m n, f i ≤ g i - g (i+1)) :
    ∑ i ∈ Ico m n, f i ≤ g m := by
  refine (sum_le_sum h).trans ?_
  rw [sum_Ico_eq_sub _ hmn, sum_range_sub' g, sum_range_sub' g]
  linarith

/-- Compare 1/i³ with the forward difference 2/i² − 2/(i+1)². -/
theorem cubic_tail {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (∑ i ∈ Ico m n, (1:ℝ) / (i:ℝ)^3) ≤ 2 / (m:ℝ)^2 := by
  apply sum_le_telescoping hmn _ (fun i => 2 / (i:ℝ)^2) (by positivity)
  intro i hi
  have hi₁ : (1:ℝ) ≤ i := by exact_mod_cast (hm.trans_le (mem_Ico.mp hi).1)
  have hi₀ : (0:ℝ) < i := zero_lt_one.trans_le hi₁
  rw [Nat.cast_succ]
  field_simp
  nlinarith

/-- Since y < n^(e+1), the missing geometric tail is bounded by n/y². -/
private theorem loss_term_le {y n : ℕ} (hy : 0 < y) (hn : 1 < n) :
    (1:ℝ) / (n:ℝ)^(2 * Nat.log n y + 1) ≤ (n:ℝ) / (y:ℝ)^2 := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpow : (y:ℝ) < (n:ℝ)^(Nat.log n y + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self hn y
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    (y:ℝ)^2 ≤ ((n:ℝ)^(Nat.log n y + 1))^2 := by gcongr
    _ = (n:ℝ) * (n:ℝ)^(2 * Nat.log n y + 1) := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      omega

/-- On n² ≤ y there are at most ⌊√y⌋ terms, each at most ⌊√y⌋/y². -/
private theorem small_loss {y : ℕ} (hy : 0 < y) :
    (∑ n ∈ Icc 2 y with n^2 ≤ y,
      (1:ℝ) / (n:ℝ)^(2 * Nat.log n y + 1)) ≤ 1 / (y:ℝ) := by
  let S := (Icc 2 y).filter (fun n => n^2 ≤ y)
  have hs : S ⊆ Icc 1 y.sqrt := by
    intro n hn
    obtain ⟨h, hsq⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨le_trans (by decide) (mem_Icc.mp h).1, Nat.le_sqrt'.mpr hsq⟩
  have hcard : S.card ≤ y.sqrt := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hs
  calc
    _ ≤ ∑ _n ∈ S, (y.sqrt:ℝ) / (y:ℝ)^2 := by
      refine sum_le_sum fun n hn => ?_
      have hn₂ : 1 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
      exact (loss_term_le hy hn₂).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp (hs hn)).2) (by positivity))
    _ = (S.card:ℝ) * y.sqrt / (y:ℝ)^2 := by
      rw [sum_const, nsmul_eq_mul, mul_div_assoc]
    _ ≤ (y:ℝ) / (y:ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.mul_le_mul_right y.sqrt hcard).trans (Nat.sqrt_le y)
    _ = 1 / (y:ℝ) := by field_simp

/-- On n² > y with 2 ≤ n ≤ y the logarithm is exactly one. -/
private theorem large_loss {y : ℕ} (hy : 0 < y) :
    (∑ n ∈ Icc 2 y with ¬ n^2 ≤ y,
      (1:ℝ) / (n:ℝ)^(2 * Nat.log n y + 1)) ≤ 2 / (y:ℝ) := by
  have heq : (Icc 2 y).filter (fun n => ¬ n^2 ≤ y) =
      Ico (y.sqrt + 1) (y + 1) := by
    have h₁ : 1 ≤ y.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1 ≤ y from hy))
    ext n
    simp only [mem_filter, mem_Icc, not_le, ← Nat.sqrt_lt', mem_Ico]
    omega
  calc
    _ = ∑ n ∈ Ico (y.sqrt + 1) (y + 1), (1:ℝ) / (n:ℝ)^3 := by
      refine sum_congr heq fun n hn => ?_
      rw [← heq] at hn
      obtain ⟨hint, hsq⟩ := mem_filter.mp hn
      obtain ⟨hn₂, hny⟩ := mem_Icc.mp hint
      have hlog : Nat.log n y = 1 :=
        Nat.log_eq_one_iff.mpr ⟨by simpa [sq] using lt_of_not_ge hsq, hn₂, hny⟩
      rw [hlog]
    _ ≤ 2 / ((y.sqrt+1:ℕ):ℝ)^2 :=
      cubic_tail (by omega) (Nat.succ_le_succ (Nat.sqrt_le_self y))
    _ ≤ 2 / (y:ℝ) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast (Nat.lt_succ_sqrt' y).le

/-- A bound over all integers. No prime counting input is needed. -/
theorem loss_sum_integers (y : ℕ) (hy : 0 < y) :
    (∑ n ∈ Icc 2 y, (1:ℝ) / (n:ℝ)^(2 * Nat.log n y + 1)) ≤ 3 / (y:ℝ) := by
  rw [← sum_filter_add_sum_filter_not (Icc 2 y) (fun n => n^2 ≤ y)]
  exact (add_le_add (small_loss hy) (large_loss hy)).trans_eq (by ring)

theorem loss_sum_bound (y : ℕ) (hy : 0 < y) :
    (∑ p ∈ y.primesLE, (1:ℝ) / (p:ℝ)^(2 * Nat.log p y + 1)) ≤ 3 / (y:ℝ) := by
  have sub : y.primesLE ⊆ Icc 2 y := by
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨hpr.two_le, hle⟩
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    (loss_sum_integers y hy)

theorem lossSum : P468Spec.LossSum := by
  refine ⟨3, by norm_num, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with y hy
  exact loss_sum_bound y hy

end P468Check

/-- The finite Euler product gap in (2) follows from the prime-power loss bound. -/
theorem P468Check.rGap_of_lossSum : P468Spec.RGap := by
  obtain ⟨C,hC,h⟩ := P468Check.W_bounds
  obtain ⟨D,hD,hd⟩ := P468Check.lossSum
  refine ⟨C*D, mul_pos hC hD, ?_⟩
  filter_upwards [hd, eventually_ge_atTop (2:ℕ)] with y hy h2
  have he := P468Check.ratio_gap y
  have hw := (h y (by exact_mod_cast h2)).2
  have h₀ := (h y (by exact_mod_cast h2)).1
  unfold primesAt at hw h₀
  rw [Nat.floor_natCast] at hw h₀
  unfold P468Spec.finiteEuler P468Spec.r P468Spec.L P468Spec.sig P468Spec.A
  rw [Nat.floor_natCast]
  refine ⟨he.1, he.2.trans ?_⟩
  calc
    _ ≤ W y.primesLE * (D / y) := mul_le_mul_of_nonneg_left hy
      ((log_natCast_nonneg y).trans h₀)
    _ ≤ (C * log y) * (D / y) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by ring

namespace P468Check
open P468Spec Filter Finset Real

/-- A finite tail bound uniform in the upper endpoint, including M ≤ y. -/
theorem square_tail {y M : ℕ} (hy : 0 < y) :
    (∑ i ∈ Ioc y M, (1:ℝ) / (i:ℝ)^2) ≤ 2 / (y:ℝ) := by
  rcases le_total M y with h | h
  · rw [Ioc_eq_empty_of_le h, sum_empty]
    positivity
  rw [← Ico_add_one_add_one_eq_Ioc]
  refine le_trans (b := 2 / ((y+1:ℕ):ℝ)) ?_
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Nat.cast_le.mpr (Nat.le_succ _)))
  apply sum_le_telescoping (Nat.succ_le_succ h) _ (fun i => 2 / (i:ℝ)) (by positivity)
  intro i hi
  have hi₁ : (1:ℝ) ≤ i := by
    exact_mod_cast (show 1 ≤ y+1 by omega).trans (mem_Ico.mp hi).1
  have hi₀ : (0:ℝ) < i := zero_lt_one.trans_le hi₁
  rw [Nat.cast_succ]
  field_simp
  linarith

private theorem exp_sub_one_le_mul (t : ℝ) : exp t - 1 ≤ t * exp t := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  linarith

/-- The prime set used in the finite moment can be truncated at M. -/
private theorem V_on_Ioc {m M : ℕ} (y : ℕ) (hm : m ∈ Ioc 0 M) :
    V y m = ∑ p ∈ (Ioc y M).filter Nat.Prime with p ∣ m, (1:ℝ) / p := by
  obtain ⟨hm₀,hmM⟩ := mem_Ioc.mp hm
  unfold V
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter, Nat.mem_primeFactors, mem_Ioc]
  constructor
  · rintro ⟨⟨hp,hd,_⟩,hyp⟩
    exact ⟨⟨⟨hyp,(Nat.le_of_dvd hm₀ hd).trans hmM⟩,hp⟩,hd⟩
  · rintro ⟨⟨⟨hyp,_⟩,hp⟩,hd⟩
    exact ⟨⟨hp,hd,hm₀.ne'⟩,hyp⟩

/-- The log of the majorant in the finite moment is bounded independently of M. -/
private theorem moment_cost {y M : ℕ} (hy : 0 < y) {lam : ℝ} (hl : 0 ≤ lam) :
    (∑ p ∈ (Ioc y M).filter Nat.Prime, (exp (lam / p) - 1) / p) ≤
      lam * exp (lam / y) * (2 / y) := by
  have hy₀ : (0:ℝ) < y := by exact_mod_cast hy
  calc
    _ ≤ ∑ p ∈ (Ioc y M).filter Nat.Prime,
          lam * exp (lam / y) * (1 / (p:ℝ)^2) := by
      refine sum_le_sum fun p hp => ?_
      have hyp : (y:ℝ) ≤ p :=
        Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).1.le
      have hex := exp_le_exp.mpr (div_le_div_of_nonneg_left hl hy₀ hyp)
      calc
        _ ≤ (lam / p * exp (lam / y)) / p :=
          div_le_div_of_nonneg_right ((exp_sub_one_le_mul _).trans
            (mul_le_mul_of_nonneg_left hex (by positivity))) (Nat.cast_nonneg _)
        _ = _ := by ring
    _ ≤ ∑ p ∈ Ioc y M, lam * exp (lam / y) * (1 / (p:ℝ)^2) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (square_tail hy) (by positivity)

/-- Appendix A with the tilt y log y / 2 and a finite upper endpoint. -/
theorem exp_moment_V (y M : ℕ) (hy : 0 < y) :
    (∑ m ∈ Ioc 0 M, exp ((y * L y / 2) * V y m)) ≤
      (M:ℝ) * exp (√(y:ℝ) * L y) := by
  let R := (Ioc y M).filter Nat.Prime
  have hp : ∀ p ∈ R, p.Prime := fun _ h => (mem_filter.mp h).2
  have hy₀ : (0:ℝ) < y := by exact_mod_cast hy
  have hL : 0 ≤ L y := log_natCast_nonneg y
  have hl : 0 ≤ (y:ℝ) * L y / 2 := by positivity
  calc
    _ = ∑ m ∈ Ioc 0 M, exp ((y * L y / 2) * ∑ p ∈ R with p ∣ m, (1:ℝ) / p) := by
      refine sum_congr rfl fun m hm => ?_
      rw [V_on_Ioc y hm]
    _ ≤ _ := by
      refine (exp_moment M R _ hp hl).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply exp_le_exp.mpr
      refine (moment_cost hy hl).trans_eq ?_
      have hhalf : (y:ℝ) * L y / 2 / y = L y / 2 := by field_simp
      rw [hhalf, exp_half, show exp (L y) = (y:ℝ) from exp_log hy₀]
      field_simp

/-- Exponential tail bound before the choice of c. The floor of the real
    endpoint occurs only in the finite moment and the definition of omegaBad. -/
theorem omegaBad_tail (y : ℕ) (hy : 1 < y) (Z : ℝ) (hZ : 1 ≤ Z) :
    ((omegaBad y Z).card : ℝ) ≤
      Z * exp (√(y:ℝ) * L y - y * √(U y) / 2) := by
  have hL : 0 < L y := log_pos (by exact_mod_cast hy)
  have hl : 0 ≤ (y:ℝ) * L y / 2 := by positivity
  have hsub : omegaBad y Z ⊆ Ioc 0 ⌊Z⌋₊ := filter_subset _ _
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _)]
  calc
    _ = ∑ _m ∈ omegaBad y Z, exp (y * √(U y) / 2) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ omegaBad y Z, exp ((y * L y / 2) * V y m) := by
      refine sum_le_sum fun m hm => exp_le_exp.mpr ?_
      have hv : √(U y) / L y < V y m := (mem_filter.mp hm).2
      calc
        _ = ((y:ℝ) * L y / 2) * (√(U y) / L y) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hv.le hl
    _ ≤ ∑ m ∈ Ioc 0 ⌊Z⌋₊, exp ((y * L y / 2) * V y m) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (exp_pos _).le)
    _ ≤ _ := (exp_moment_V y _ (by omega)).trans
      (mul_le_mul_of_nonneg_right (Nat.floor_le (zero_le_one.trans hZ)) (exp_pos _).le)

private theorem sqrt_mul_log_le (y : ℕ) : √(y:ℝ) * L y ≤ 2 * y := by
  have h := log_le_self (sqrt_nonneg (y:ℝ))
  rw [log_sqrt (Nat.cast_nonneg _)] at h
  have hL : L y ≤ 2 * √(y:ℝ) := by unfold L; linarith only [h]
  calc
    _ ≤ √(y:ℝ) * (2 * √(y:ℝ)) := mul_le_mul_of_nonneg_left hL (sqrt_nonneg _)
    _ = _ := by rw [mul_left_comm, mul_self_sqrt (Nat.cast_nonneg _)]

/-- An explicit sufficient condition on y alone. The endpoint Z may depend on y. -/
theorem omegaBad_le_of_sqrtU (c : ℝ) (hc : 0 < c) (y : ℕ) (hy : 1 < y)
    (hU : 2 * (2 + c * (2 * (log 4 + 4))) ≤ √(U y)) :
    ∀ Z : ℝ, 1 ≤ Z → ((omegaBad y Z).card : ℝ) ≤ Z / (A y : ℝ) ^ c := by
  have hA : (0:ℝ) < A y := Nat.cast_pos.mpr (pow_pos (Nat.lcmUpto_pos _) _)
  have hlogA : log (A y) ≤ 2 * (log 4 + 4) * y := (base_bounds hy.le).2
  have hcost : √(y:ℝ) * L y - y * √(U y) / 2 ≤ -(log (A y) * c) := by
    linarith only [sqrt_mul_log_le y,
      mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg y : (0:ℝ) ≤ y),
      mul_le_mul_of_nonneg_right hlogA hc.le]
  intro Z hZ
  calc
    _ ≤ _ := omegaBad_tail y hy Z hZ
    _ ≤ Z * exp (-(log (A y) * c)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hcost) (zero_le_one.trans hZ)
    _ = _ := by rw [exp_neg, ← rpow_def_of_pos hA, div_eq_mul_inv]

/-- The same lower threshold on y works for every real Z ≥ 1. -/
theorem appendixA_uniform (c : ℝ) (hc : 0 < c) :
    ∀ᶠ y : ℕ in atTop, ∀ Z : ℝ, 1 ≤ Z →
      ((omegaBad y Z).card : ℝ) ≤ Z / (A y : ℝ) ^ c := by
  have ht : Tendsto (fun y : ℕ => √(U y)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop (1:ℕ),
    ht.eventually_ge_atTop (2 * (2 + c * (2 * (log 4 + 4))))] with y hy hU
  exact omegaBad_le_of_sqrtU c hc y hy hU

theorem appendixA : P468Spec.AppendixA := appendixA_uniform

end P468Check

/-! ## Appendix B. A uniform sieve for two forbidden classes -/

noncomputable section
namespace P468Sieve
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-! Sieve intersections. Index n in range H represents the integer n+1. -/
abbrev Classes := ∀ p : ℕ, Finset (ZMod p)
def period (J : Finset ℕ) := ∏ p ∈ J, p
def hit (F : Classes) (J : Finset ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ J, (n : ZMod p) + 1 ∈ F p
def hits (F : Classes) (J : Finset ℕ) (H : ℕ) : ℕ :=
  ((range H).filter (hit F J)).card

theorem period_pos {J : Finset ℕ} (hp : ∀ p ∈ J, p.Prime) : 0 < period J :=
  prod_pos (fun p h => (hp p h).pos)

theorem hits_period (F : Classes) (J : Finset ℕ) (hp : ∀ p ∈ J, p.Prime) :
    hits F J (period J) = ∏ p ∈ J, (F p).card := by
  let a : J → ℕ := fun p => p.val
  have hd : (∏ p : J, a p) = period J := prod_coe_sort J id
  have : NeZero (∏ p : J, a p) := ⟨by rw [hd]; exact (period_pos hp).ne'⟩
  have hc : Pairwise (fun i j => Nat.Coprime (a i) (a j)) := by
    intro i j hij
    exact (Nat.coprime_primes (hp _ i.property) (hp _ j.property)).mpr
      (fun he => hij (Subtype.ext he))
  let e := ZMod.prodEquivPi a hc
  have he (n : ℕ) : e ((n : ZMod (∏ p : J, a p)) + 1) ∈
      Fintype.piFinset (fun p : J => F (a p)) ↔ hit F J n := by
    rw [Fintype.mem_piFinset, map_add, map_natCast, map_one]
    simp only [Pi.add_apply, Pi.natCast_apply, Pi.one_apply, hit, a, Subtype.forall]
  unfold hits
  rw [← hd, ← prod_coe_sort J (fun p => (F p).card),
    ← Fintype.card_piFinset (fun p : J => F (a p))]
  refine card_bij (fun n _ => e (n + 1)) (fun n hn => (he n).mpr (mem_filter.mp hn).2) ?_ ?_
  · intro n hn m hm h
    have hh := congrArg ZMod.val (add_right_cancel (e.injective h))
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hn).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hm).1)] at hh
  · intro b hb
    let x := e.symm b - 1
    have hx : e ((x.val : ZMod (∏ p : J, a p)) + 1) = b := by
      rw [ZMod.natCast_zmod_val, show x = e.symm b - 1 from rfl, sub_add_cancel, e.apply_symm_apply]
    exact ⟨x.val, mem_filter.mpr ⟨mem_range.mpr x.val_lt, (he _).mp (hx.symm ▸ hb)⟩, hx⟩

theorem hits_mul (F : Classes) (J : Finset ℕ) (u : ℕ) :
    hits F J (u * period J) = u * hits F J (period J) := by
  induction u with
  | zero => simp [hits]
  | succ u ih =>
    rw [Nat.succ_mul, Nat.succ_mul, hits, card_filter, sum_range_add]
    unfold hits at ih ⊢
    simp only [card_filter] at ih ⊢
    rw [ih]
    congr 1
    apply sum_congr rfl
    intro i _
    have he : hit F J (u * period J + i) ↔ hit F J i := by
      unfold hit
      refine forall_congr' fun p => forall_congr' fun hp => ?_
      have hd : p ∣ period J := dvd_prod_of_mem id hp
      rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero, zero_add]
    simp only [he]

theorem hits_mono (F : Classes) (J : Finset ℕ) : Monotone (hits F J) :=
  fun _ _ h => card_le_card (filter_subset_filter _ (range_mono h))

/-- Squeezing both the integer count and its real main term between two full blocks. -/
theorem hits_error (F : Classes) (J : Finset ℕ) (hp : ∀ p ∈ J, p.Prime)
    (Y : ℝ) (hY : 0 ≤ Y) :
    |(hits F J ⌊Y⌋₊ : ℝ) - Y * ((hits F J (period J) : ℝ) / period J)| ≤
      (hits F J (period J) : ℝ) := by
  let u := ⌊Y⌋₊ / period J
  let T := hits F J (period J)
  have hd : (0:ℝ) < period J := by exact_mod_cast period_pos hp
  have lo : u * period J ≤ ⌊Y⌋₊ := Nat.div_mul_le_self _ _
  have hi : ⌊Y⌋₊ < (u+1) * period J := by
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add (period_pos hp)
  have h₁ := hits_mono F J lo
  have h₂ := hits_mono F J hi.le
  rw [hits_mul] at h₁ h₂
  have ha : (u:ℝ) * T ≤ hits F J ⌊Y⌋₊ := by exact_mod_cast h₁
  have hb : (hits F J ⌊Y⌋₊ : ℝ) ≤ ((u:ℝ)+1) * T := by exact_mod_cast h₂
  have h₃ : (u:ℝ) * period J ≤ Y := (by exact_mod_cast lo : (u:ℝ) * period J ≤ (⌊Y⌋₊:ℝ)).trans
    (Nat.floor_le hY)
  have h₄ : Y ≤ ((u:ℝ)+1) * period J :=
    (Nat.lt_floor_add_one Y).le.trans (by exact_mod_cast Nat.succ_le_iff.mpr hi)
  have hc : (u:ℝ) * T ≤ Y * ((T:ℝ) / period J) := by
    rw [← mul_div_assoc, le_div_iff₀ hd, mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  have he : Y * ((T:ℝ) / period J) ≤ ((u:ℝ)+1) * T := by
    rw [← mul_div_assoc, div_le_iff₀ hd, mul_right_comm ((u:ℝ)+1)]
    exact mul_le_mul_of_nonneg_right h₄ (by positivity)
  change |(hits F J ⌊Y⌋₊ : ℝ) - Y * ((T:ℝ) / period J)| ≤ T
  rw [abs_sub_le_iff]
  constructor <;> linarith only [ha, hb, hc, he]

def x (p : ℕ) : ℝ := 2 / (p:ℝ)
def mass (J : Finset ℕ) : ℝ := ∏ p ∈ J, x p

theorem mass_eq (J : Finset ℕ) : mass J = 2^J.card / (period J : ℝ) := by
  simp [mass, x, prod_div_distrib, period]

theorem two_classes (F : Classes) (J : Finset ℕ)
    (hp : ∀ p ∈ J, p.Prime) (hf : ∀ p ∈ J, (F p).card = 2) :
    hits F J (period J) = 2 ^ J.card := by
  rw [hits_period F J hp, prod_congr rfl hf, prod_const]

theorem two_error (F : Classes) (J : Finset ℕ)
    (hp : ∀ p ∈ J, p.Prime) (hf : ∀ p ∈ J, (F p).card = 2)
    (Y : ℝ) (hY : 0 ≤ Y) :
    |(hits F J ⌊Y⌋₊ : ℝ) - Y * mass J| ≤ 2 ^ J.card := by
  have h := hits_error F J hp Y hY
  rw [two_classes F J hp hf, Nat.cast_pow, Nat.cast_ofNat, ← mass_eq] at h
  exact h

def cut (R : Finset ℕ) (k : ℕ) := R.powerset.filter (fun J => J.card ≤ k)

theorem mem_cut {J R : Finset ℕ} {k : ℕ} :
    J ∈ cut R k ↔ J ⊆ R ∧ J.card ≤ k := by simp [cut]

theorem power_z {M : ℝ} (hM : 1 ≤ M) (hh : 0 < h M) :
    z M ^ (2 * h M) = M ^ (1/4 : ℝ) := by
  unfold z
  rw [← rpow_mul_natCast (zero_le_one.trans hM)]
  congr 1
  push_cast
  have : 0 < (h M : ℝ) := by exact_mod_cast hh
  field_simp
  ring

theorem period_le {M : ℝ} (hM : 1 ≤ M) (hh : 0 < h M)
    {R : Finset ℕ} (hz : ∀ p ∈ R, (p:ℝ) ≤ z M)
    {J : Finset ℕ} (hJ : J ∈ cut R (2 * h M)) :
    (period J : ℝ) ≤ M ^ (1/4 : ℝ) := by
  obtain ⟨hs, hk⟩ := mem_cut.mp hJ
  have hz₁ : 1 ≤ z M := one_le_rpow hM (by positivity)
  unfold period
  rw [Nat.cast_prod, ← power_z hM hh]
  refine le_trans ?_ (pow_le_pow_right₀ hz₁ hk)
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun p hp => hz p (hs hp)

/-- Bound the total rounding error by counting distinct squarefree periods. -/
theorem rounding_total {M : ℝ} (hM : 1 ≤ M) (hh : 0 < h M)
    {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime) (hz : ∀ p ∈ R, (p:ℝ) ≤ z M) :
    (∑ J ∈ cut R (2 * h M), (2:ℝ)^J.card) ≤ M ^ (1/2 : ℝ) := by
  let T := M ^ (1/4 : ℝ)
  let S := cut R (2 * h M)
  have hT : 0 ≤ T := by unfold T; positivity
  have hj (J) (hJ : J ∈ S) (p) (hjp : p ∈ J) := hp p ((mem_cut.mp hJ).1 hjp)
  have hcard : S.card ≤ ⌊T⌋₊ := by
    have hmaps : Set.MapsTo period (S : Set (Finset ℕ)) (Icc 1 ⌊T⌋₊ : Finset ℕ) :=
      fun J hJ => mem_Icc.mpr ⟨period_pos (hj J hJ), Nat.le_floor (period_le hM hh hz hJ)⟩
    have hinj : Set.InjOn period (S : Set (Finset ℕ)) := by
      intro J hJ K hK he
      exact (Nat.primeFactors_prod (hj J hJ)).symm.trans
        ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hj K hK)))
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card_of_injOn period hmaps hinj
  calc
    _ ≤ ∑ _J ∈ S, T := by
      refine sum_le_sum fun J hJ => le_trans ?_ (period_le hM hh hz hJ)
      have h₂ : 2 ^ J.card ≤ period J := by
        rw [← prod_const]
        exact prod_le_prod₀ (fun _ _ => by decide) fun p h => (hj J hJ p h).two_le
      exact_mod_cast h₂
    _ = (S.card:ℝ) * T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ T * T := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans (Nat.floor_le hT)) hT
    _ = _ := by
      unfold T
      rw [← rpow_add (by linarith : 0 < M)]
      norm_num

end P468Sieve
end

noncomputable section
namespace P468Sieve
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-! Pointwise Bonferroni summed over an interval. -/
def marks (F : Classes) (R : Finset ℕ) (n : ℕ) :=
  R.filter fun p => (n : ZMod p) + 1 ∈ F p

def survivors (F : Classes) (R : Finset ℕ) (H : ℕ) :=
  (range H).filter (fun n => marks F R n = ∅)

def signed (R : Finset ℕ) (k : ℕ) (f : Finset ℕ → ℝ) :=
  ∑ J ∈ cut R k, (-1:ℝ)^J.card * f J
def E (R : Finset ℕ) (k : ℕ) := signed R k mass
def G (R : Finset ℕ) := ∏ p ∈ R, (1 - x p)

theorem cut_marks (F : Classes) (R : Finset ℕ) (k n : ℕ) :
    cut (marks F R n) k = (cut R k).filter (fun J => hit F J n) := by
  ext J
  rw [mem_cut, mem_filter, mem_cut]
  constructor
  · rintro ⟨hs, hk⟩
    exact ⟨⟨fun _ hp => (mem_filter.mp (hs hp)).1, hk⟩, fun _ hp => (mem_filter.mp (hs hp)).2⟩
  · rintro ⟨⟨hs,hk⟩,he⟩
    exact ⟨fun p hp => mem_filter.mpr ⟨hs hp,he p hp⟩,hk⟩

def truncHits (F : Classes) (R : Finset ℕ) (H k : ℕ) :=
  signed R k (fun J => (hits F J H : ℝ))

theorem sum_trunc (F : Classes) (R : Finset ℕ) (H k : ℕ) :
    truncHits F R H k = ∑ n ∈ range H, (P468Check.trunc (marks F R n) k : ℝ) := by
  unfold truncHits signed hits
  simp_rw [← sum_boole, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hc : (P468Check.trunc (marks F R n) k : ℝ) =
      ∑ J ∈ cut (marks F R n) k, (-1:ℝ)^J.card := by
    simp [P468Check.trunc, cut, sum_filter]
  rw [hc, cut_marks, sum_filter]
  simp only [mul_ite, mul_one, mul_zero]

theorem bonferroni_interval (F : Classes) (R : Finset ℕ) (H a : ℕ) :
    truncHits F R H (2*a+1) ≤ ((survivors F R H).card:ℝ) ∧
    ((survivors F R H).card:ℝ) ≤ truncHits F R H (2*a) := by
  rw [sum_trunc, sum_trunc, survivors, ← sum_boole]
  constructor
  · refine sum_le_sum fun n _ => ?_
    exact_mod_cast (bonferroni (marks F R n) a).1
  · refine sum_le_sum fun n _ => ?_
    exact_mod_cast (bonferroni (marks F R n) a).2

theorem sift_bound {M Y : ℝ} (hM : 1 ≤ M) (hh : 0 < h M) (hY : 0 ≤ Y)
    {R : Finset ℕ} {F : Classes} (hp : ∀ p ∈ R, p.Prime)
    (hz : ∀ p ∈ R, (p:ℝ) ≤ z M) (hf : ∀ p ∈ R, (F p).card = 2) :
    ((survivors F R ⌊Y⌋₊).card:ℝ) ≤ Y * E R (2 * h M) + M ^ (1/2 : ℝ) := by
  refine (bonferroni_interval F R ⌊Y⌋₊ (h M)).2.trans ?_
  apply le_trans _ (add_le_add_right (rounding_total hM hh hp hz) _)
  unfold truncHits E signed
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun J hJ => ?_
  have hs := (mem_cut.mp hJ).1
  have he := two_error F J (fun p h => hp p (hs h)) (fun p h => hf p (hs h)) Y hY
  rw [← sub_le_iff_le_add', mul_left_comm Y, ← mul_sub]
  refine le_trans (le_abs_self _) ?_
  simpa [abs_mul] using mul_le_mul_of_nonneg_left he (abs_nonneg ((-1:ℝ)^J.card))

end P468Sieve
end

noncomputable section
namespace P468Sieve
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-! On a full period the intersection counts are exact. -/
theorem exact_intersection {R J : Finset ℕ} {F : Classes}
    (hp : ∀ p ∈ R, p.Prime) (hf : ∀ p ∈ R, (F p).card = 2) (hs : J ⊆ R) :
    (hits F J (period R) : ℝ) = (period R:ℝ) * mass J := by
  have hJ : ∀ p ∈ J, p.Prime := fun p h => hp p (hs h)
  have hd : (0:ℝ) < period J := by exact_mod_cast period_pos hJ
  obtain ⟨u, hu⟩ : period J ∣ period R := prod_dvd_prod_of_subset J R id hs
  rw [hu, mul_comm (period J), hits_mul, two_classes F J hJ (fun p h => hf p (hs h)),
    mass_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]
  field_simp

theorem exact_trunc {R : Finset ℕ} {F : Classes}
    (hp : ∀ p ∈ R, p.Prime) (hf : ∀ p ∈ R, (F p).card = 2) (k : ℕ) :
    truncHits F R (period R) k = (period R:ℝ) * E R k := by
  unfold truncHits E signed
  rw [mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  dsimp only
  rw [exact_intersection hp hf (mem_cut.mp hJ).1, mul_left_comm]

theorem full_product (R : Finset ℕ) : E R R.card = G R := by
  have hall : cut R R.card = R.powerset := by
    ext J
    rw [mem_cut, mem_powerset, and_iff_left_of_imp card_le_card]
  unfold E signed G
  rw [hall, prod_sub (fun _ => (1:ℝ)) x R]
  simp only [prod_const_one, mul_one, mass]

theorem exact_sift (F : Classes) (R : Finset ℕ) (H : ℕ) :
    truncHits F R H R.card = ((survivors F R H).card:ℝ) := by
  rw [sum_trunc, survivors, ← sum_boole]
  refine sum_congr rfl fun n _ => ?_
  rcases (marks F R n).eq_empty_or_nonempty with ht | ht
  · simp [ht, P468Check.trunc]
  · have hle : (marks F R n).card ≤ R.card := card_filter_le _ _
    have hpos := card_pos.mpr ht
    rw [trunc_nonempty ht, Nat.choose_eq_zero_of_lt (by omega), ite_eq_right ht.ne_empty]
    simp

theorem squeeze {R : Finset ℕ} {F : Classes}
    (hp : ∀ p ∈ R, p.Prime) (hf : ∀ p ∈ R, (F p).card = 2) (a : ℕ) :
    E R (2*a+1) ≤ G R ∧ G R ≤ E R (2*a) := by
  have h := bonferroni_interval F R (period R) a
  have hd : (0:ℝ) < period R := by exact_mod_cast period_pos hp
  rw [← exact_sift, exact_trunc hp hf, exact_trunc hp hf, exact_trunc hp hf,
    full_product] at h
  exact ⟨le_of_mul_le_mul_left h.1 hd, le_of_mul_le_mul_left h.2 hd⟩

def layer (R : Finset ℕ) (k : ℕ) :=
  ∑ J ∈ R.powerset with J.card = k, mass J

theorem even_sub_odd (R : Finset ℕ) (a : ℕ) :
    E R (2*a) - E R (2*a+1) = layer R (2*a+1) := by
  unfold E signed cut layer
  rw [sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun J _ => ?_
  by_cases he : J.card = 2*a+1
  · rw [he]
    simp [pow_add, pow_mul]
  · have h : J.card ≤ 2*a+1 ↔ J.card ≤ 2*a := by omega
    simp only [h, ite_eq_right he, sub_self]

end P468Sieve
end

noncomputable section
namespace P468Sieve
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-! The first omitted layer via a nonnegative subset expansion at 4. -/
theorem layer_weighted (R : Finset ℕ) (k : ℕ) :
    (4:ℝ)^k * layer R k ≤ exp (4 * ∑ p ∈ R, x p) := by
  unfold layer
  rw [mul_sum]
  calc
    _ = ∑ J ∈ R.powerset with J.card = k, ∏ p ∈ J, (4 * x p) := by
      refine sum_congr rfl fun J hJ => ?_
      rw [prod_mul_distrib, prod_const, (mem_filter.mp hJ).2, mass]
    _ ≤ ∑ J ∈ R.powerset, ∏ p ∈ J, (4 * x p) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      exact fun J _ _ => prod_nonneg (fun p _ => by unfold x; positivity)
    _ = ∏ p ∈ R, (1 + 4 * x p) := (prod_one_add R).symm
    _ ≤ _ := by
      rw [mul_sum, exp_sum]
      apply prod_le_prod₀ (fun p _ => by unfold x; positivity)
      intro p _
      rw [add_comm]
      exact add_one_le_exp _

theorem weighted_decay {M : ℝ} (hL : 1 ≤ log M) :
    exp (12 * log (log M)) ≤ (4:ℝ)^(2*h M+1) * ((log M)^10)⁻¹ := by
  have hL₀ := zero_lt_one.trans_le hL
  have h₄ : 11/10 ≤ log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9]
  have hh : 10 * log (log M) ≤ (h M : ℝ) := Nat.le_ceil _
  rw [← exp_log (by positivity : 0 < (4:ℝ)^(2*h M+1)),
    ← exp_log (by positivity : 0 < (log M)^10), ← exp_neg, ← exp_add, exp_le_exp,
    log_pow, log_pow]
  have hh' := mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (2*h M+1) : (0:ℝ) ≤ _)
  push_cast at hh' ⊢
  linarith only [hh',hh]

theorem trunc_error {M : ℝ} (hL : 1 ≤ log M) {R : Finset ℕ} {F : Classes}
    (hp : ∀ p ∈ R, p.Prime) (hf : ∀ p ∈ R, (F p).card = 2)
    (hw : (∑ p ∈ R, x p) ≤ 3 * log (log M)) :
    0 ≤ E R (2*h M) - G R ∧ E R (2*h M) - G R ≤ ((log M)^10)⁻¹ := by
  have hs := squeeze hp hf (h M)
  refine ⟨sub_nonneg.mpr hs.2, (sub_le_sub_left hs.1 _).trans ?_⟩
  rw [even_sub_odd]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4:ℝ)^(2*h M+1))
  exact (layer_weighted R _).trans
    ((exp_le_exp.mpr (by linarith only [hw])).trans (weighted_decay hL))

theorem sum_x_bound :
    ∀ᶠ M : ℝ in atTop, ∀ R : Finset ℕ, R ⊆ primesAt M →
      (∑ p ∈ R, x p) ≤ 3 * log (log M) := by
  obtain ⟨D,hD⟩ := prime_reciprocal
  filter_upwards [hD, (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop
    (2*D)] with M h₁ h₂
  intro R hR
  have h₃ : (∑ p ∈ R, 1 / (p:ℝ)) ≤ ∑ p ∈ (⌊M⌋₊).primesLE, 1 / (p:ℝ) :=
    sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => by positivity)
  have he : (∑ p ∈ R, x p) = 2 * ∑ p ∈ R, 1 / (p:ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by unfold x; ring
  rw [he]
  change 2 * D ≤ log (log M) at h₂
  linarith only [(abs_le.mp h₁).2,h₂,h₃]

end P468Sieve
end

noncomputable section
namespace P468Sieve
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-! The singular factor. All bounds are uniform in the integer d ≤ M⁴. -/
theorem W_pos {T : Finset ℕ} (hp : ∀ p ∈ T, p.Prime) : 0 < W T :=
  prod_pos (fun p h => (log_local (hp p h)).1)

theorem log_weight_le {p : ℕ} (hp : p.Prime) :
    log (weight p) ≤ 2 / (p:ℝ) := by
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have he : 2 * ((p:ℝ)^2)⁻¹ ≤ 1 / p := by
    rw [← div_eq_mul_inv]
    field_simp
    linarith
  rw [show 2 / (p:ℝ) = 1 / p + 1 / p by ring]
  linarith only [he, (log_local hp).2.2]

theorem log_primes_le {d : ℕ} (hd : 0 < d) {T : Finset ℕ} (ht : T ⊆ d.primeFactors) :
    (∑ p ∈ T, log (p:ℝ)) ≤ log (d:ℝ) := by
  have hp (p) (h : p ∈ T) := Nat.prime_of_mem_primeFactors (ht h)
  rw [← log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero), ← Nat.cast_prod]
  apply log_le_log (Nat.cast_pos.mpr (prod_pos fun p h => (hp p h).pos))
  exact_mod_cast Nat.le_of_dvd hd
    ((prod_dvd_prod_of_subset T d.primeFactors id ht).trans (Nat.prod_primeFactors_dvd d))

theorem large_correction {M : ℝ} (hL : 2 ≤ log M) (hU : 1 ≤ log (log M))
    {d : ℕ} (hd : 0 < d) (hdM : (d:ℝ) ≤ M^4)
    {T : Finset ℕ} (ht : T ⊆ d.primeFactors) (hlarge : ∀ p ∈ T, log M < (p:ℝ)) :
    W T ≤ exp 8 := by
  have hL₀ : 0 < log M := by linarith
  have hp (p) (h : p ∈ T) := Nat.prime_of_mem_primeFactors (ht h)
  have hcard : (T.card:ℝ) * log (log M) ≤ 4 * log M := by
    calc
      _ = ∑ _p ∈ T, log (log M) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ T, log (p:ℝ) :=
        sum_le_sum fun p h => log_le_log hL₀ (hlarge p h).le
      _ ≤ log (d:ℝ) := log_primes_le hd ht
      _ ≤ log (M^4) := log_le_log (by positivity) hdM
      _ = _ := by rw [log_pow]; norm_num
  have hcard' : (T.card:ℝ) ≤ 4 * log M :=
    (le_mul_of_one_le_right (by positivity) hU).trans hcard
  rw [← log_le_iff_le_exp (W_pos hp)]
  unfold W
  rw [log_prod (fun p h => (log_local (hp p h)).1.ne')]
  calc
    _ ≤ ∑ _p ∈ T, 2 / log M :=
      sum_le_sum fun p h => (log_weight_le (hp p h)).trans
        (div_le_div_of_nonneg_left (by norm_num) hL₀ (hlarge p h).le)
    _ = (T.card:ℝ) * (2 / log M) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 4 * log M * (2 / log M) := mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = 8 := by field_simp; ring

/-- The same constant works for every subset of the prime divisors of every admissible d. -/
theorem correction :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℝ, 2 ≤ log M → 1 ≤ log (log M) →
      ∀ d : ℕ, 0 < d → (d:ℝ) ≤ M^4 →
      ∀ T : Finset ℕ, T ⊆ d.primeFactors → W T ≤ K * log (log M) := by
  obtain ⟨C,hC,hW⟩ := W_bounds
  refine ⟨C * exp 8, by positivity, ?_⟩
  intro M hL hU d hd hdM T hT
  let P := T.filter fun p : ℕ => (p:ℝ) ≤ log M
  let Q := T.filter fun p : ℕ => ¬ (p:ℝ) ≤ log M
  have hs : P ⊆ primesAt (log M) := by
    intro p hp
    obtain ⟨ht, hl⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hl, Nat.prime_of_mem_primeFactors (hT ht)⟩
  have hp : ∀ p ∈ P, p.Prime := fun p h => Nat.prime_of_mem_primesLE (hs h)
  have hP : W P ≤ C * log (log M) := by
    apply le_trans _ (hW _ hL).2
    exact prod_le_prod_of_subset_of_one_le₀ hs
      (fun p h => (log_local (hp p h)).1.le)
      (fun p h _ => P468Finite.factor_ge (Nat.prime_of_mem_primesLE h))
  have hQ : W Q ≤ exp 8 := large_correction hL hU hd hdM
    (fun _ h => hT (mem_filter.mp h).1) (fun _ h => lt_of_not_ge (mem_filter.mp h).2)
  have he : W P * W Q = W T := prod_filter_mul_prod_filter_not T (fun p : ℕ => (p:ℝ) ≤ log M) weight
  rw [← he, mul_right_comm C]
  exact (mul_le_mul_of_nonneg_left hQ (W_pos hp).le).trans
    (mul_le_mul_of_nonneg_right hP (exp_pos _).le)

end P468Sieve
end

noncomputable section
namespace P468Sieve
open P468Spec P468Check Finset Filter Real
open scoped Classical

def sieving (M : ℝ) (d : ℕ) :=
  (primesAt (z M)).filter fun p => ¬ p ∣ d

def rate (M : ℝ) := (log (log M))^4 / (log M)^2

theorem h_bounds {M : ℝ} (hU : 1 ≤ log (log M)) :
    0 < h M ∧ (h M:ℝ) ≤ 11 * log (log M) := by
  unfold h
  have h₀ : 0 < 10 * log (log M) := by linarith
  exact ⟨Nat.ceil_pos.mpr h₀, (Nat.ceil_lt_add_one h₀.le).le.trans (by linarith)⟩

theorem z_le {M : ℝ} (hM : 1 ≤ M) (hh : 0 < h M) : z M ≤ M := by
  have ha : (1:ℝ) ≤ h M := by exact_mod_cast hh
  calc
    _ ≤ M ^ (1:ℝ) := rpow_le_rpow_of_exponent_le hM
      ((div_le_iff₀ (by positivity)).mpr (by linarith))
    _ = M := rpow_one _

theorem log_z {M : ℝ} (hM : 1 ≤ M) : log (z M) = log M / (8 * (h M:ℝ)) := by
  rw [z, log_rpow (zero_lt_one.trans_le hM)]
  ring

theorem sieving_mem {M : ℝ} (hM : 1 ≤ M) {d p : ℕ} (hp : p ∈ sieving M d) :
    p.Prime ∧ (p:ℝ) ≤ z M ∧ ¬ p ∣ d := by
  obtain ⟨h, hnd⟩ := mem_filter.mp hp
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp h
  have hz : 1 ≤ z M := one_le_rpow hM (by positivity)
  exact ⟨hpr, (Nat.cast_le.mpr hle).trans (Nat.floor_le (zero_le_one.trans hz)),hnd⟩

theorem G_le_inv {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime) :
    G R ≤ (W R)⁻¹ ^ 2 := by
  unfold G W
  rw [← prod_inv_distrib, ← prod_pow]
  apply prod_le_prod₀
  · intro p h
    have hh : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ) < p)).mpr hh)
  · intro p _
    rw [weight, inv_inv, x, show 2 / (p:ℝ) = 2 * (1 / p) by ring]
    nlinarith [sq_nonneg (1 / (p:ℝ))]

theorem correction_ratio {M : ℝ} (hM : 1 ≤ M) (hL : 2 ≤ log M) (hU : 1 ≤ log (log M))
    {d : ℕ} (hd : 0 < d) {K : ℝ}
    (hc : ∀ T : Finset ℕ, T ⊆ d.primeFactors → W T ≤ K * log (log M)) :
    (W (sieving M d))⁻¹ ≤ K * log (log M) / log (z M) := by
  let T := (primesAt (z M)).filter fun p => p ∣ d
  have hs : T ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨h, hpd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE h, hpd, hd.ne'⟩
  have hf : W T * W (sieving M d) = W (primesAt (z M)) :=
    prod_filter_mul_prod_filter_not _ (fun p => p ∣ d) weight
  have hw : 0 < W (sieving M d) :=
    W_pos fun p hp => (sieving_mem hM hp).1
  have hz : 1 ≤ z M := one_le_rpow hM (by positivity)
  have hzp : 0 < log (z M) := by
    have hh := (h_bounds hU).1
    rw [log_z hM]
    exact div_pos (by linarith) (by positivity)
  have hwz : log (z M) ≤ W (primesAt (z M)) :=
    P468Finite.W_lower_real _ (zero_le_one.trans hz)
  rw [le_div_iff₀ hzp]
  calc
    _ ≤ (W (sieving M d))⁻¹ * W (primesAt (z M)) :=
      mul_le_mul_of_nonneg_left hwz (by positivity)
    _ = W T := by rw [← hf]; field_simp
    _ ≤ _ := hc T hs

theorem product_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℝ, 1 ≤ M → 2 ≤ log M → 1 ≤ log (log M) →
      ∀ d : ℕ, 0 < d → (d:ℝ) ≤ M^4 → G (sieving M d) ≤ K * rate M := by
  obtain ⟨C,hC,hc⟩ := correction
  refine ⟨(88*C)^2, by positivity, ?_⟩
  intro M hM hL hU d hd hdM
  have hp : ∀ p ∈ sieving M d, p.Prime := fun p h => (sieving_mem hM h).1
  have hW := W_pos hp
  have hL₀ : 0 < log M := by linarith
  have hU₀ := zero_lt_one.trans_le hU
  obtain ⟨hh, hh'⟩ := h_bounds hU
  have hr := correction_ratio hM hL hU hd (hc M hL hU d hd hdM)
  have hbound : (W (sieving M d))⁻¹ ≤ 88 * C * log (log M)^2 / log M := by
    rw [log_z hM, div_div_eq_mul_div] at hr
    refine hr.trans (div_le_div_of_nonneg_right ?_ hL₀.le)
    calc
      _ ≤ C * log (log M) * (8 * (11 * log (log M))) := by gcongr
      _ = _ := by ring
  apply (G_le_inv hp).trans
  refine (pow_le_pow_left₀ (by positivity) hbound 2).trans_eq ?_
  unfold rate
  ring

end P468Sieve
end

noncomputable section
namespace P468Sieve
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-! Passing from the integral equation to two distinct forbidden classes. -/
def forbidden (B : ℕ) (D : ℤ) : Classes :=
  fun p => {0, -(D : ZMod p) * (B : ZMod p)⁻¹}

theorem nonzero_coeffs {p B C : ℕ} {D : ℤ} (hp : p.Prime) (hn : ¬ p ∣ delta B C D) :
    (B : ZMod p) ≠ 0 ∧ (C : ZMod p) ≠ 0 ∧ (D : ZMod p) ≠ 0 := by
  simp only [delta, hp.dvd_mul] at hn
  simp only [ne_eq, ZMod.natCast_eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.natCast_dvd]
  tauto

theorem forbidden_card {M : ℝ} (hM : 1 ≤ M) (B C : ℕ) (D : ℤ)
    {p : ℕ} (h : p ∈ sieving M (delta B C D)) :
    (forbidden B D p).card = 2 := by
  obtain ⟨hp,_,hn⟩ := sieving_mem hM h
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hb,_,hd⟩ := nonzero_coeffs hp hn
  exact card_pair (mul_ne_zero (neg_ne_zero.mpr hd) (inv_ne_zero hb)).symm

theorem prime_cast_ne {M : ℝ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : (p:ℝ) ≤ z M) (hh : z M < q) : (q : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hq]
  exact ne_of_lt (by exact_mod_cast hl.trans_lt hh : p < q)

theorem avoid {M : ℝ} (hM : 1 ≤ M) {B C q P : ℕ} {D : ℤ}
    (hq : q.Prime) (hlq : z M < q) (hP : P.Prime) (hlP : z M < P)
    (he : (C:ℤ) * P = (B:ℤ) * q + D)
    {p : ℕ} (h : p ∈ sieving M (delta B C D)) :
    (q : ZMod p) ∉ forbidden B D p := by
  obtain ⟨hp,hl,hn⟩ := sieving_mem hM h
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hb,hc,_⟩ := nonzero_coeffs hp hn
  have hq₀ := prime_cast_ne hp hq hl hlq
  have hP₀ := prime_cast_ne hp hP hl hlP
  have he' : (C : ZMod p) * P = (B : ZMod p) * q + D := by
    have ht := congrArg (fun t : ℤ => (t : ZMod p)) he
    push_cast at ht
    exact ht
  intro hmem
  rw [forbidden, mem_insert, mem_singleton] at hmem
  rcases hmem with h0 | h1
  · exact hq₀ h0
  · apply mul_ne_zero hc hP₀
    rw [he', h1, mul_left_comm, mul_inv_cancel₀ hb, mul_one, neg_add_cancel]

theorem qSet_le {M : ℝ} (hM : 1 ≤ M) (Y : ℝ) (B C : ℕ) (D : ℤ) :
    (qSet M Y B C D).card ≤
      (survivors (forbidden B D) (sieving M (delta B C D)) ⌊Y⌋₊).card := by
  apply card_le_card_of_injOn (fun q => q-1)
  · intro q h
    obtain ⟨hi,hq,hlq,P,hP,hlP,he⟩ := mem_filter.mp h
    obtain ⟨hq₀,hqY⟩ := mem_Ioc.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp only; omega), ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hs,hit⟩ := mem_filter.mp hp
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hq₀] at hit
    exact avoid hM hq hlq hP hlP he hs hit
  · intro q hq r hr he
    have hq₀ := (mem_Ioc.mp (mem_filter.mp hq).1).1
    have hr₀ := (mem_Ioc.mp (mem_filter.mp hr).1).1
    dsimp only at he
    omega

end P468Sieve
end

noncomputable section
namespace P468Sieve
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-! Absorption of both error terms, uniformly from Y = M^(3/4) onwards. -/
theorem log_sq_bound : ∀ᶠ M : ℝ in atTop, (log M)^2 ≤ M ^ (1/4 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).bound (by norm_num : (0:ℝ) < 1)]
    with M hM he
  have h₀ := zero_le_one.trans hM
  have hL := log_nonneg hM
  have ha : log M ≤ M^(1/8 : ℝ) := by
    simpa only [norm_of_nonneg hL, norm_of_nonneg (rpow_nonneg h₀ (1/8:ℝ)), one_mul] using he
  calc
    _ ≤ (M^(1/8 : ℝ))^2 := pow_le_pow_left₀ hL ha 2
    _ = _ := by rw [← rpow_mul_natCast h₀]; norm_num

theorem rounding_le {M Y : ℝ} (hM : 1 ≤ M) (hL : 2 ≤ log M) (hU : 1 ≤ log (log M))
    (hs : (log M)^2 ≤ M ^ (1/4 : ℝ)) (hY : M ^ (3/4 : ℝ) ≤ Y) :
    M ^ (1/2 : ℝ) ≤ Y * rate M := by
  have h₀ := zero_lt_one.trans_le hM
  have hY₀ : 0 ≤ Y := le_trans (by positivity) hY
  have hL₀ : 0 < log M := by linarith
  rw [rate, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ M ^ (1/2 : ℝ) * M ^ (1/4 : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = M ^ (3/4 : ℝ) := by rw [← rpow_add h₀]; norm_num
    _ ≤ Y := hY
    _ ≤ _ := le_mul_of_one_le_right hY₀ (one_le_pow₀ hU)

theorem tail_le {M : ℝ} (hL : 2 ≤ log M) (hU : 1 ≤ log (log M)) :
    ((log M)^10)⁻¹ ≤ rate M := by
  have hL₁ : 1 ≤ log M := by linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  calc
    _ ≤ ((log M)^2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hL₁ (by decide : 2 ≤ 10))
    _ ≤ _ := by
      rw [← one_div, rate]
      exact div_le_div_of_nonneg_right (one_le_pow₀ hU) (by positivity)

theorem sieve_estimate {M Y K : ℝ} {B C : ℕ} {D : ℤ}
    (hM : 1 ≤ M) (hL : 2 ≤ log M) (hU : 1 ≤ log (log M))
    (hs : (log M)^2 ≤ M ^ (1/4 : ℝ)) (hY : M ^ (3/4 : ℝ) ≤ Y)
    (hw : ∀ R : Finset ℕ, R ⊆ primesAt M → (∑ p ∈ R, x p) ≤ 3 * log (log M))
    (hm : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ M^4 → G (sieving M d) ≤ K * rate M)
    (hB : 0 < B) (hC : 0 < C) (hD : D ≠ 0) (hdM : (delta B C D:ℝ) ≤ M^4) :
    ((qSet M Y B C D).card : ℝ) ≤ (K+2) * Y * (log (log M))^4 / (log M)^2 := by
  let d := delta B C D
  let R := sieving M d
  let F := forbidden B D
  have hd : 0 < d := mul_pos (mul_pos (mul_pos (by decide) hB) hC) (Int.natAbs_pos.mpr hD)
  have hY₀ : 0 ≤ Y := le_trans (by positivity) hY
  have hh := (h_bounds hU).1
  have hp (p) (h : p ∈ R) := (sieving_mem hM h).1
  have hz (p) (h : p ∈ R) := (sieving_mem hM h).2.1
  have hf (p) (h : p ∈ R) : (F p).card = 2 := forbidden_card hM B C D h
  have hsub : R ⊆ primesAt M := fun p h =>
    Nat.mem_primesLE.mpr ⟨Nat.le_floor ((hz p h).trans (z_le hM hh)), hp p h⟩
  have he := (trunc_error (by linarith : 1 ≤ log M) hp hf (hw R hsub)).2
  have hmain : E R (2 * h M) ≤ K * rate M + rate M := by
    have hg : G R ≤ K * rate M := hm d hd hdM
    linarith only [he, hg, tail_le hL hU]
  calc
    _ ≤ ((survivors F R ⌊Y⌋₊).card : ℝ) := Nat.cast_le.mpr (qSet_le hM Y B C D)
    _ ≤ Y * E R (2 * h M) + M ^ (1/2 : ℝ) := sift_bound hM hh hY₀ hp hz hf
    _ ≤ Y * (K * rate M + rate M) + Y * rate M := add_le_add
      (mul_le_mul_of_nonneg_left hmain hY₀) (rounding_le hM hL hU hs hY)
    _ = _ := by unfold rate; ring

end P468Sieve
end

namespace P468Check
open Filter Real P468Spec P468Sieve

/-- The constant and the threshold are chosen before the endpoint and all
    three coefficients. The sign of D is unrestricted. -/
theorem appendixB_uniform :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℝ in atTop,
      ∀ Y : ℝ, M ^ (3/4 : ℝ) ≤ Y → Y ≤ M →
      ∀ B C : ℕ, ∀ D : ℤ, 0 < B → 0 < C → D ≠ 0 → (delta B C D : ℝ) ≤ M^4 →
        ((qSet M Y B C D).card : ℝ) ≤ c * Y * (log (log M))^4 / (log M)^2 := by
  obtain ⟨K, hK, hprod⟩ := product_bound
  refine ⟨K + 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    log_sq_bound, sum_x_bound] with M hM hL hU hs hw
  intro Y hY _ B C D hB hC hD hdM
  exact sieve_estimate hM hL hU hs hY hw (hprod M hM hL hU) hB hC hD hdM

theorem appendixB : P468Spec.AppendixB := appendixB_uniform

end P468Check

end P468Integration

