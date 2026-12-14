import Mathlib

namespace PerfectSigmaOverlapAux

open Finset

private def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private def row (p e : ℕ) : ℕ := (p ^ e).divisors.sum id

private lemma rad_pos (n : ℕ) : 0 < rad n :=
  prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

private lemma rad_mul_le (m n : ℕ) : rad (m * n) ≤ rad m * rad n := by
  calc
    _ ≤ rad (Nat.gcd m n) * rad (m * n) := Nat.le_mul_of_pos_left _ (rad_pos _)
    _ = _ := Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul m n (fun p => p)

-- Keep the radical of the individual divisor sum when applying abc to 1 + (p^(e+1)-1).
private lemma component_rad {p : ℕ} (hp : p.Prime) (e : ℕ) :
    rad ((p ^ (e+1) - 1) * p ^ (e+1)) ≤ p * p * rad (row p e) := by
  have he : p ^ (e+1) - 1 = row p e * (p-1) := by
    rw [row, Nat.sum_divisors_prime_pow hp]
    exact (geom_sum_mul_of_one_le hp.one_lt.le _).symm
  have hd : rad (p-1) ≤ p :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (Nat.prod_primeFactors_dvd _)).trans
      (Nat.sub_le _ _)
  have hpow : rad (p ^ (e+1)) = p := by
    simp [rad, Nat.primeFactors_pow_succ, hp.primeFactors]
  rw [he]
  refine (rad_mul_le _ _).trans ?_
  rw [hpow]
  calc
    _ ≤ (rad (row p e) * p) * p :=
      Nat.mul_le_mul_right _ ((rad_mul_le _ _).trans (Nat.mul_le_mul_left _ hd))
    _ = _ := by ring

private lemma component {C t : ℝ} (hC : 0 < C) (ht : 0 < t)
    (h : ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
      ((x+y : ℕ) : ℝ) ≤ C * (rad (x*y*(x+y)) : ℝ)^(1+t))
    {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p : ℝ)^e ≤ C * (p : ℝ)^(1+2*t) * (rad (row p e) : ℝ)^(1+t) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have h1 : 1 < p ^ (e+1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)
  have hb := h 1 (p ^ (e+1) - 1) Nat.one_pos (Nat.sub_pos_of_lt h1) (Nat.coprime_one_left _)
  rw [one_mul, Nat.add_sub_of_le h1.le, Nat.cast_pow] at hb
  apply le_of_mul_le_mul_right _ hp'
  rw [← pow_succ]
  refine hb.trans ?_
  calc
    _ ≤ C * ((p : ℝ) * p * rad (row p e))^(1+t) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by positivity)
      exact_mod_cast component_rad hp e
    _ = _ := by
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ p * (p : ℝ)) (Nat.cast_nonneg _),
        Real.mul_rpow hp'.le hp'.le, ← Real.rpow_add hp',
        show (1+t)+(1+t) = 1+2*t+1 by ring, Real.rpow_add hp' (1+2*t) 1, Real.rpow_one]
      ring

-- One new row contributes each common prime at most once to the new lcm overlap.
private lemma gcd_prod_dvd (a : ℕ) (f : ℕ → ℕ) (s : Finset ℕ) :
    Nat.gcd a (∏ i ∈ s, f i) ∣ ∏ i ∈ s, Nat.gcd a (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (gcd_mul_dvd_mul_gcd a (f i) (∏ j ∈ s, f j)).trans (mul_dvd_mul_left _ ih)

private def pairs (f : ℕ → ℕ) (s : Finset ℕ) : ℕ :=
  ∏ i ∈ s, ∏ j ∈ s.filter (fun j => i < j), Nat.gcd (f i) (f j)

private lemma pairs_insert (f : ℕ → ℕ) {i : ℕ} {s : Finset ℕ} (hi : ∀ j ∈ s, i < j) :
    pairs f (insert i s) = (∏ j ∈ s, Nat.gcd (f i) (f j)) * pairs f s := by
  have hnot : i ∉ s := fun h => (lt_irrefl i) (hi i h)
  unfold pairs
  rw [prod_insert hnot, filter_insert, ite_eq_right (lt_irrefl i), filter_true_of_mem hi]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [filter_insert, ite_eq_right (hi j hj).not_gt]

private lemma product_dvd (f : ℕ → ℕ) (s : Finset ℕ) :
    (∏ i ∈ s, f i) ∣ s.lcm f * pairs f s := by
  induction s using Finset.induction_on_min with
  | empty => simp [pairs]
  | insert i s hi ih =>
    have hnot : i ∉ s := fun h => (lt_irrefl i) (hi i h)
    have hl : s.lcm f ∣ ∏ j ∈ s, f j := Finset.lcm_dvd fun _ hj => dvd_prod_of_mem f hj
    have hg := (Nat.gcd_dvd_gcd_of_dvd_right (f i) hl).trans (gcd_prod_dvd _ f s)
    rw [prod_insert hnot, lcm_insert, lcm_eq_nat_lcm, pairs_insert f hi]
    refine (mul_dvd_mul_left (f i) ih).trans ?_
    rw [← mul_assoc, ← Nat.gcd_mul_lcm (f i) (s.lcm f), mul_comm (Nat.gcd _ _), mul_assoc]
    exact mul_dvd_mul_left _ (mul_dvd_mul_right hg _)

private lemma row_dvd {N p : ℕ} (hN : N.Perfect) (hp : p ∈ N.primeFactors) :
    row p (N.factorization p) ∣ 2*N := by
  rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN, Nat.sum_divisors hN.2.ne',
    row, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact dvd_prod_of_mem (fun q : ℕ => ∑ k ∈ range (N.factorization q + 1), q ^ k) hp

private lemma overlap {N : ℕ} (hN : N.Perfect) {s : Finset ℕ} (hs : s ⊆ N.primeFactors) :
    let f := fun p => rad (row p (N.factorization p))
    (∏ p ∈ s, f p) ≤ 2 * rad N * pairs f s := by
  intro f
  have hf : ∀ p, 0 < f p := fun _ => rad_pos _
  have hd : s.lcm f ∣ rad (2*N) := by
    apply Finset.lcm_dvd
    intro p hp
    apply (Nat.prod_primeFactors_dvd_iff (rad_pos (2*N)).ne').mpr
    rw [rad, Nat.primeFactors_prod_primeFactors]
    exact Nat.primeFactors_mono (row_dvd hN (hs hp)) (by have := hN.2; positivity)
  have hpos : 0 < pairs f s :=
    prod_pos fun p _ => prod_pos fun q _ => Nat.gcd_pos_of_pos_left _ (hf p)
  refine (Nat.le_of_dvd (Nat.mul_pos (rad_pos (2*N)) hpos)
    ((product_dvd f s).trans (mul_dvd_mul_right hd _))).trans ?_
  apply Nat.mul_le_mul_right
  simpa only [show rad 2 = 2 by simp [rad, Nat.prime_two.primeFactors]] using rad_mul_le 2 N

private lemma prod_rpow_nat (s : Finset ℕ) (f : ℕ → ℕ) (r : ℝ) :
    (∏ i ∈ s, (f i : ℝ)^r) = ((∏ i ∈ s, f i : ℕ) : ℝ)^r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, Nat.cast_mul, Real.mul_rpow (by positivity)
      (by positivity), ih]

-- Only primes below a fixed threshold need a separate factor of the abc constant.
private lemma absorb {C t : ℝ} (hC : 0 < C) (ht : 0 < t) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : Finset ℕ, (∀ p ∈ s, 0 < p) →
      C ^ s.card ≤ K * ((∏ p ∈ s, p : ℕ) : ℝ)^t := by
  have hlim : Filter.Tendsto (fun p : ℕ => (p : ℝ)^t) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp (hlim.eventually (Filter.eventually_ge_atTop C))
  let D := max C 1
  have hD : 1 ≤ D := le_max_right _ _
  have hD' : 0 < D := zero_lt_one.trans_le hD
  refine ⟨D^B, by positivity, ?_⟩
  intro s hs
  have hc : (s.filter (fun p => p < B)).card ≤ B := by
    exact (card_le_card (t := range B) (fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans
      (card_range B).le
  calc
    _ = ∏ _p ∈ s, C := (prod_const _).symm
    _ ≤ ∏ p ∈ s, (if p < B then D else 1) * (p : ℝ)^t := by
      refine prod_le_prod₀ (fun _ _ => hC.le) ?_
      intro p hp
      split_ifs with h
      · have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hs p hp
        exact (le_max_left C 1).trans
          (le_mul_of_one_le_right hD'.le (Real.one_le_rpow hp' ht.le))
      · rw [one_mul]
        exact hB p (le_of_not_gt h)
    _ = D ^ (s.filter (fun p => p < B)).card * ((∏ p ∈ s, p : ℕ) : ℝ)^t := by
      rw [prod_mul_distrib, ← prod_filter, prod_const, prod_rpow_nat s (fun p => p)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD hc) (by positivity)

private lemma total {C K t : ℝ} (hC : 0 < C) (hK : 0 < K) (ht : 0 < t)
    (h : ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
      ((x+y : ℕ) : ℝ) ≤ C * (rad (x*y*(x+y)) : ℝ)^(1+t))
    (habs : ∀ s : Finset ℕ, (∀ p ∈ s, 0 < p) → C ^ s.card ≤ K * ((∏ p ∈ s, p : ℕ) : ℝ)^t)
    {N : ℕ} (hN : N ≠ 0) :
    (N : ℝ) ≤ K * (rad N : ℝ)^(1+3*t) *
      ((∏ p ∈ N.primeFactors, rad (row p (N.factorization p)) : ℕ) : ℝ)^(1+3*t) := by
  let f := fun p => rad (row p (N.factorization p))
  let s := N.primeFactors
  have hr : 0 < (rad N : ℝ) := by exact_mod_cast rad_pos N
  have hf : (1 : ℝ) ≤ ((∏ p ∈ s, f p : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ ∏ p ∈ s, f p from prod_pos fun _ _ => rad_pos _)
  have ha : C ^ s.card ≤ K * (rad N : ℝ)^t :=
    habs s fun _ hp => Nat.pos_of_mem_primeFactors hp
  calc
    (N : ℝ) = ∏ p ∈ s, (p : ℝ)^(N.factorization p) := by
      have hn := congrArg (fun a : ℕ => (a : ℝ)) (Nat.prod_primeFactors_pow_factorization hN)
      simpa only [Nat.cast_prod, Nat.cast_pow] using hn
    _ ≤ ∏ p ∈ s, C * (p : ℝ)^(1+2*t) * (f p : ℝ)^(1+t) := by
      exact prod_le_prod₀ (fun _ _ => by positivity) fun _ hp =>
        component hC ht h (Nat.prime_of_mem_primeFactors hp) _
    _ = C ^ s.card * (rad N : ℝ)^(1+2*t) * ((∏ p ∈ s, f p : ℕ) : ℝ)^(1+t) := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_rpow_nat s (fun p => p),
        prod_rpow_nat s f]
      rfl
    _ ≤ K * (rad N : ℝ)^t * (rad N : ℝ)^(1+2*t) * ((∏ p ∈ s, f p : ℕ) : ℝ)^(1+3*t) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity))
        (Real.rpow_le_rpow_of_exponent_le hf (by linarith)) (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc K, ← Real.rpow_add hr, show t + (1+2*t) = 1+3*t by ring]

end PerfectSigmaOverlapAux

open PerfectSigmaOverlapAux

theorem Conjectures.OddPerfect.PerfectSigmaOverlapBudget : (by
  classical
  exact
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ,
      0 < x → 0 < y → Nat.Coprime x y →
        ((x+y : ℕ) : ℝ) ≤ C * (rad (x*y*(x+y)) : ℝ)^(1+ε)) →

    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, Odd N → N.Perfect →
      let P := N.primeFactors
      let R := fun p : ℕ => rad ((p^(N.factorization p)).divisors.sum id)
      ((N : ℝ) ≤ C * (rad N : ℝ)^(1+ε) * ((∏ p ∈ P, R p : ℕ) : ℝ)^(1+ε)) ∧
      ∀ S : Finset ℕ, S ⊆ P →
        (∏ p ∈ S, R p) ≤ 2 * rad N *
          ∏ p ∈ S, ∏ q ∈ S.filter (fun q => p < q), Nat.gcd (R p) (R q)) := by
  refine fun habc ε hε => ?_
  have ht : 0 < ε / 3 := by positivity
  obtain ⟨C,hC,h⟩ := habc (ε/3) ht
  obtain ⟨K,hK,habs⟩ := absorb hC ht
  refine ⟨K,hK,?_⟩
  intro N _ hN
  refine ⟨?_,fun S hS => overlap hN hS⟩
  have hb := total hC hK ht h habs hN.2.ne'
  rw [show 3 * (ε / 3) = ε by ring] at hb
  exact hb
