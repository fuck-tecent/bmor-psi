import Mathlib

/-!
# PROB-L4 Module 0: Pure Mathlib Foundations (`L4Base`)

Self-contained algebraic and elementary analytic tools for
`L-goldbach-ogp07-replace-distinct` (`Conjectures.Goldbach.Ogp07.L4`):
1. `B`-smooth × `B`-rough factorization (`smoothPart`, `roughPart`) and
   `d`-smooth × `d`-coprime factorization (`divSmoothPart`, `divCoprimePart`),
   with uniqueness, coprimality, and multiplicativity.
2. Pigeonhole Dirichlet rational approximation (`dirichlet_approx`).
3. Discrete Abel summation on `Finset.range` and `Finset.Ioc` plus
   phase difference bounds for `exp(I * x)` and `n^(I * t) * e(β * n)`.
4. Finite-product telescoping on `Fin (k + 1)` and algebraic pretentious
   triangle inequality (4-line norm identity, zero square roots).
5. Rankin smooth-tail bounds via `Finset.induction_on` (`sum_inv_divSmooth_tail_le`
   and `sum_inv_roughSmooth_tail_le`).
6. Finite Dirichlet character expansion of `e((r / q) * a)` for `Nat.Coprime a q`.
-/

namespace Conjectures.Goldbach.Ogp07.L4

open Finset
open scoped BigOperators Classical

noncomputable section

/-- Additive character `e(x) = exp(2π i x)` (local alias matching `L1Interface.eC`). -/
def eC4 (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma norm_eC4 (x : ℝ) : ‖eC4 x‖ = 1 := by
  unfold eC4
  have h : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eC4_add (x y : ℝ) : eC4 (x + y) = eC4 x * eC4 y := by
  unfold eC4
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eC4_int_eq_one (k : ℤ) : eC4 (k : ℝ) = 1 := by
  unfold eC4
  have h : (2 : ℂ) * Real.pi * Complex.I * (((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eC4_periodic_int (x : ℝ) (k : ℤ) : eC4 (x + k) = eC4 x := by
  rw [eC4_add, eC4_int_eq_one, mul_one]

/-! ### Section 1: Smooth–Rough and Divisor-Smooth Factorizations -/

/-- The `B`-smooth part of `n`: product of prime powers `p^(v_p(n))` with `p ≤ B`. -/
def smoothPart (B : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ B), p ^ (n.factorization p)

/-- The `B`-rough part of `n`: product of prime powers `p^(v_p(n))` with `B < p`. -/
def roughPart (B : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => B < (p : ℝ)), p ^ (n.factorization p)

lemma smoothPart_pos (B : ℝ) (n : ℕ) : 0 < smoothPart B n := by
  unfold smoothPart
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma roughPart_pos (B : ℝ) (n : ℕ) : 0 < roughPart B n := by
  unfold roughPart
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma smoothPart_one (B : ℝ) : smoothPart B 1 = 1 := by
  simp [smoothPart]

lemma roughPart_one (B : ℝ) : roughPart B 1 = 1 := by
  simp [roughPart]

lemma smoothPart_mul_roughPart (B : ℝ) {n : ℕ} (hn : 0 < n) :
    smoothPart B n * roughPart B n = n := by
  unfold smoothPart roughPart
  have hdisj : Disjoint
      (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ B))
      (n.primeFactors.filter (fun p : ℕ => B < (p : ℝ))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    linarith
  have hunion :
      (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ B)) ∪
      (n.primeFactors.filter (fun p : ℕ => B < (p : ℝ))) = n.primeFactors := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hle : (p : ℝ) ≤ B
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, lt_of_not_ge hle⟩
  rw [← Finset.prod_union hdisj, hunion]
  have hprod := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  exact hprod

private lemma prime_dvd_prod_pow_primeFactors {S : Finset ℕ} {f : ℕ → ℕ} {q : ℕ}
    (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime)
    (hdvd : q ∣ ∏ p ∈ S, p ^ (f p)) : q ∈ S := by
  induction S using Finset.induction_on with
  | empty =>
    simp at hdvd
    exact absurd hdvd hq.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
      have hqa : q ∣ a := hq.dvd_of_dvd_pow h1
      have hqeq : q = a := (ha_prime.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one
      rw [hqeq]
      exact Finset.mem_insert_self a s
    · exact Finset.mem_insert_of_mem (ih (fun p hp => hS p (Finset.mem_insert_of_mem hp)) h2)

lemma smoothPart_primeFactors_le (B : ℝ) (n : ℕ) :
    ∀ p ∈ (smoothPart B n).primeFactors, (p : ℝ) ≤ B := by
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ smoothPart B n := Nat.dvd_of_mem_primeFactors hp
  have hmem := prime_dvd_prod_pow_primeFactors hpr
    (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hdvd
  exact (Finset.mem_filter.mp hmem).2

lemma roughPart_primeFactors_gt (B : ℝ) (n : ℕ) :
    ∀ p ∈ (roughPart B n).primeFactors, B < (p : ℝ) := by
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ roughPart B n := Nat.dvd_of_mem_primeFactors hp
  have hmem := prime_dvd_prod_pow_primeFactors hpr
    (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hdvd
  exact (Finset.mem_filter.mp hmem).2

lemma coprime_smoothPart_roughPart (B : ℝ) (n : ℕ) :
    Nat.Coprime (smoothPart B n) (roughPart B n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let p := (Nat.gcd (smoothPart B n) (roughPart B n)).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpd : p ∣ Nat.gcd (smoothPart B n) (roughPart B n) := Nat.minFac_dvd _
  have hps : p ∈ (smoothPart B n).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), (smoothPart_pos B n).ne'⟩
  have hpr : p ∈ (roughPart B n).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_right _ _), (roughPart_pos B n).ne'⟩
  have h1 := smoothPart_primeFactors_le B n p hps
  have h2 := roughPart_primeFactors_gt B n p hpr
  linarith

lemma smoothPart_roughPart_unique (B : ℝ) {d a : ℕ} (hd : 0 < d) (ha : 0 < a)
    (hds : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ B)
    (har : ∀ p ∈ a.primeFactors, B < (p : ℝ)) :
    smoothPart B (d * a) = d ∧ roughPart B (d * a) = a := by
  have hcop : Nat.Coprime d a := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd d a).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpd : p ∣ Nat.gcd d a := Nat.minFac_dvd _
    have h1 := hds p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), hd.ne'⟩)
    have h2 := har p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_right _ _), ha.ne'⟩)
    linarith
  have hpf : (d * a).primeFactors = d.primeFactors ∪ a.primeFactors :=
    Nat.primeFactors_mul hd.ne' ha.ne'
  have hfac : ∀ p, (d * a).factorization p = d.factorization p + a.factorization p := by
    intro p
    rw [Nat.factorization_mul hd.ne' ha.ne', Finsupp.add_apply]
  have hs_set : (d * a).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ B) = d.primeFactors := by
    ext p
    rw [Finset.mem_filter, hpf, Finset.mem_union]
    constructor
    · rintro ⟨hd1 | ha1, hle⟩
      · exact hd1
      · linarith [har p ha1]
    · intro hd1
      exact ⟨Or.inl hd1, hds p hd1⟩
  have hr_set : (d * a).primeFactors.filter (fun p : ℕ => B < (p : ℝ)) = a.primeFactors := by
    ext p
    rw [Finset.mem_filter, hpf, Finset.mem_union]
    constructor
    · rintro ⟨hd1 | ha1, hgt⟩
      · linarith [hds p hd1]
      · exact ha1
    · intro ha1
      exact ⟨Or.inr ha1, har p ha1⟩
  have hs_eq : smoothPart B (d * a) = d := by
    unfold smoothPart
    rw [hs_set]
    have hcongr : ∏ p ∈ d.primeFactors, p ^ ((d * a).factorization p) =
        ∏ p ∈ d.primeFactors, p ^ (d.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hfac]
      have hpa : p ∉ a.primeFactors := fun h => by linarith [hds p hp, har p h]
      have ha0 : a.factorization p = 0 := by
        by_contra hne0
        exact hpa (Nat.support_factorization a ▸ Finsupp.mem_support_iff.mpr hne0)
      rw [ha0, add_zero]
    rw [hcongr]
    have hprod := Nat.prod_factorization_pow_eq_self hd.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    exact hprod
  have hr_eq : roughPart B (d * a) = a := by
    have hmul := smoothPart_mul_roughPart B (Nat.mul_pos hd ha)
    rw [hs_eq] at hmul
    exact Nat.eq_of_mul_eq_mul_left hd hmul
  exact ⟨hs_eq, hr_eq⟩

lemma smoothPart_mul_of_coprime (B : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (_hcop : Nat.Coprime m n) :
    smoothPart B (m * n) = smoothPart B m * smoothPart B n ∧
    roughPart B (m * n) = roughPart B m * roughPart B n := by
  have hm_eq := smoothPart_mul_roughPart B hm
  have hn_eq := smoothPart_mul_roughPart B hn
  have hmn : m * n = (smoothPart B m * smoothPart B n) * (roughPart B m * roughPart B n) := by
    conv_lhs => rw [← hm_eq, ← hn_eq]
    ring
  rw [hmn]
  refine smoothPart_roughPart_unique B
    (Nat.mul_pos (smoothPart_pos B m) (smoothPart_pos B n))
    (Nat.mul_pos (roughPart_pos B m) (roughPart_pos B n)) ?_ ?_
  · intro p hp
    rw [Nat.primeFactors_mul (smoothPart_pos B m).ne' (smoothPart_pos B n).ne',
      Finset.mem_union] at hp
    exact hp.elim (smoothPart_primeFactors_le B m p) (smoothPart_primeFactors_le B n p)
  · intro p hp
    rw [Nat.primeFactors_mul (roughPart_pos B m).ne' (roughPart_pos B n).ne',
      Finset.mem_union] at hp
    exact hp.elim (roughPart_primeFactors_gt B m p) (roughPart_primeFactors_gt B n p)

/-- The `d`-smooth part of `n`: product of prime powers `p^(v_p(n))` with `p ∣ d`. -/
def divSmoothPart (d n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ∣ d), p ^ (n.factorization p)

/-- The `d`-coprime part of `n`: product of prime powers `p^(v_p(n))` with `¬ p ∣ d`. -/
def divCoprimePart (d n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ d), p ^ (n.factorization p)

lemma divSmoothPart_pos (d n : ℕ) : 0 < divSmoothPart d n := by
  unfold divSmoothPart
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma divCoprimePart_pos (d n : ℕ) : 0 < divCoprimePart d n := by
  unfold divCoprimePart
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma divSmoothPart_mul_divCoprimePart (d : ℕ) {n : ℕ} (hn : 0 < n) :
    divSmoothPart d n * divCoprimePart d n = n := by
  unfold divSmoothPart divCoprimePart
  have hdisj : Disjoint
      (n.primeFactors.filter (fun p => p ∣ d))
      (n.primeFactors.filter (fun p => ¬ p ∣ d)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
  have hunion :
      (n.primeFactors.filter (fun p => p ∣ d)) ∪
      (n.primeFactors.filter (fun p => ¬ p ∣ d)) = n.primeFactors := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hdvd : p ∣ d
      · exact Or.inl ⟨h, hdvd⟩
      · exact Or.inr ⟨h, hdvd⟩
  rw [← Finset.prod_union hdisj, hunion]
  have hprod := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  exact hprod

lemma divSmoothPart_primeFactors_dvd (d n : ℕ) :
    ∀ p ∈ (divSmoothPart d n).primeFactors, p ∣ d := by
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ divSmoothPart d n := Nat.dvd_of_mem_primeFactors hp
  have hmem := prime_dvd_prod_pow_primeFactors hpr
    (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hdvd
  exact (Finset.mem_filter.mp hmem).2

lemma coprime_divCoprimePart (d n : ℕ) : Nat.Coprime (divCoprimePart d n) d := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let p := (Nat.gcd (divCoprimePart d n) d).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpd : p ∣ Nat.gcd (divCoprimePart d n) d := Nat.minFac_dvd _
  have h1 : p ∣ divCoprimePart d n := hpd.trans (Nat.gcd_dvd_left _ _)
  have h2 : p ∣ d := hpd.trans (Nat.gcd_dvd_right _ _)
  have hmem := prime_dvd_prod_pow_primeFactors hp
    (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) h1
  exact (Finset.mem_filter.mp hmem).2 h2

lemma coprime_divSmoothPart_divCoprimePart (d n : ℕ) :
    Nat.Coprime (divSmoothPart d n) (divCoprimePart d n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let p := (Nat.gcd (divSmoothPart d n) (divCoprimePart d n)).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpd : p ∣ Nat.gcd (divSmoothPart d n) (divCoprimePart d n) := Nat.minFac_dvd _
  have h1 : p ∣ d := divSmoothPart_primeFactors_dvd d n p
    (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), (divSmoothPart_pos d n).ne'⟩)
  have h2 : p ∣ divCoprimePart d n := hpd.trans (Nat.gcd_dvd_right _ _)
  have hcop := coprime_divCoprimePart d n
  have h3 : p ∣ Nat.gcd (divCoprimePart d n) d := Nat.dvd_gcd h2 h1
  rw [hcop.gcd_eq_one] at h3
  exact hp.ne_one (Nat.dvd_one.mp h3)

lemma divSmoothPart_divCoprimePart_unique (d : ℕ) {a m : ℕ} (ha : 0 < a) (hm : 0 < m)
    (has : ∀ p ∈ a.primeFactors, p ∣ d) (hmc : Nat.Coprime m d) :
    divSmoothPart d (a * m) = a ∧ divCoprimePart d (a * m) = m := by
  have hcop : Nat.Coprime a m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd a m).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpd : p ∣ Nat.gcd a m := Nat.minFac_dvd _
    have h1 : p ∣ d := has p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), ha.ne'⟩)
    have h2 : p ∣ m := hpd.trans (Nat.gcd_dvd_right _ _)
    have h3 : p ∣ Nat.gcd m d := Nat.dvd_gcd h2 h1
    rw [hmc.gcd_eq_one] at h3
    exact hp.ne_one (Nat.dvd_one.mp h3)
  have hpf : (a * m).primeFactors = a.primeFactors ∪ m.primeFactors :=
    Nat.primeFactors_mul ha.ne' hm.ne'
  have hfac : ∀ p, (a * m).factorization p = a.factorization p + m.factorization p := by
    intro p; rw [Nat.factorization_mul ha.ne' hm.ne', Finsupp.add_apply]
  have hs_set : (a * m).primeFactors.filter (fun p => p ∣ d) = a.primeFactors := by
    ext p
    rw [Finset.mem_filter, hpf, Finset.mem_union]
    constructor
    · rintro ⟨ha1 | hm1, hdvd⟩
      · exact ha1
      · exfalso
        have hp := Nat.prime_of_mem_primeFactors hm1
        have hpm := Nat.dvd_of_mem_primeFactors hm1
        have h3 : p ∣ Nat.gcd m d := Nat.dvd_gcd hpm hdvd
        rw [hmc.gcd_eq_one] at h3
        exact hp.ne_one (Nat.dvd_one.mp h3)
    · intro ha1
      exact ⟨Or.inl ha1, has p ha1⟩
  have hs_eq : divSmoothPart d (a * m) = a := by
    unfold divSmoothPart
    rw [hs_set]
    have hcongr : ∏ p ∈ a.primeFactors, p ^ ((a * m).factorization p) =
        ∏ p ∈ a.primeFactors, p ^ (a.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hfac]
      have hpm : p ∉ m.primeFactors := by
        intro hmem
        have hpr := Nat.prime_of_mem_primeFactors hmem
        have h3 : p ∣ Nat.gcd m d := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hmem) (has p hp)
        rw [hmc.gcd_eq_one] at h3
        exact hpr.ne_one (Nat.dvd_one.mp h3)
      have hm0 : m.factorization p = 0 := by
        by_contra hne0
        exact hpm (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne0)
      rw [hm0, add_zero]
    rw [hcongr]
    have hprod := Nat.prod_factorization_pow_eq_self ha.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    exact hprod
  have hr_eq : divCoprimePart d (a * m) = m := by
    have hmul := divSmoothPart_mul_divCoprimePart d (Nat.mul_pos ha hm)
    rw [hs_eq] at hmul
    exact Nat.eq_of_mul_eq_mul_left ha hmul
  exact ⟨hs_eq, hr_eq⟩

/-! ### Section 2: Pigeonhole Dirichlet Rational Approximation -/

/-- Dirichlet's approximation theorem: for any `α : ℝ` and `Q ≥ 1`, there exist
`1 ≤ q ≤ Q` and `a : ℤ` with `Nat.Coprime a.natAbs q` and `|α - a / q| ≤ 1 / (q * Q)`. -/
lemma dirichlet_approx (α : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  let f : ℕ → ℕ := fun j => ⌊Int.fract ((j : ℝ) * α) * (Q : ℝ)⌋₊
  have hmaps : ∀ j ∈ Finset.Icc 0 Q, f j ∈ Finset.range Q := by
    intro j _
    rw [Finset.mem_range]
    have hfr_lt : Int.fract ((j : ℝ) * α) < 1 := Int.fract_lt_one _
    have hfr_nn : 0 ≤ Int.fract ((j : ℝ) * α) := Int.fract_nonneg _
    have hprod_lt : Int.fract ((j : ℝ) * α) * (Q : ℝ) < (Q : ℝ) := by nlinarith
    exact (Nat.floor_lt (mul_nonneg hfr_nn hQpos.le)).mpr hprod_lt
  have hcard : (Finset.range Q).card < (Finset.Icc 0 Q).card := by
    rw [Finset.card_range, Nat.card_Icc]; omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hj1_le : j₁ ≤ Q := (Finset.mem_Icc.mp hj₁).2
  have hj2_le : j₂ ≤ Q := (Finset.mem_Icc.mp hj₂).2
  have hpair : ∃ (u v : ℕ), u < v ∧ v ≤ Q ∧ f u = f v := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j₁, j₂, hlt, hj2_le, hfeq⟩
    · exact ⟨j₂, j₁, hgt, hj1_le, hfeq.symm⟩
  obtain ⟨u, v, huv, hvQ, hfuv⟩ := hpair
  set q₀ : ℕ := v - u
  have hq0_pos : 1 ≤ q₀ := by omega
  have hq0_le : q₀ ≤ Q := by omega
  set a₀ : ℤ := ⌊(v : ℝ) * α⌋ - ⌊(u : ℝ) * α⌋
  have hdiff_eq : (q₀ : ℝ) * α - (a₀ : ℝ) = Int.fract ((v : ℝ) * α) - Int.fract ((u : ℝ) * α) := by
    have hq0_cast : (q₀ : ℝ) = (v : ℝ) - (u : ℝ) := by exact_mod_cast Nat.cast_sub huv.le
    have ha0_cast : (a₀ : ℝ) = (⌊(v : ℝ) * α⌋ : ℝ) - (⌊(u : ℝ) * α⌋ : ℝ) := by push_cast [a₀]; rfl
    rw [hq0_cast, ha0_cast, Int.fract, Int.fract]
    ring
  have hfr_diff : |Int.fract ((v : ℝ) * α) - Int.fract ((u : ℝ) * α)| ≤ 1 / (Q : ℝ) := by
    have h1 : (f u : ℝ) ≤ Int.fract ((u : ℝ) * α) * (Q : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hQpos.le)
    have h2 : Int.fract ((u : ℝ) * α) * (Q : ℝ) < (f u : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (f v : ℝ) ≤ Int.fract ((v : ℝ) * α) * (Q : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hQpos.le)
    have h4 : Int.fract ((v : ℝ) * α) * (Q : ℝ) < (f v : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hfuv] at h1 h2
    have habs : |(Int.fract ((v : ℝ) * α) - Int.fract ((u : ℝ) * α)) * (Q : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hQpos] at habs
    rwa [le_div_iff₀ hQpos]
  -- Reduce (a₀, q₀) by their gcd
  set g : ℕ := Nat.gcd a₀.natAbs q₀
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun h0 => by
    have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
  set q : ℕ := q₀ / g
  set a : ℤ := a₀ / (g : ℤ)
  have hq_mul : g * q = q₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₀.natAbs q₀)
  have ha_dvd : (g : ℤ) ∣ a₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left a₀.natAbs q₀)
  have ha_mul : (g : ℤ) * a = a₀ := Int.mul_ediv_cancel' ha_dvd
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg_pos
  have hq_le : q ≤ Q := (Nat.div_le_self q₀ g).trans hq0_le
  have ha_natAbs : a.natAbs = a₀.natAbs / g := by
    have h1 : g * a.natAbs = a₀.natAbs := by
      have := congrArg Int.natAbs ha_mul
      simpa [Int.natAbs_mul] using this
    exact Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm)
  have hcop : Nat.Coprime a.natAbs q := by
    rw [ha_natAbs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  refine ⟨q, a, hq_pos, hq_le, hcop, ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hq0pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0_pos
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hfrac : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q₀ : ℝ) := by
    have hq0R : (q₀ : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hq_mul.symm
    have ha0R : (a₀ : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast ha_mul.symm
    rw [hq0R, ha0R, mul_div_mul_left _ _ hgpos.ne']
  rw [hfrac]
  have hrew : α - (a₀ : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) * α - (a₀ : ℝ)) / (q₀ : ℝ) := by
    field_simp [hq0pos.ne']
  rw [hrew, abs_div, abs_of_pos hq0pos, hdiff_eq]
  calc |Int.fract ((v : ℝ) * α) - Int.fract ((u : ℝ) * α)| / (q₀ : ℝ)
      ≤ (1 / (Q : ℝ)) / (q₀ : ℝ) := div_le_div_of_nonneg_right hfr_diff hq0pos.le
    _ = 1 / ((q₀ : ℝ) * (Q : ℝ)) := by ring
    _ ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
        refine one_div_le_one_div_of_le (mul_pos hqpos hQpos) ?_
        have hqq0 : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast Nat.div_le_self q₀ g
        exact mul_le_mul_of_nonneg_right hqq0 hQpos.le

/-! ### Section 3: Discrete Abel Summation and Phase Difference Bounds -/

/-- Exact discrete Abel summation identity on `Finset.range (k + 1)`. -/
lemma abel_summation_range_succ (f g : ℕ → ℂ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), f i * g i =
      (∑ i ∈ Finset.range (k + 1), f i) * g k +
      ∑ m ∈ Finset.range k, (∑ i ∈ Finset.range (m + 1), f i) * (g m - g (m + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun m =>
      (∑ i ∈ Finset.range (m + 1), f i) * (g m - g (m + 1)))]
    rw [Finset.sum_range_succ (f := f) (k + 1)]
    ring

/-- Norm bound from discrete Abel summation on `Finset.range k`. -/
lemma norm_sum_mul_le_of_init_range (f g : ℕ → ℂ) (k : ℕ) {M : ℝ} (_hM : 0 ≤ M)
    (hpref : ∀ m, 1 ≤ m → m ≤ k → ‖∑ i ∈ Finset.range m, f i‖ ≤ M) :
    ‖∑ i ∈ Finset.range k, f i * g i‖ ≤
      if k = 0 then 0 else M * (‖g (k - 1)‖ + ∑ m ∈ Finset.range (k - 1), ‖g m - g (m + 1)‖) := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [abel_summation_range_succ]
    calc ‖(∑ i ∈ Finset.range (k + 1), f i) * g k +
          ∑ m ∈ Finset.range k, (∑ i ∈ Finset.range (m + 1), f i) * (g m - g (m + 1))‖
        ≤ ‖(∑ i ∈ Finset.range (k + 1), f i) * g k‖ +
          ‖∑ m ∈ Finset.range k, (∑ i ∈ Finset.range (m + 1), f i) * (g m - g (m + 1))‖ :=
          norm_add_le _ _
      _ ≤ M * ‖g k‖ + ∑ m ∈ Finset.range k, M * ‖g m - g (m + 1)‖ := by
          gcongr
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hpref (k + 1) (by omega) le_rfl) (norm_nonneg _)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
            have hmk : m < k := Finset.mem_range.mp hm
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hpref (m + 1) (by omega) (by omega)) (norm_nonneg _)
      _ = M * (‖g k‖ + ∑ m ∈ Finset.range k, ‖g m - g (m + 1)‖) := by
          rw [← Finset.mul_sum, mul_add]

/-- Discrete Abel summation on `Finset.Ioc A B` using initial sums on `Finset.Icc 1 m`. -/
lemma norm_sum_Ioc_mul_le_of_init (f g : ℕ → ℂ) {A B : ℕ} (hAB : A < B)
    {M : ℕ → ℝ} (hM_nn : ∀ m, 0 ≤ M m)
    (hpref : ∀ m ∈ Finset.Icc A B, ‖∑ n ∈ Finset.Icc 1 m, f n‖ ≤ M m) :
    ‖∑ n ∈ Finset.Ioc A B, f n * g n‖ ≤
      M B * ‖g B‖ + M A * ‖g (A + 1)‖ +
        ∑ m ∈ Finset.Ico (A + 1) B, M m * ‖g m - g (m + 1)‖ := by
  let S : ℕ → ℂ := fun m => ∑ n ∈ Finset.Icc 1 m, f n
  have hS_step : ∀ m : ℕ, f (m + 1) = S (m + 1) - S m := by
    intro m
    dsimp only [S]
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot]; ring
  have hid : ∀ k : ℕ, ∑ n ∈ Finset.Ioc A (A + 1 + k), f n * g n =
      S (A + 1 + k) * g (A + 1 + k) - S A * g (A + 1) +
        ∑ m ∈ Finset.Ico (A + 1) (A + 1 + k), S m * (g m - g (m + 1)) := by
    intro k
    induction k with
    | zero =>
      have h1 : Finset.Ioc A (A + 1) = {A + 1} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      simp only [h1, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero,
        hS_step A]
      ring
    | succ k ih =>
      have hIoc : Finset.Ioc A (A + 1 + (k + 1)) =
          insert (A + 1 + (k + 1)) (Finset.Ioc A (A + 1 + k)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot1 : A + 1 + (k + 1) ∉ Finset.Ioc A (A + 1 + k) := by simp
      have hIco : Finset.Ico (A + 1) (A + 1 + (k + 1)) =
          insert (A + 1 + k) (Finset.Ico (A + 1) (A + 1 + k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot2 : A + 1 + k ∉ Finset.Ico (A + 1) (A + 1 + k) := by simp
      rw [hIoc, Finset.sum_insert hnot1, ih, hIco, Finset.sum_insert hnot2]
      have hstep := hS_step (A + 1 + k)
      have heq : A + 1 + (k + 1) = A + 1 + k + 1 := by omega
      rw [heq, hstep]
      ring
  have hBeq : B = A + 1 + (B - A - 1) := by omega
  have hmain := hid (B - A - 1)
  rw [← hBeq] at hmain
  rw [hmain]
  have h1 : ‖S B * g B - S A * g (A + 1) + ∑ m ∈ Finset.Ico (A + 1) B, S m * (g m - g (m + 1))‖ ≤
      ‖S B * g B‖ + ‖S A * g (A + 1)‖ +
        ‖∑ m ∈ Finset.Ico (A + 1) B, S m * (g m - g (m + 1))‖ := by
    calc _ ≤ ‖S B * g B - S A * g (A + 1)‖ +
            ‖∑ m ∈ Finset.Ico (A + 1) B, S m * (g m - g (m + 1))‖ := norm_add_le _ _
      _ ≤ (‖S B * g B‖ + ‖S A * g (A + 1)‖) + _ := by
          gcongr; exact norm_sub_le _ _
  refine h1.trans ?_
  have hB_mem : B ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨hAB.le, le_rfl⟩
  have hA_mem : A ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨le_rfl, hAB.le⟩
  have hb1 : ‖S B * g B‖ ≤ M B * ‖g B‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hpref B hB_mem) (norm_nonneg _)
  have hb2 : ‖S A * g (A + 1)‖ ≤ M A * ‖g (A + 1)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hpref A hA_mem) (norm_nonneg _)
  have hb3 : ‖∑ m ∈ Finset.Ico (A + 1) B, S m * (g m - g (m + 1))‖ ≤
      ∑ m ∈ Finset.Ico (A + 1) B, M m * ‖g m - g (m + 1)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hm' := Finset.mem_Ico.mp hm
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (hpref m (Finset.mem_Icc.mpr ⟨by omega, hm'.2.le⟩)) (norm_nonneg _)
  have _ := hM_nn
  linarith

/-- Lipschitz bound on the unit circle: `‖exp(I * x) - exp(I * y)‖ ≤ |x - y|`. -/
lemma norm_exp_I_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hfact : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set θ : ℝ := x - y
  have hcs : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      (Real.cos θ - 1 : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]
    push_cast [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ring
  have hnorm_sq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
    rw [Complex.sq_norm, Complex.normSq_apply, hcs]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, add_zero,
      Complex.add_im, Complex.sub_im, Complex.one_im, sub_self, Complex.mul_im,
      zero_add]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hhalf : 2 - 2 * Real.cos θ = (2 * Real.sin (θ / 2)) ^ 2 := by
    have h1 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at this
      nlinarith
    nlinarith
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hnorm_sq, hhalf]
    have h1 : |2 * Real.sin (θ / 2)| ≤ |θ| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
      linarith
    have h2 : (2 * Real.sin (θ / 2)) ^ 2 = |2 * Real.sin (θ / 2)| ^ 2 := (sq_abs _).symm
    rw [h2]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

lemma norm_eC4_sub_le (x y : ℝ) : ‖eC4 x - eC4 y‖ ≤ 2 * Real.pi * |x - y| := by
  unfold eC4
  have h1 : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (2 : ℂ) * Real.pi * Complex.I * (y : ℂ) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2]
  calc ‖Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)‖
      ≤ |2 * Real.pi * x - 2 * Real.pi * y| := norm_exp_I_sub_le _ _
    _ = 2 * Real.pi * |x - y| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]

/-- Step difference bound for `m ↦ exp(I * t * log m) * eC4 (γ * m)`. -/
lemma norm_arch_phase_step_le (t γ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ‖Complex.exp (Complex.I * (t : ℂ) * Real.log (m : ℝ)) * eC4 (γ * (m : ℝ)) -
      Complex.exp (Complex.I * (t : ℂ) * Real.log ((m + 1 : ℕ) : ℝ)) * eC4 (γ * ((m + 1 : ℕ) : ℝ))‖ ≤
      |t| / (m : ℝ) + 2 * Real.pi * |γ| := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 : Complex.exp (Complex.I * (t : ℂ) * Real.log (m : ℝ)) * eC4 (γ * (m : ℝ)) =
      Complex.exp (((t * Real.log (m : ℝ) + 2 * Real.pi * γ * (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
    unfold eC4; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (Complex.I * (t : ℂ) * Real.log ((m + 1 : ℕ) : ℝ)) *
        eC4 (γ * ((m + 1 : ℕ) : ℝ)) =
      Complex.exp (((t * Real.log ((m + 1 : ℕ) : ℝ) + 2 * Real.pi * γ * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.I) := by
    unfold eC4; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, h2]
  have hdiff := norm_exp_I_sub_le
    (t * Real.log (m : ℝ) + 2 * Real.pi * γ * (m : ℝ))
    (t * Real.log ((m + 1 : ℕ) : ℝ) + 2 * Real.pi * γ * ((m + 1 : ℕ) : ℝ))
  refine hdiff.trans ?_
  have hlog : |Real.log (m : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)| ≤ 1 / (m : ℝ) := by
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hle : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast Nat.le_succ m)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, ← Real.log_div hm1_pos.ne' hm_pos.ne']
    have hdiv : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
      push_cast; field_simp [hm_pos.ne']
    rw [hdiv]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hrew : (t * Real.log (m : ℝ) + 2 * Real.pi * γ * (m : ℝ)) -
      (t * Real.log ((m + 1 : ℕ) : ℝ) + 2 * Real.pi * γ * ((m + 1 : ℕ) : ℝ)) =
      t * (Real.log (m : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) - 2 * Real.pi * γ := by
    push_cast; ring
  rw [hrew]
  calc |t * (Real.log (m : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) - 2 * Real.pi * γ|
      ≤ |t * (Real.log (m : ℝ) - Real.log ((m + 1 : ℕ) : ℝ))| + |2 * Real.pi * γ| := abs_sub _ _
    _ = |t| * |Real.log (m : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)| + 2 * Real.pi * |γ| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    _ ≤ |t| * (1 / (m : ℝ)) + 2 * Real.pi * |γ| := by gcongr
    _ = |t| / (m : ℝ) + 2 * Real.pi * |γ| := by ring

/-! ### Section 4: Finite-Product Telescoping and Pretentious Triangle Inequality -/

/-- Exact telescoping identity for `∏ i : Fin n, a i - ∏ i : Fin n, b i`. -/
lemma fin_prod_sub_prod_eq {n : ℕ} (a b : Fin n → ℂ) :
    (∏ i : Fin n, a i) - (∏ i : Fin n, b i) =
      ∑ j : Fin n,
        (∏ i ∈ Finset.univ.filter (fun i : Fin n => i < j), b i) *
        (a j - b j) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin n => j < i), a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ i : Fin n, a i.castSucc) * a (Fin.last n) -
        (∏ i : Fin n, b i.castSucc) * b (Fin.last n) =
        ((∏ i : Fin n, a i.castSucc) - (∏ i : Fin n, b i.castSucc)) * a (Fin.last n) +
        (∏ i : Fin n, b i.castSucc) * (a (Fin.last n) - b (Fin.last n)) := by ring
    rw [hsplit, ih (fun i => a i.castSucc) (fun i => b i.castSucc), Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : Finset.univ.filter (fun i : Fin (n + 1) => i < j.castSucc) =
          (Finset.univ.filter (fun i : Fin n => i < j)).map Fin.castSuccEmb := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        constructor
        · intro hi
          have hval : i.val < n := lt_trans hi j.isLt
          exact ⟨⟨i.val, hval⟩, hi, Fin.ext rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact hx
      have hgt : Finset.univ.filter (fun i : Fin (n + 1) => j.castSucc < i) =
          insert (Fin.last n)
            ((Finset.univ.filter (fun i : Fin n => j < i)).map Fin.castSuccEmb) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
          Fin.castSuccEmb_apply]
        constructor
        · intro hi
          by_cases hlast : i = Fin.last n
          · exact Or.inl hlast
          · right
            have hval : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
              (fun h => hlast (Fin.ext h))
            exact ⟨⟨i.val, hval⟩, hi, Fin.ext rfl⟩
        · rintro (rfl | ⟨x, hx, rfl⟩)
          · exact Fin.castSucc_lt_last j
          · exact hx
      have hnot : Fin.last n ∉
          (Finset.univ.filter (fun i : Fin n => j < i)).map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSuccEmb_apply, not_exists, not_and]
        intro x _ h
        exact (Fin.castSucc_lt_last x).ne h
      rw [hlt, hgt, Finset.prod_map, Finset.prod_insert hnot, Finset.prod_map]
      simp only [Fin.castSuccEmb_apply]
      ring
    · have hlt_last : Finset.univ.filter (fun i : Fin (n + 1) => i < Fin.last n) =
          Finset.univ.map Fin.castSuccEmb := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        constructor
        · intro hi
          exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨x, rfl⟩
          exact Fin.castSucc_lt_last x
      have hgt_last : Finset.univ.filter (fun i : Fin (n + 1) => Fin.last n < i) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact not_lt_of_ge (Fin.le_last i)
      rw [hlt_last, hgt_last, Finset.prod_map, Finset.prod_empty, mul_one]
      rfl

/-- 4-line algebraic pretentious triangle inequality (zero square roots). -/
lemma pretentious_tri_ineq {u w₁ w₂ : ℂ} (hu : ‖u‖ ≤ 1) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) :
    1 - (w₁ * star w₂).re ≤ 2 * (1 - (u * star w₁).re) + 2 * (1 - (u * star w₂).re) := by
  have h1 : ‖w₁ - w₂‖ ^ 2 = 2 * (1 - (w₁ * star w₂).re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      hw₁, hw₂, one_pow]
    have hre : (w₁ * (starRingEnd ℂ) w₂).re = (w₁ * star w₂).re := rfl
    rw [hre]; ring
  have h2 : ‖w₁ - u‖ ^ 2 ≤ 2 * (1 - (u * star w₁).re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      hw₁, one_pow]
    have hsym : (w₁ * (starRingEnd ℂ) u).re = (u * star w₁).re := by
      have : star (u * star w₁) = w₁ * star u := by simp [mul_comm]
      rw [← Complex.conj_re (u * star w₁)]; exact (congrArg Complex.re this).symm
    rw [hsym]
    have husq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    linarith
  have h3 : ‖w₂ - u‖ ^ 2 ≤ 2 * (1 - (u * star w₂).re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      hw₂, one_pow]
    have hsym : (w₂ * (starRingEnd ℂ) u).re = (u * star w₂).re := by
      have : star (u * star w₂) = w₂ * star u := by simp [mul_comm]
      rw [← Complex.conj_re (u * star w₂)]; exact (congrArg Complex.re this).symm
    rw [hsym]
    have husq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    linarith
  have htri : ‖w₁ - w₂‖ ≤ ‖w₁ - u‖ + ‖w₂ - u‖ := by
    calc ‖w₁ - w₂‖ = ‖(w₁ - u) - (w₂ - u)‖ := by ring_nf
      _ ≤ ‖w₁ - u‖ + ‖w₂ - u‖ := norm_sub_le _ _
  have hsq : ‖w₁ - w₂‖ ^ 2 ≤ 2 * ‖w₁ - u‖ ^ 2 + 2 * ‖w₂ - u‖ ^ 2 := by
    have ha : 0 ≤ ‖w₁ - u‖ := norm_nonneg _
    have hb : 0 ≤ ‖w₂ - u‖ := norm_nonneg _
    have hc : 0 ≤ ‖w₁ - w₂‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖w₁ - u‖ - ‖w₂ - u‖)]
  linarith

/-! ### Section 5: Rankin Smooth-Tail Bounds -/

/-- General Euler-product upper bound for `P`-smooth numbers weighted by `n^(-σ)`. -/
lemma sum_smooth_rpow_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {σ : ℝ} (hσ : 0 < σ) (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ P), (n : ℝ) ^ (-σ) ≤
      ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  induction P using Finset.induction_on generalizing N with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)) ⊆
        {1} := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hpf⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hI).1
      rw [Finset.mem_singleton]
      by_contra hne1
      have hfac := Nat.minFac_prime hne1
      have hmem : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hfac, Nat.minFac_dvd n, by omega⟩
      exact Finset.notMem_empty _ (hpf _ hmem)
    calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)),
          (n : ℝ) ^ (-σ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), (n : ℝ) ^ (-σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | @insert q S hqS ih =>
    have hq_prime : q.Prime := hP q (Finset.mem_insert_self q S)
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hqS]
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.one_lt
    have hq_rpow_lt1 : (q : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq_gt1 hσ)
    have hq_rpow_nn : 0 ≤ (q : ℝ) ^ (-σ) := by positivity
    let A := (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ insert q S)
    let B := (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ S)
    -- Map each n ∈ A injectively to (e, m) ∈ range (N+1) ×ˢ B with n = q^e * m
    let φ : ℕ → ℕ × ℕ := fun n => (n.factorization q, n / q ^ (n.factorization q))
    have hφ_maps : ∀ n ∈ A, φ n ∈ (Finset.range (N + 1)) ×ˢ B := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hpf⟩
      rcases Finset.mem_Icc.mp hI with ⟨hn1, hnN⟩
      set e := n.factorization q
      have hqdvd : q ^ e ∣ n := Nat.ordProj_dvd n q
      set m := n / q ^ e
      have hmul : q ^ e * m = n := Nat.mul_div_cancel' hqdvd
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) (pow_pos hq_prime.pos e)
      have hmN : m ≤ N := (Nat.div_le_self n _).trans hnN
      have he_le : e ≤ N := by
        have h1 : e < 2 ^ e := Nat.lt_two_pow_self
        have h2 : 2 ^ e ≤ q ^ e := Nat.pow_le_pow_left hq_prime.two_le e
        have h3 : q ^ e ≤ n := Nat.le_of_dvd (by omega) hqdvd
        omega
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show (φ n).1 < N + 1 by dsimp only [φ]; omega),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmN⟩, fun p hp => ?_⟩⟩
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpm := Nat.dvd_of_mem_primeFactors hp
      have hpn : p ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr, hpm.trans (Nat.div_dvd_of_dvd hqdvd), by omega⟩
      have hmem_ins := hpf p hpn
      rcases Finset.mem_insert.mp hmem_ins with hpeq | hpS
      · exfalso
        rw [hpeq] at hpm
        have hq_not_dvd : ¬ q ∣ m := Nat.not_dvd_ordCompl hq_prime (by omega)
        exact hq_not_dvd hpm
      · exact hpS
    have hφ_inj : Set.InjOn φ (A : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have hmul1 : q ^ (n₁.factorization q) * (n₁ / q ^ (n₁.factorization q)) = n₁ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ q)
      have hmul2 : q ^ (n₂.factorization q) * (n₂ / q ^ (n₂.factorization q)) = n₂ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ q)
      have he := congrArg Prod.fst heq
      have hm := congrArg Prod.snd heq
      dsimp only [φ] at he hm
      rw [← hmul1, ← hmul2, hm, he]
    have hsum_le : ∑ n ∈ A, (n : ℝ) ^ (-σ) ≤
        ∑ pair ∈ (Finset.range (N + 1)) ×ˢ B, ((q : ℝ) ^ (-σ)) ^ pair.1 * (pair.2 : ℝ) ^ (-σ) := by
      calc ∑ n ∈ A, (n : ℝ) ^ (-σ)
          = ∑ n ∈ A, ((q : ℝ) ^ (-σ)) ^ (φ n).1 * ((φ n).2 : ℝ) ^ (-σ) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hmul : q ^ (n.factorization q) * (n / q ^ (n.factorization q)) = n :=
              Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
            have hmulR : (n : ℝ) = ((q : ℝ) ^ (n.factorization q)) * ((φ n).2 : ℝ) := by
              exact_mod_cast hmul.symm
            rw [hmulR, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity), mul_comm ((n.factorization q : ℕ) : ℝ) (-σ),
              Real.rpow_mul (by positivity), Real.rpow_natCast]
        _ = ∑ pair ∈ A.image φ, ((q : ℝ) ^ (-σ)) ^ pair.1 * (pair.2 : ℝ) ^ (-σ) :=
            (Finset.sum_image (f := fun pair : ℕ × ℕ => ((q : ℝ) ^ (-σ)) ^ pair.1 * (pair.2 : ℝ) ^ (-σ)) hφ_inj).symm
        _ ≤ ∑ pair ∈ (Finset.range (N + 1)) ×ˢ B, ((q : ℝ) ^ (-σ)) ^ pair.1 * (pair.2 : ℝ) ^ (-σ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro pair hp
            rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
            exact hφ_maps n hn
    have hsum_prod :
        ∑ pair ∈ (Finset.range (N + 1)) ×ˢ B, ((q : ℝ) ^ (-σ)) ^ pair.1 * (pair.2 : ℝ) ^ (-σ) =
          (∑ e ∈ Finset.range (N + 1), ((q : ℝ) ^ (-σ)) ^ e) * (∑ m ∈ B, (m : ℝ) ^ (-σ)) := by
      rw [Finset.sum_product]
      simpa using (Finset.sum_mul_sum (Finset.range (N + 1)) B
        (fun e => ((q : ℝ) ^ (-σ)) ^ e) (fun m => (m : ℝ) ^ (-σ))).symm
    rw [hsum_prod] at hsum_le
    have hgeom : ∑ e ∈ Finset.range (N + 1), ((q : ℝ) ^ (-σ)) ^ e ≤ (1 - (q : ℝ) ^ (-σ))⁻¹ := by
      rw [geom_sum_eq hq_rpow_lt1.ne]
      have hden_pos : 0 < 1 - (q : ℝ) ^ (-σ) := by linarith
      have hrew : (((q : ℝ) ^ (-σ)) ^ (N + 1) - 1) / ((q : ℝ) ^ (-σ) - 1) =
          (1 - ((q : ℝ) ^ (-σ)) ^ (N + 1)) / (1 - (q : ℝ) ^ (-σ)) := by
        rw [← neg_sub (1 : ℝ), ← neg_sub (1 : ℝ) ((q : ℝ) ^ (-σ)), neg_div_neg_eq]
      have hnum : 1 - ((q : ℝ) ^ (-σ)) ^ (N + 1) ≤ 1 := by
        have : 0 ≤ ((q : ℝ) ^ (-σ)) ^ (N + 1) := pow_nonneg hq_rpow_nn _
        linarith
      calc (((q : ℝ) ^ (-σ)) ^ (N + 1) - 1) / ((q : ℝ) ^ (-σ) - 1)
          = (1 - ((q : ℝ) ^ (-σ)) ^ (N + 1)) / (1 - (q : ℝ) ^ (-σ)) := hrew
        _ ≤ 1 / (1 - (q : ℝ) ^ (-σ)) := div_le_div_of_nonneg_right hnum hden_pos.le
        _ = (1 - (q : ℝ) ^ (-σ))⁻¹ := one_div _
    have hih := ih hS_prime N
    have hprod_nn : 0 ≤ ∏ p ∈ S, (1 - (p : ℝ) ^ (-σ))⁻¹ :=
      Finset.prod_nonneg fun p hp => by
        have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hS_prime p hp).one_lt
        have hlt : (p : ℝ) ^ (-σ) < 1 := by
          rw [Real.rpow_neg (by positivity)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 hσ)
        exact inv_nonneg.mpr (by linarith)
    exact hsum_le.trans (mul_le_mul hgeom hih (Finset.sum_nonneg fun _ _ => by positivity)
      (inv_nonneg.mpr (by linarith)))

/-- Rankin tail bound for `d`-smooth numbers exceeding `T` (`σ = 1/2`). -/
lemma sum_inv_divSmooth_tail_le {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 1 ≤ T) (N : ℕ) :
    ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => (∀ p ∈ a.primeFactors, p ∣ d) ∧ T < (a : ℝ)),
        (1 : ℝ) / (a : ℝ) ≤
      T ^ (-(1 / 2 : ℝ)) * (4 : ℝ) ^ d.primeFactors.card := by
  have hTpos : 0 < T := by linarith
  have hterm : ∀ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => (∀ p ∈ a.primeFactors, p ∣ d) ∧ T < (a : ℝ)),
      (1 : ℝ) / (a : ℝ) ≤ T ^ (-(1 / 2 : ℝ)) * (a : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro a ha
    have hf := Finset.mem_filter.mp ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hf.1).1
    have hta : T ^ (-(1 / 2 : ℝ)) ≥ (a : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hTpos.le, Real.rpow_neg ha_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hTpos _)
        (Real.rpow_le_rpow hTpos.le hf.2.2.le (by norm_num))
    calc (1 : ℝ) / (a : ℝ) = (a : ℝ) ^ (-(1 / 2 : ℝ)) * (a : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [one_div, ← Real.rpow_add ha_pos]; norm_num; exact (Real.rpow_neg_one (a : ℝ)).symm
      _ ≤ T ^ (-(1 / 2 : ℝ)) * (a : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hta (by positivity)
  have hsub : (Finset.Icc 1 N).filter (fun a : ℕ => (∀ p ∈ a.primeFactors, p ∣ d) ∧ T < (a : ℝ)) ⊆
      (Finset.Icc 1 N).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, p ∈ d.primeFactors) := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨hI, hpd, _⟩
    exact Finset.mem_filter.mpr ⟨hI, fun p hp =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd p hp, by omega⟩⟩
  calc ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => (∀ p ∈ a.primeFactors, p ∣ d) ∧ T < (a : ℝ)),
        (1 : ℝ) / (a : ℝ)
      ≤ ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => (∀ p ∈ a.primeFactors, p ∣ d) ∧ T < (a : ℝ)),
          T ^ (-(1 / 2 : ℝ)) * (a : ℝ) ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum hterm
    _ = T ^ (-(1 / 2 : ℝ)) *
          ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => (∀ p ∈ a.primeFactors, p ∣ d) ∧ T < (a : ℝ)),
            (a : ℝ) ^ (-(1 / 2 : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ T ^ (-(1 / 2 : ℝ)) *
          ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, p ∈ d.primeFactors),
            (a : ℝ) ^ (-(1 / 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
    _ ≤ T ^ (-(1 / 2 : ℝ)) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
        refine mul_le_mul_of_nonneg_left
          (sum_smooth_rpow_le d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
            (by norm_num : (0 : ℝ) < 1 / 2) N) (by positivity)
    _ ≤ T ^ (-(1 / 2 : ℝ)) * (4 : ℝ) ^ d.primeFactors.card := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hprod4 : (4 : ℝ) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (4 : ℝ) := by
          rw [Finset.prod_const]
        rw [hprod4]
        have hle_prod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
            ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ ∏ _p ∈ S, (4 : ℝ) := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert q s hqs ihs =>
            intro hS
            rw [Finset.prod_insert hqs, Finset.prod_insert hqs]
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
              exact_mod_cast (hS q (Finset.mem_insert_self q s)).two_le
            have hsq : (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
              rw [Real.rpow_neg (by linarith), inv_le_comm₀ (Real.rpow_pos_of_pos (by linarith) _)
                (by norm_num)]
              have h1 : (4 / 3 : ℝ) ^ 2 ≤ (q : ℝ) := by norm_num; linarith
              have h2 : (q : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (q : ℝ) := (Real.sqrt_eq_rpow (q : ℝ)).symm
              rw [h2, Real.le_sqrt (by norm_num) (by linarith)]
              norm_num at h1 ⊢; linarith
            have hden : (1 / 4 : ℝ) ≤ 1 - (q : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
            have hq_bd : (1 - (q : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 := by
              calc (1 - (q : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
                _ = 4 := by norm_num
            have hs_nn : 0 ≤ ∏ p ∈ s, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
              Finset.prod_nonneg fun p hp => by
                have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                  exact_mod_cast (hS p (Finset.mem_insert_of_mem hp)).two_le
                have hlt : (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
                  rw [Real.rpow_neg (by linarith)]
                  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
                exact inv_nonneg.mpr (by linarith)
            exact mul_le_mul hq_bd (ihs fun p hp => hS p (Finset.mem_insert_of_mem hp))
              hs_nn (by norm_num)
        exact hle_prod d.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

/-- Simple harmonic bound `∑_{k ∈ Icc 1 M} 1/k ≤ log M + 1`. -/
lemma sum_inv_Icc_le_log_add_one {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hsplit : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hih := ih (by omega)
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤
          Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hk2.ne' hk1.ne']
        have h1 : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = 1 / ((k + 2 : ℕ) : ℝ) := by
          push_cast; field_simp [hk2.ne']; ring
        rw [← h1]
        have hinv := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
        have hlog_inv : Real.log (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) =
            -Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div hk1.ne' hk2.ne', Real.log_div hk2.ne' hk1.ne']; ring
        linarith
      linarith

/-- Rankin tail bound for `B`-smooth numbers (`B ≥ 4`) exceeding `Z ≥ 1`:
`∑_{d ≤ N, P+(d) ≤ B, d > Z} 1/d ≤ 4 * exp(4) * B^4 * Z^(-1 / (2 log B))`. -/
lemma sum_inv_smooth_tail_le {B Z : ℝ} (hB : 4 ≤ B) (hZ : 1 ≤ Z) (N : ℕ) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => (∀ p ∈ d.primeFactors, (p : ℝ) ≤ B) ∧ Z < (d : ℝ)),
        (1 : ℝ) / (d : ℝ) ≤
      4 * Real.exp 4 * B ^ (4 : ℝ) * Z ^ (-(1 / (2 * Real.log B))) := by
  have hBpos : 0 < B := by linarith
  have hlogB_gt1 : 1 < Real.log B := by
    have : Real.exp 1 < B := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num)) hB
    exact (Real.lt_log_iff_exp_lt hBpos).mpr this
  have hlogB_pos : 0 < Real.log B := by linarith
  set σ : ℝ := 1 / (2 * Real.log B)
  have hσ_pos : 0 < σ := by positivity
  have hσ_le : σ ≤ 1 / 2 := by
    dsimp only [σ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1mσ_pos : 0 < 1 - σ := by linarith
  have hZpos : 0 < Z := by linarith
  let P : Finset ℕ := (Finset.Icc 2 ⌊B⌋₊).filter Nat.Prime
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hterm : ∀ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => (∀ p ∈ d.primeFactors, (p : ℝ) ≤ B) ∧ Z < (d : ℝ)),
      (1 : ℝ) / (d : ℝ) ≤ Z ^ (-σ) * (d : ℝ) ^ (-(1 - σ)) := by
    intro d hd
    have hf := Finset.mem_filter.mp hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hf.1).1
    have hzd : (d : ℝ) ^ (-σ) ≤ Z ^ (-σ) := by
      rw [Real.rpow_neg hd_pos.le, Real.rpow_neg hZpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hZpos _)
        (Real.rpow_le_rpow hZpos.le hf.2.2.le hσ_pos.le)
    calc (1 : ℝ) / (d : ℝ) = (d : ℝ) ^ (-σ) * (d : ℝ) ^ (-(1 - σ)) := by
          rw [one_div, ← Real.rpow_add hd_pos]; ring_nf; exact (Real.rpow_neg_one (d : ℝ)).symm
      _ ≤ Z ^ (-σ) * (d : ℝ) ^ (-(1 - σ)) := mul_le_mul_of_nonneg_right hzd (by positivity)
  have hsub : (Finset.Icc 1 N).filter (fun d : ℕ => (∀ p ∈ d.primeFactors, (p : ℝ) ≤ B) ∧ Z < (d : ℝ)) ⊆
      (Finset.Icc 1 N).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, p ∈ P) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hI, hle, _⟩
    refine Finset.mem_filter.mpr ⟨hI, fun p hp => ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor (hle p hp)⟩, hpr⟩
  -- Bound the Euler product over P: p = 2 contributes ≤ 4, odd p ≥ 3 contributes ≤ exp(4 / p)
  have heuler : ∏ p ∈ P, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ 4 * Real.exp 4 * B ^ (4 : ℝ) := by
    have h2_mem : 2 ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by norm_num; linarith)⟩,
        Nat.prime_two⟩
    rw [← Finset.mul_prod_erase P _ h2_mem]
    have h2_bd : (1 - (2 : ℝ) ^ (-(1 - σ)))⁻¹ ≤ 4 := by
      have h1mσ_ge : (1 / 2 : ℝ) ≤ 1 - σ := by linarith
      have hpow : (2 : ℝ) ^ (-(1 - σ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hsq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
        rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (Real.rpow_pos_of_pos (by norm_num) _)
          (by norm_num), ← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      have hden : (1 / 4 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(1 - σ)) := by linarith
      calc (1 - (2 : ℝ) ^ (-(1 - σ)))⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
        _ = 4 := by norm_num
    have hrest : ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ Real.exp 4 * B ^ (4 : ℝ) := by
      have hfactor : ∀ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ Real.exp (4 / (p : ℝ)) := by
        intro p hp
        have hpP := Finset.mem_of_mem_erase hp
        have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have hpr : p.Prime := (Finset.mem_filter.mp hpP).2
        have hp3 : 3 ≤ p := by have := hpr.two_le; omega
        have hp_leB : (p : ℝ) ≤ B :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2).trans
            (Nat.floor_le hBpos.le)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hpσ_le : (p : ℝ) ^ σ ≤ 2 := by
          have h1 : (p : ℝ) ^ σ ≤ B ^ σ := Real.rpow_le_rpow hp_pos.le hp_leB hσ_pos.le
          have h2 : B ^ σ = Real.exp (1 / 2) := by
            rw [Real.rpow_def_of_pos hBpos]; dsimp only [σ]
            congr 1; field_simp [hlogB_pos.ne']
          have h3 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have := Real.exp_one_lt_d9
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          linarith
        have htp : (p : ℝ) ^ (-(1 - σ)) ≤ 2 / (p : ℝ) := by
          have hrew : (p : ℝ) ^ (-(1 - σ)) = (p : ℝ) ^ σ / (p : ℝ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
            congr 1; ring
          rw [hrew]
          exact div_le_div_of_nonneg_right hpσ_le hp_pos.le
        have htp_le23 : (p : ℝ) ^ (-(1 - σ)) ≤ 2 / 3 := by
          have h3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          calc (p : ℝ) ^ (-(1 - σ)) ≤ 2 / (p : ℝ) := htp
            _ ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3R
        -- For 0 ≤ u ≤ 2/3, (1 - u)⁻¹ ≤ 1 + 3u ≤ exp(3u)? Even better: 1 - u ≥ exp(-2u) fails at 2/3,
        -- check u ≤ 2/3: 1/(1 - u) ≤ exp(2u) since (1 - u)*exp(2u) ≥ (1 - u)(1 + 2u + 2u^2) = 1 + u - 2u^3 ≥ 1!
        -- Wait: for u ≤ 2/3, 2u^3 ≤ (8/9)u < u, so (1 - u)(1 + 2u + 2u^2) = 1 + u(1 - 2u^2) ≥ 1 + u(1 - 8/9) > 1!
        set u := (p : ℝ) ^ (-(1 - σ))
        have hu_nn : 0 ≤ u := by positivity
        have h1mu_pos : 0 < 1 - u := by linarith
        have hexp_ge : 1 + 2 * u + 2 * u ^ 2 ≤ Real.exp (2 * u) := by
          have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * u) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h
          linarith
        have hprod_ge1 : 1 ≤ (1 - u) * Real.exp (2 * u) := by
          have hpoly : 1 ≤ (1 - u) * (1 + 2 * u + 2 * u ^ 2) := by
            have hu2 : 2 * u ^ 2 ≤ 8 / 9 := by nlinarith
            nlinarith
          exact hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge h1mu_pos.le)
        have hinv_le : (1 - u)⁻¹ ≤ Real.exp (2 * u) := by
          rw [inv_le_iff_one_le_mul₀' h1mu_pos]; exact hprod_ge1
        have h2u : 2 * u ≤ 4 / (p : ℝ) := by
          have : 2 * (2 / (p : ℝ)) = 4 / (p : ℝ) := by ring
          linarith
        exact hinv_le.trans (Real.exp_le_exp.mpr h2u)
      have hprod_exp : ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤
          ∏ p ∈ P.erase 2, Real.exp (4 / (p : ℝ)) := by
        have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p ∈ P.erase 2) →
            ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ ∏ p ∈ S, Real.exp (4 / (p : ℝ)) := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert q s hqs ihs =>
            intro hS
            rw [Finset.prod_insert hqs, Finset.prod_insert hqs]
            have hq_fac := hfactor q (hS q (Finset.mem_insert_self q s))
            have hs_nn : 0 ≤ ∏ p ∈ s, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ :=
              Finset.prod_nonneg fun p hp => by
                have hpr := (Finset.mem_filter.mp (Finset.mem_of_mem_erase
                  (hS p (Finset.mem_insert_of_mem hp)))).2
                have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
                have hlt : (p : ℝ) ^ (-(1 - σ)) < 1 := by
                  rw [Real.rpow_neg (by linarith)]
                  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow h1 h1mσ_pos)
                exact inv_nonneg.mpr (by linarith)
            exact mul_le_mul hq_fac (ihs fun p hp => hS p (Finset.mem_insert_of_mem hp))
              hs_nn (Real.exp_pos _).le
        exact hgen (P.erase 2) fun _ hp => hp
      calc ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹
          ≤ ∏ p ∈ P.erase 2, Real.exp (4 / (p : ℝ)) := hprod_exp
        _ = Real.exp (∑ p ∈ P.erase 2, 4 / (p : ℝ)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (4 * (Real.log B + 1)) := by
            refine Real.exp_le_exp.mpr ?_
            have hsub2 : P.erase 2 ⊆ Finset.Icc 1 ⌊B⌋₊ := fun p hp => by
              have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).1
              exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
            have hfl1 : 1 ≤ ⌊B⌋₊ := Nat.le_floor (by norm_num; linarith)
            calc ∑ p ∈ P.erase 2, 4 / (p : ℝ)
                = 4 * ∑ p ∈ P.erase 2, (1 : ℝ) / (p : ℝ) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              _ ≤ 4 * ∑ k ∈ Finset.Icc 1 ⌊B⌋₊, (1 : ℝ) / (k : ℝ) := by
                  refine mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by positivity)
                    (by norm_num)
              _ ≤ 4 * (Real.log (⌊B⌋₊ : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_add_one hfl1) (by norm_num)
              _ ≤ 4 * (Real.log B + 1) := by
                  have hfl_pos : (0 : ℝ) < (⌊B⌋₊ : ℝ) := by exact_mod_cast hfl1
                  have hlog_le := Real.log_le_log hfl_pos (Nat.floor_le hBpos.le)
                  linarith
        _ = Real.exp 4 * B ^ (4 : ℝ) := by
            rw [mul_add, mul_one, Real.exp_add, mul_comm, Real.rpow_def_of_pos hBpos, mul_comm (Real.log B) 4]
    have hrest_nn : 0 ≤ ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ :=
      Finset.prod_nonneg fun p hp => by
        have hpr := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
        have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
        have hlt : (p : ℝ) ^ (-(1 - σ)) < 1 := by
          rw [Real.rpow_neg (by linarith)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow h1 h1mσ_pos)
        exact inv_nonneg.mpr (by linarith)
    calc (1 - (2 : ℝ) ^ (-(1 - σ)))⁻¹ * ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹
        ≤ 4 * (Real.exp 4 * B ^ (4 : ℝ)) := mul_le_mul h2_bd hrest hrest_nn (by norm_num)
      _ = 4 * Real.exp 4 * B ^ (4 : ℝ) := by ring
  calc ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => (∀ p ∈ d.primeFactors, (p : ℝ) ≤ B) ∧ Z < (d : ℝ)),
        (1 : ℝ) / (d : ℝ)
      ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => (∀ p ∈ d.primeFactors, (p : ℝ) ≤ B) ∧ Z < (d : ℝ)),
          Z ^ (-σ) * (d : ℝ) ^ (-(1 - σ)) := Finset.sum_le_sum hterm
    _ = Z ^ (-σ) *
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => (∀ p ∈ d.primeFactors, (p : ℝ) ≤ B) ∧ Z < (d : ℝ)),
            (d : ℝ) ^ (-(1 - σ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ Z ^ (-σ) *
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, p ∈ P),
            (d : ℝ) ^ (-(1 - σ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
    _ ≤ Z ^ (-σ) * ∏ p ∈ P, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_smooth_rpow_le P hP_prime h1mσ_pos N) (by positivity)
    _ ≤ Z ^ (-σ) * (4 * Real.exp 4 * B ^ (4 : ℝ)) :=
        mul_le_mul_of_nonneg_left heuler (by positivity)
    _ = 4 * Real.exp 4 * B ^ (4 : ℝ) * Z ^ (-σ) := by ring

/-! ### Section 6: Finite Dirichlet Character Expansion of `e((r / q) * a)` -/

/-- Any Dirichlet character on a unit of `ZMod q` has norm `1`. -/
lemma norm_dirichletChar_unit_eq_one (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    ‖ψ (u : ZMod q)‖ = 1 := by
  have hm : 0 < orderOf u := orderOf_pos u
  have h1 : ψ (u : ZMod q) ^ orderOf u = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
  have hnorm : ‖ψ (u : ZMod q)‖ ^ orderOf u = 1 := by rw [← norm_pow, h1, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖ψ (u : ZMod q)‖ ^ orderOf u < 1 := pow_lt_one₀ (norm_nonneg _) hlt hm.ne'
    linarith
  · have : 1 < ‖ψ (u : ZMod q)‖ ^ orderOf u := one_lt_pow₀ hgt hm.ne'
    linarith

/-- Character expansion coefficient for `a ↦ eC4 ((r / q) * a)` on `(ZMod q)ˣ`. -/
def charExpandCoeff (q : ℕ) [NeZero q] (r : ℤ) (ψ : DirichletCharacter ℂ q) : ℂ :=
  ((q.totient : ℂ))⁻¹ *
    ∑ u : (ZMod q)ˣ, eC4 (((r : ℝ) / (q : ℝ)) * ((u : ZMod q).val : ℝ)) * star (ψ (u : ZMod q))

lemma norm_charExpandCoeff_le_one (q : ℕ) [NeZero q] (r : ℤ) (ψ : DirichletCharacter ℂ q) :
    ‖charExpandCoeff q r ψ‖ ≤ 1 := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold charExpandCoeff
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (q.totient : ℝ)⁻¹ *
        ‖∑ u : (ZMod q)ˣ, eC4 (((r : ℝ) / (q : ℝ)) * ((u : ZMod q).val : ℝ)) * star (ψ (u : ZMod q))‖
      ≤ (q.totient : ℝ)⁻¹ * ∑ u : (ZMod q)ˣ,
          ‖eC4 (((r : ℝ) / (q : ℝ)) * ((u : ZMod q).val : ℝ)) * star (ψ (u : ZMod q))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hφ_pos.le)
    _ ≤ (q.totient : ℝ)⁻¹ * ∑ _u : (ZMod q)ˣ, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (inv_nonneg.mpr hφ_pos.le)
        rw [norm_mul, norm_eC4, one_mul, norm_star, norm_dirichletChar_unit_eq_one q ψ u]
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ hφ_pos.ne']

/-- Dual orthogonality of Dirichlet characters on `(ZMod q)ˣ`:
`∑ ψ, star (ψ u) * ψ v = if u = v then φ(q) else 0`. -/
lemma sum_dirichletChar_orthog (q : ℕ) [NeZero q] (u v : (ZMod q)ˣ) :
    ∑ ψ : DirichletCharacter ℂ q, star (ψ (u : ZMod q)) * ψ (v : ZMod q) =
      if u = v then (q.totient : ℂ) else 0 := by
  have hstar : ∀ ψ : DirichletCharacter ℂ q,
      star (ψ (u : ZMod q)) = ψ ((u : ZMod q)⁻¹) := by
    intro ψ
    have hnorm : ‖ψ (u : ZMod q)‖ = 1 := norm_dirichletChar_unit_eq_one q ψ u
    have hs : star (ψ (u : ZMod q)) * ψ (u : ZMod q) = 1 := by
      rw [mul_comm]
      change ψ (u : ZMod q) * (starRingEnd ℂ) (ψ (u : ZMod q)) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    have hi : ψ ((u : ZMod q)⁻¹) * ψ (u : ZMod q) = 1 := by
      rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit u.isUnit (u : ZMod q)).mpr rfl, map_one]
    have hne : ψ (u : ZMod q) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    exact mul_right_cancel₀ hne (hs.trans hi.symm)
  simp_rw [hstar]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) u.isUnit (v : ZMod q)]
  simp only [Units.ext_iff]

/-- Expansion of `eC4 ((r / q) * a)` into Dirichlet characters mod `q` for `Nat.Coprime a q`. -/
lemma eC4_div_eq_sum_dirichletChar (q : ℕ) [NeZero q] (r : ℤ) {a : ℕ} (hcop : Nat.Coprime a q) :
    eC4 (((r : ℝ) / (q : ℝ)) * (a : ℝ)) =
      ∑ ψ : DirichletCharacter ℂ q, charExpandCoeff q r ψ * ψ (a : ZMod q) := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hφ_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  let v : (ZMod q)ˣ := ZMod.unitOfCoprime a hcop
  have hv_val : (v : ZMod q) = (a : ZMod q) := ZMod.coe_unitOfCoprime a hcop
  have hswap : ∑ ψ : DirichletCharacter ℂ q, charExpandCoeff q r ψ * ψ (a : ZMod q) =
      ((q.totient : ℂ))⁻¹ * ∑ u : (ZMod q)ˣ,
        eC4 (((r : ℝ) / (q : ℝ)) * ((u : ZMod q).val : ℝ)) *
          ∑ ψ : DirichletCharacter ℂ q, star (ψ (u : ZMod q)) * ψ (v : ZMod q) := by
    calc ∑ ψ : DirichletCharacter ℂ q, charExpandCoeff q r ψ * ψ (a : ZMod q)
        = ∑ ψ : DirichletCharacter ℂ q, ∑ u : (ZMod q)ˣ,
            ((q.totient : ℂ))⁻¹ *
              (eC4 (((r : ℝ) / (q : ℝ)) * ((u : ZMod q).val : ℝ)) *
                (star (ψ (u : ZMod q)) * ψ (v : ZMod q))) := by
          refine Finset.sum_congr rfl fun ψ _ => ?_
          unfold charExpandCoeff
          rw [← hv_val, mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ u : (ZMod q)ˣ, ∑ ψ : DirichletCharacter ℂ q,
            ((q.totient : ℂ))⁻¹ *
              (eC4 (((r : ℝ) / (q : ℝ)) * ((u : ZMod q).val : ℝ)) *
                (star (ψ (u : ZMod q)) * ψ (v : ZMod q))) := Finset.sum_comm
      _ = ((q.totient : ℂ))⁻¹ * ∑ u : (ZMod q)ˣ,
            eC4 (((r : ℝ) / (q : ℝ)) * ((u : ZMod q).val : ℝ)) *
              ∑ ψ : DirichletCharacter ℂ q, star (ψ (u : ZMod q)) * ψ (v : ZMod q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [hswap]
  simp_rw [sum_dirichletChar_orthog]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcancel :
      ((q.totient : ℂ))⁻¹ * (eC4 (((r : ℝ) / (q : ℝ)) * ((v : ZMod q).val : ℝ)) * (q.totient : ℂ)) =
        eC4 (((r : ℝ) / (q : ℝ)) * ((v : ZMod q).val : ℝ)) := by
    rw [mul_comm (eC4 _) ((q.totient : ℂ)), ← mul_assoc, inv_mul_cancel₀ hφ_ne, one_mul]
  rw [hcancel]
  -- Now eC4 ((r / q) * a) = eC4 ((r / q) * ((v : ZMod q).val)) since a ≡ v.val (mod q)
  have hmod : (v : ZMod q).val = a % q := by rw [hv_val, ZMod.val_natCast]
  rw [hmod]
  set kq : ℕ := a / q
  have hdiv : (a : ℝ) = ((a % q : ℕ) : ℝ) + (q : ℝ) * (kq : ℝ) := by
    have := Nat.mod_add_div a q
    exact_mod_cast this.symm
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have heq : ((r : ℝ) / (q : ℝ)) * (a : ℝ) =
      ((r : ℝ) / (q : ℝ)) * ((a % q : ℕ) : ℝ) + ((r * (kq : ℤ) : ℤ) : ℝ) := by
    rw [hdiv]; push_cast; field_simp [hqR]
  rw [heq, eC4_periodic_int]

end

end Conjectures.Goldbach.Ogp07.L4
