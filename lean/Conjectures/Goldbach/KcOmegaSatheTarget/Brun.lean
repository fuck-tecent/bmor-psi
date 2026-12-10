import Mathlib

/-!
# Brun's truncation for `R_z` (KOB, Type I of Proposition 11.8)

The first part is a verbatim copy (namespace changed) of
`Conjectures/Goldbach/KcShiftProp71WeightedCount/Main/TypeI/Brun.lean` (namespace
`KcShiftP71.TypeI`, kc-shift project), which is not on the main branch.

For a squarefree `g`, `|Σ_(e ∣ g, ω(e) ≤ R) μ(e) - 1_(g = 1)| ≤ #{e ∣ g : ω(e) = R + 1}`.
The second part specialises this to `R_z(v) = 1_((v, P(z)) = 1)`, `P(z) = ∏_(p ≤ z) p`.
-/

namespace KcSatheTarget

namespace Brun

open Finset

open Finset

/-- Sums over the divisors of a squarefree number as sums over the subsets of its prime
factors. -/
theorem sum_divisors_eq_sum_powerset {β : Type*} [AddCommMonoid β] {g : ℕ} (hg : Squarefree g)
    (F : ℕ → β) :
    ∑ e ∈ g.divisors, F e = ∑ s ∈ g.primeFactors.powerset, F (∏ p ∈ s, p) := by
  symm
  refine Finset.sum_nbij' (fun s => ∏ p ∈ s, p) (fun e => e.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have hs' : s ⊆ g.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hs)
    refine Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨?_, hg.ne_zero⟩)
    calc ∏ p ∈ s, p ∣ ∏ p ∈ g.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs'
      _ = g := Nat.prod_primeFactors_of_squarefree hg
  · intro e he
    have he' := Nat.mem_divisors.mp (Finset.mem_coe.mp he)
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Nat.primeFactors_mono he'.1 he'.2))
  · intro s hs
    have hs' : s ⊆ g.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hs)
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hs' hp)
  · intro e he
    have he' := Nat.mem_divisors.mp (Finset.mem_coe.mp he)
    exact Nat.prod_primeFactors_of_squarefree (hg.squarefree_of_dvd he'.1)
  · intro s hs
    rfl

theorem moebius_prod_of_subset {g : ℕ} {s : Finset ℕ} (hs : s ⊆ g.primeFactors) :
    (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℤ) = (-1) ^ s.card := by
  rw [ArithmeticFunction.IsMultiplicative.map_prod_of_subset_primeFactors
    ArithmeticFunction.isMultiplicative_moebius g s hs]
  rw [Finset.prod_congr rfl (fun p hp => ArithmeticFunction.moebius_apply_prime
    (Nat.prime_of_mem_primeFactors (hs hp)))]
  simp

theorem card_primeFactors_prod_of_subset {g : ℕ} {s : Finset ℕ} (hs : s ⊆ g.primeFactors) :
    (∏ p ∈ s, p).primeFactors.card = s.card := by
  rw [Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hs hp)]

/-- The truncated Moebius sum over the divisors of a squarefree `g`. -/
theorem truncated_moebius_sum {g : ℕ} (hg : Squarefree g) (R : ℕ) :
    ∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℤ) =
      ∑ k ∈ range (g.primeFactors.card + 1),
        ((g.primeFactors.card).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0) := by
  rw [Finset.sum_filter, sum_divisors_eq_sum_powerset hg]
  have h : ∀ s ∈ g.primeFactors.powerset,
      (if (∏ p ∈ s, p).primeFactors.card ≤ R then
        (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℤ) else 0) =
        (fun k : ℕ => if k ≤ R then ((-1 : ℤ)) ^ k else 0) s.card := by
    intro s hs
    have hs' := Finset.mem_powerset.mp hs
    simp only [card_primeFactors_prod_of_subset hs', moebius_prod_of_subset hs']
  rw [Finset.sum_congr rfl h]
  refine (Finset.sum_powerset_apply_card (fun k : ℕ => if k ≤ R then ((-1 : ℤ)) ^ k else 0)).trans ?_
  simp

/-- The number of divisors `e` of a squarefree `g` with `ω(e) = j` is `C(ω(g), j)`. -/
theorem card_divisors_omega_eq {g : ℕ} (hg : Squarefree g) (j : ℕ) :
    ((g.divisors.filter (fun e => e.primeFactors.card = j)).card : ℤ) =
      ((g.primeFactors.card).choose j : ℤ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, sum_divisors_eq_sum_powerset hg]
  have h : ∀ s ∈ g.primeFactors.powerset,
      (if (∏ p ∈ s, p).primeFactors.card = j then ((1 : ℕ) : ℤ) else 0) =
        (fun k : ℕ => if k = j then (1 : ℤ) else 0) s.card := by
    intro s hs
    have hs' := Finset.mem_powerset.mp hs
    simp only [card_primeFactors_prod_of_subset hs', Nat.cast_one]
  rw [Finset.sum_congr rfl h]
  refine (Finset.sum_powerset_apply_card (fun k : ℕ => if k = j then (1 : ℤ) else 0)).trans ?_
  simp only [nsmul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Truncated alternating sums of binomial coefficients. -/
theorem alt_choose_sum (m R : ℕ) :
    ∑ k ∈ range (m + 2), (((m + 1).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0)) =
      (-1) ^ R * (m.choose R : ℤ) := by
  have hsplit : ∑ k ∈ range (m + 2), (((m + 1).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0)) =
      ∑ k ∈ range (R + 1), ((-1) ^ k * ((m + 1).choose k : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (range (m + 2)) (fun k => k ≤ R)]
    have h2 : ∑ k ∈ (range (m + 2)).filter (fun k => ¬ k ≤ R),
        (((m + 1).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter] at hk
      simp [hk.2]
    rw [h2, add_zero]
    have h1 : ∑ k ∈ (range (m + 2)).filter (fun k => k ≤ R),
        (((m + 1).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0)) =
        ∑ k ∈ (range (m + 2)).filter (fun k => k ≤ R), ((-1) ^ k * ((m + 1).choose k : ℤ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_filter] at hk
      simp [hk.2, mul_comm]
    rw [h1]
    rw [← Finset.sum_filter_add_sum_filter_not (range (R + 1)) (fun k => k < m + 2)]
    have h3 : ∑ k ∈ (range (R + 1)).filter (fun k => ¬ k < m + 2),
        ((-1) ^ k * ((m + 1).choose k : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [h3, add_zero]
    apply Finset.sum_congr
    · ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro k _
      rfl
  rw [hsplit, Int.alternating_sum_range_choose_eq_choose]

/-- Brun's truncation (Bonferroni): for squarefree `g`,
`|Σ_(e ∣ g, ω(e) ≤ R) μ(e) - 1_(g = 1)| ≤ #{e ∣ g : ω(e) = R + 1}`. -/
theorem brun_truncation {g : ℕ} (hg : Squarefree g) (R : ℕ) :
    |(∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℝ)) - (if g = 1 then 1 else 0)| ≤
      ((g.divisors.filter (fun e => e.primeFactors.card = R + 1)).card : ℝ) := by
  have hcast : (∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R),
      (ArithmeticFunction.moebius e : ℝ)) =
      ((∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℤ) : ℤ) : ℝ) := by
    push_cast
    rfl
  have hcard : ((g.divisors.filter (fun e => e.primeFactors.card = R + 1)).card : ℝ) =
      (((g.divisors.filter (fun e => e.primeFactors.card = R + 1)).card : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, hcard, truncated_moebius_sum hg R, card_divisors_omega_eq hg (R + 1)]
  rcases Nat.eq_zero_or_pos g.primeFactors.card with h0 | hpos
  · have hg1 : g = 1 := by
      have := Finset.card_eq_zero.mp h0
      rcases Nat.primeFactors_eq_empty.mp this with h | h
      · exact absurd h hg.ne_zero
      · exact h
    subst hg1
    simp
  · obtain ⟨m, hm⟩ : ∃ m, g.primeFactors.card = m + 1 := ⟨g.primeFactors.card - 1, by omega⟩
    have hg1 : g ≠ 1 := by
      intro h
      subst h
      simp at hm
    rw [hm, alt_choose_sum m R, ite_eq_right_iff.mpr (fun h => absurd h hg1)]
    have hle : (m.choose R : ℤ) ≤ ((m + 1).choose (R + 1) : ℤ) := by
      rw [Nat.choose_succ_succ]
      push_cast
      have : (0 : ℤ) ≤ (m.choose (R + 1) : ℤ) := by positivity
      linarith
    push_cast
    rw [sub_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hle


/-! ## Specialisation to `R_z` -/

/-- `P(z) = ∏_(p ≤ z) p` -/
noncomputable def Pz (z : ℝ) : ℕ := ∏ p ∈ (range (Nat.floor z + 1)).filter Nat.Prime, p

theorem Pz_squarefree (z : ℝ) : Squarefree (Pz z) := by
  unfold Pz
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes hp' hq').2 hpq)
  · intro p hp
    exact (Finset.mem_filter.1 hp).2.prime.squarefree

theorem prime_dvd_Pz {z : ℝ} (hz : 0 ≤ z) {p : ℕ} (hp : p.Prime) : p ∣ Pz z ↔ (p:ℝ) ≤ z := by
  constructor
  · intro h
    unfold Pz at h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
    have hq' := Finset.mem_filter.1 hq
    have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hq'.2).1 hpq
    subst hpq'
    have : p ≤ Nat.floor z := by have := Finset.mem_range.1 hq'.1; omega
    exact (Nat.le_floor_iff hz).1 this
  · intro h
    apply Finset.dvd_prod_of_mem
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := Nat.le_floor h; omega), hp⟩

/-- `R_z(v) = 1_((v, P(z)) = 1)` for `v ≠ 0` -/
theorem rough_iff_gcd {z : ℝ} (hz : 0 ≤ z) {v : ℕ} (hv : v ≠ 0) :
    (∀ p ∈ v.primeFactors, z < (p:ℝ)) ↔ Nat.gcd v (Pz z) = 1 := by
  constructor
  · intro h
    by_contra hg
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    have hpv : p ∣ v := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpP : p ∣ Pz z := hpg.trans (Nat.gcd_dvd_right _ _)
    have h1 := h p (Nat.mem_primeFactors.2 ⟨hp, hpv, hv⟩)
    have h2 := (prime_dvd_Pz hz hp).1 hpP
    linarith
  · intro h p hp
    have hp' := Nat.mem_primeFactors.1 hp
    by_contra hle
    have hpP : p ∣ Pz z := (prime_dvd_Pz hz hp'.1).2 (not_lt.1 hle)
    have : p ∣ Nat.gcd v (Pz z) := Nat.dvd_gcd hp'.2.1 hpP
    rw [h] at this
    exact hp'.1.one_lt.ne' (Nat.dvd_one.1 this)

theorem divisors_gcd (v n : ℕ) (hn : n ≠ 0) :
    (Nat.gcd v n).divisors = n.divisors.filter (fun f => f ∣ v) := by
  ext f
  simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
  have : Nat.gcd v n ≠ 0 := (Nat.gcd_pos_of_pos_right v (Nat.pos_of_ne_zero hn)).ne'
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hn⟩, h1⟩
  · rintro ⟨⟨h2, -⟩, h1⟩; exact ⟨⟨h1, h2⟩, this⟩

/-- **Brun's truncation for `R_z`**: for `v ≠ 0`,
`|Σ_(f ∣ P(z), f ∣ v, ω(f) ≤ R) μ(f) - R_z(v)| ≤ Σ_(f ∣ P(z), ω(f) = R + 1) 1_(f ∣ v)`. -/
theorem brun_Rz {z : ℝ} (hz : 0 ≤ z) {v : ℕ} (hv : v ≠ 0) (R : ℕ) :
    |(∑ f ∈ (Pz z).divisors.filter (fun f => f ∣ v ∧ f.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius f : ℝ)) -
      (if ∀ p ∈ v.primeFactors, z < (p:ℝ) then (1:ℝ) else 0)| ≤
      ∑ f ∈ (Pz z).divisors.filter (fun f => f.primeFactors.card = R + 1),
        (if f ∣ v then (1:ℝ) else 0) := by
  have hP0 : Pz z ≠ 0 := (Pz_squarefree z).ne_zero
  have hg : Squarefree (Nat.gcd v (Pz z)) :=
    (Pz_squarefree z).squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  have h := brun_truncation hg R
  rw [divisors_gcd v (Pz z) hP0, Finset.filter_filter, Finset.filter_filter] at h
  have hind : (if ∀ p ∈ v.primeFactors, z < (p:ℝ) then (1:ℝ) else 0) =
      (if Nat.gcd v (Pz z) = 1 then 1 else 0) := by
    by_cases h1 : ∀ p ∈ v.primeFactors, z < (p:ℝ)
    · rw [if_pos h1, if_pos ((rough_iff_gcd hz hv).1 h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 ((rough_iff_gcd hz hv).2 h2))]
  rw [hind]
  have hR : ∑ f ∈ (Pz z).divisors.filter (fun f => f.primeFactors.card = R + 1),
      (if f ∣ v then (1:ℝ) else 0) =
      (((Pz z).divisors.filter (fun f => f ∣ v ∧ f.primeFactors.card = R + 1)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    exact Finset.filter_congr (fun f _ => and_comm)
  rw [hR]
  exact_mod_cast h

/-! ## Weighted Bonferroni inequalities (KOT) -/

/-- truncated alternating sum `Σ_(t ⊆ T, |t| ≤ R) (-1)^|t| ∏_(p ∈ t) g p` -/
noncomputable def Aw (g : ℕ → ℝ) (R : ℕ) (T : Finset ℕ) : ℝ :=
  ∑ t ∈ T.powerset, (if t.card ≤ R then (-1:ℝ) ^ t.card * ∏ p ∈ t, g p else 0)

/-- elementary symmetric sum `Σ_(t ⊆ T, |t| = n) ∏_(p ∈ t) g p` -/
noncomputable def Sw (g : ℕ → ℝ) (n : ℕ) (T : Finset ℕ) : ℝ :=
  ∑ t ∈ T.powerset, (if t.card = n then ∏ p ∈ t, g p else 0)

lemma Aw_zero (g : ℕ → ℝ) (T : Finset ℕ) : Aw g 0 T = 1 := by
  unfold Aw
  rw [Finset.sum_eq_single (∅ : Finset ℕ)]
  · simp
  · intro t _ ht
    rw [if_neg]
    intro h0
    exact ht (Finset.card_eq_zero.mp (Nat.le_zero.mp h0))
  · intro h; exact absurd (Finset.empty_mem_powerset T) h

lemma Sw_zero (g : ℕ → ℝ) (T : Finset ℕ) : Sw g 0 T = 1 := by
  unfold Sw
  rw [Finset.sum_eq_single (∅ : Finset ℕ)]
  · simp
  · intro t _ ht
    rw [if_neg]
    intro h0
    exact ht (Finset.card_eq_zero.mp h0)
  · intro h; exact absurd (Finset.empty_mem_powerset T) h

lemma Aw_empty (g : ℕ → ℝ) (R : ℕ) : Aw g R ∅ = 1 := by
  unfold Aw; simp

lemma Sw_empty (g : ℕ → ℝ) (n : ℕ) : Sw g (n + 1) ∅ = 0 := by
  unfold Sw; simp

lemma Aw_insert_zero (g : ℕ → ℝ) {a : ℕ} {T : Finset ℕ} (ha : a ∉ T) :
    Aw g 0 (insert a T) = Aw g 0 T := by
  rw [Aw_zero, Aw_zero]

lemma Aw_insert_succ (g : ℕ → ℝ) {a : ℕ} {T : Finset ℕ} (ha : a ∉ T) (R : ℕ) :
    Aw g (R + 1) (insert a T) = Aw g (R + 1) T - g a * Aw g R T := by
  unfold Aw
  rw [Finset.sum_powerset_insert ha, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
  rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat]
  by_cases hc : t.card ≤ R
  · rw [if_pos (by omega), if_pos hc, pow_succ]; ring
  · rw [if_neg (by omega), if_neg hc]; ring

lemma Sw_insert_succ (g : ℕ → ℝ) {a : ℕ} {T : Finset ℕ} (ha : a ∉ T) (n : ℕ) :
    Sw g (n + 1) (insert a T) = Sw g (n + 1) T + g a * Sw g n T := by
  unfold Sw
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
  rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat]
  by_cases hc : t.card = n
  · rw [if_pos (by omega), if_pos hc]
  · rw [if_neg (by omega), if_neg hc, mul_zero]

/-- weighted Bonferroni: `0 ≤ (-1)^R (A_R - ∏(1 - g)) ≤ σ_(R+1)` for `0 ≤ g ≤ 1` -/
theorem bonferroni_weighted (g : ℕ → ℝ) (T : Finset ℕ) (hg : ∀ p ∈ T, 0 ≤ g p ∧ g p ≤ 1) :
    (0 ≤ ∏ p ∈ T, (1 - g p) ∧ ∏ p ∈ T, (1 - g p) ≤ 1) ∧
    ∀ R : ℕ, 0 ≤ (-1:ℝ) ^ R * (Aw g R T - ∏ p ∈ T, (1 - g p)) ∧
      (-1:ℝ) ^ R * (Aw g R T - ∏ p ∈ T, (1 - g p)) ≤ Sw g (R + 1) T := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun R => ?_⟩
    rw [Aw_empty, Sw_empty, Finset.prod_empty, sub_self, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  | insert a T ha ih =>
    have hgT : ∀ p ∈ T, 0 ≤ g p ∧ g p ≤ 1 := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    obtain ⟨⟨hP0, hP1⟩, ihR⟩ := ih hgT
    obtain ⟨hg0, hg1⟩ := hg a (Finset.mem_insert_self a T)
    set P := ∏ p ∈ T, (1 - g p)
    rw [Finset.prod_insert ha]
    refine ⟨⟨mul_nonneg (by linarith) hP0, by nlinarith⟩, fun R => ?_⟩
    cases R with
    | zero =>
      rw [Aw_insert_zero g ha, Sw_insert_succ g ha 0, Sw_zero]
      obtain ⟨h1, h2⟩ := ihR 0
      rw [Aw_zero] at h1 h2 ⊢
      simp only [pow_zero, one_mul] at h1 h2 ⊢
      constructor <;> nlinarith
    | succ R =>
      rw [Aw_insert_succ g ha R, Sw_insert_succ g ha (R + 1)]
      obtain ⟨h1, h2⟩ := ihR (R + 1)
      obtain ⟨h3, h4⟩ := ihR R
      have heq : (-1:ℝ) ^ (R + 1) * (Aw g (R + 1) T - g a * Aw g R T - (1 - g a) * P) =
          (-1:ℝ) ^ (R + 1) * (Aw g (R + 1) T - P) + g a * ((-1:ℝ) ^ R * (Aw g R T - P)) := by
        rw [pow_succ]; ring
      rw [heq]
      constructor
      · exact add_nonneg h1 (mul_nonneg hg0 h3)
      · exact add_le_add h2 (mul_le_mul_of_nonneg_left h4 hg0)

theorem abs_bonferroni_weighted (g : ℕ → ℝ) (T : Finset ℕ) (hg : ∀ p ∈ T, 0 ≤ g p ∧ g p ≤ 1)
    (R : ℕ) : |Aw g R T - ∏ p ∈ T, (1 - g p)| ≤ Sw g (R + 1) T := by
  obtain ⟨h1, h2⟩ := (bonferroni_weighted g T hg).2 R
  have habs : |(-1:ℝ) ^ R * (Aw g R T - ∏ p ∈ T, (1 - g p))| =
      |Aw g R T - ∏ p ∈ T, (1 - g p)| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_nonneg h1]
  exact h2

/-- `Sw ≤ (Σ g)^n / n!` -/
theorem Sw_le_pow (g : ℕ → ℝ) (T : Finset ℕ) (hg : ∀ p ∈ T, 0 ≤ g p) (n : ℕ) :
    Sw g n T ≤ (∑ p ∈ T, g p) ^ n / (n.factorial : ℝ) := by
  induction T using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => rw [Sw_zero]; simp
    | succ n => rw [Sw_empty]; simp
  | insert a T ha ih =>
    have hgT : ∀ p ∈ T, 0 ≤ g p := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a T)
    rw [Finset.sum_insert ha]
    set x := ∑ p ∈ T, g p
    have hx : 0 ≤ x := Finset.sum_nonneg hgT
    cases n with
    | zero => rw [Sw_zero]; simp
    | succ n =>
      rw [Sw_insert_succ g ha n]
      have h1 := ih hgT (n + 1)
      have h2 := ih hgT n
      have hbin : ∀ k : ℕ, x ^ (k + 1) + ((k:ℝ) + 1) * g a * x ^ k ≤ (g a + x) ^ (k + 1) := by
        intro k
        induction k with
        | zero => simp; linarith
        | succ k ihk =>
          have hxk : 0 ≤ x ^ k := pow_nonneg hx k
          have hxk1 : 0 ≤ x ^ (k + 1) := pow_nonneg hx (k + 1)
          calc x ^ (k + 1 + 1) + (((k + 1 : ℕ) : ℝ) + 1) * g a * x ^ (k + 1)
              ≤ (g a + x) * (x ^ (k + 1) + ((k:ℝ) + 1) * g a * x ^ k) := by
                push_cast; ring_nf; nlinarith [mul_nonneg hga hxk, mul_nonneg (mul_nonneg hga hga) hxk]
            _ ≤ (g a + x) * (g a + x) ^ (k + 1) := mul_le_mul_of_nonneg_left ihk (by linarith)
            _ = (g a + x) ^ (k + 1 + 1) := by ring
      have hf : ((n + 1).factorial : ℝ) = ((n:ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfp : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hb := hbin n
      calc Sw g (n + 1) T + g a * Sw g n T
          ≤ x ^ (n + 1) / ((n + 1).factorial : ℝ) + g a * (x ^ n / (n.factorial : ℝ)) :=
            (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hga))
        _ = (x ^ (n + 1) + ((n:ℝ) + 1) * g a * x ^ n) / ((n + 1).factorial : ℝ) := by
            rw [hf]; field_simp
        _ ≤ (g a + x) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            apply div_le_div_of_nonneg_right hb; positivity

lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((Nat.totient (∏ p ∈ S, p) : ℕ) : ℝ) = ∏ p ∈ S, ((p:ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hSa : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hap : a.Prime := hS a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ S, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hap (hSa p hp)).mpr (fun h => ha (h ▸ hp))
    rw [Nat.totient_mul hcop, Nat.totient_prime hap]
    push_cast [Nat.cast_sub hap.one_le]
    rw [ih hSa]

lemma primeFactors_Pz (z : ℝ) :
    (Pz z).primeFactors = (range (Nat.floor z + 1)).filter Nat.Prime := by
  unfold Pz
  exact Nat.primeFactors_prod (fun p hp => (Finset.mem_filter.mp hp).2)

/-- **weighted Brun truncation for the sieve density** -/
theorem brun_density (z : ℝ) (R0 M : ℕ) :
    |(∑ f ∈ (Pz z).divisors.filter (fun f => Nat.Coprime f M ∧ f.primeFactors.card ≤ R0),
        (ArithmeticFunction.moebius f : ℝ) / (Nat.totient f : ℝ)) -
      ∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ M),
        (1 - 1 / ((p:ℝ) - 1))| ≤
      ∑ f ∈ (Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
        (1:ℝ) / (Nat.totient f : ℝ) := by
  set T0 := (Pz z).primeFactors with hT0
  set T := T0.filter (fun p => ¬ p ∣ M) with hT
  set g : ℕ → ℝ := fun p => 1 / ((p:ℝ) - 1) with hgdef
  have hprime : ∀ p ∈ T0, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hTT0 : T ⊆ T0 := Finset.filter_subset _ _
  have hg : ∀ p ∈ T, 0 ≤ g p ∧ g p ≤ 1 := by
    intro p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hprime p (hTT0 hp)).two_le
    refine ⟨by rw [hgdef]; dsimp only; apply div_nonneg <;> linarith, ?_⟩
    rw [hgdef]; dsimp only; rw [div_le_one (by linarith)]; linarith
  have hsq := Pz_squarefree z
  -- the prime product
  have hprod : (Finset.range (Nat.floor z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ M) = T := by
    rw [hT, hT0, primeFactors_Pz, Finset.filter_filter]
  rw [hprod]
  -- a function on subsets
  have hval : ∀ S ⊆ T0, (ArithmeticFunction.moebius (∏ p ∈ S, p) : ℝ) /
      (Nat.totient (∏ p ∈ S, p) : ℝ) = (-1:ℝ) ^ S.card * ∏ p ∈ S, g p := by
    intro S hS
    have hm := moebius_prod_of_subset hS
    have hφ := totient_prod_primes S (fun p hp => hprime p (hS hp))
    rw [show (ArithmeticFunction.moebius (∏ p ∈ S, p) : ℝ) =
      ((ArithmeticFunction.moebius (∏ p ∈ S, p) : ℤ) : ℝ) from rfl, hm, hφ]
    push_cast
    rw [hgdef]; dsimp only
    rw [Finset.prod_div_distrib, Finset.prod_const_one]; ring
  have hcop : ∀ S ⊆ T0, Nat.Coprime (∏ p ∈ S, p) M ↔ S ⊆ T := by
    intro S hS
    rw [Nat.coprime_prod_left_iff]
    constructor
    · intro h p hp
      rw [hT, Finset.mem_filter]
      exact ⟨hS hp, (Nat.Prime.coprime_iff_not_dvd (hprime p (hS hp))).mp (h p hp)⟩
    · intro h p hp
      exact (Nat.Prime.coprime_iff_not_dvd (hprime p (hS hp))).mpr
        (Finset.mem_filter.mp (h hp)).2
  -- left side as Aw
  have hL : (∑ f ∈ (Pz z).divisors.filter (fun f => Nat.Coprime f M ∧ f.primeFactors.card ≤ R0),
      (ArithmeticFunction.moebius f : ℝ) / (Nat.totient f : ℝ)) = Aw g R0 T := by
    rw [Finset.sum_filter, sum_divisors_eq_sum_powerset hsq, ← hT0]
    rw [← Finset.sum_subset (Finset.powerset_mono.mpr hTT0)]
    · unfold Aw
      apply Finset.sum_congr rfl
      intro S hS
      have hS' := Finset.mem_powerset.mp hS
      have hS0 : S ⊆ T0 := hS'.trans hTT0
      rw [card_primeFactors_prod_of_subset hS0, hval S hS0]
      by_cases hc : S.card ≤ R0
      · rw [if_pos hc, if_pos ⟨(hcop S hS0).mpr hS', hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    · intro S hS hST
      have hS' := Finset.mem_powerset.mp hS
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hST (Finset.mem_powerset.mpr ((hcop S hS').mp h1))
  have hR : (∑ f ∈ (Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
      (1:ℝ) / (Nat.totient f : ℝ)) = Sw g (R0 + 1) T0 := by
    rw [Finset.sum_filter, sum_divisors_eq_sum_powerset hsq, ← hT0, Sw]
    apply Finset.sum_congr rfl
    intro S hS
    have hS0 := Finset.mem_powerset.mp hS
    rw [card_primeFactors_prod_of_subset hS0]
    by_cases hc : S.card = R0 + 1
    · rw [if_pos hc, if_pos hc, totient_prod_primes S (fun p hp => hprime p (hS0 hp)), hgdef]
      dsimp only
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    · rw [if_neg hc, if_neg hc]
  have hmono : Sw g (R0 + 1) T ≤ Sw g (R0 + 1) T0 := by
    unfold Sw
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hTT0)
    intro S hS _
    split_ifs
    · apply Finset.prod_nonneg
      intro p hp
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hprime p (Finset.mem_powerset.mp hS hp)).two_le
      rw [hgdef]; dsimp only; apply div_nonneg <;> linarith
    · exact le_rfl
  rw [hL, hR]
  exact le_trans (abs_bonferroni_weighted g T hg R0) hmono


theorem sum_inv_totient_omega (z : ℝ) (n : ℕ) :
    (∑ f ∈ (Pz z).divisors.filter (fun f => f.primeFactors.card = n),
      (1:ℝ) / (Nat.totient f : ℝ)) = Sw (fun p => 1 / ((p:ℝ) - 1)) n (Pz z).primeFactors := by
  have hsq := Pz_squarefree z
  have hprime : ∀ p ∈ (Pz z).primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [Finset.sum_filter, sum_divisors_eq_sum_powerset hsq, Sw]
  apply Finset.sum_congr rfl
  intro S hS
  have hS0 := Finset.mem_powerset.mp hS
  rw [card_primeFactors_prod_of_subset hS0]
  by_cases hc : S.card = n
  · rw [if_pos hc, if_pos hc, totient_prod_primes S (fun p hp => hprime p (hS0 hp))]
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  · rw [if_neg hc, if_neg hc]

theorem le_pow_of_mem_divisors_Pz {z : ℝ} (hz : 1 ≤ z) {f : ℕ} (hf : f ∈ (Pz z).divisors) :
    (f:ℝ) ≤ z ^ f.primeFactors.card := by
  have hfd := (Nat.mem_divisors.mp hf).1
  have hsq : Squarefree f := (Pz_squarefree z).squarefree_of_dvd hfd
  have h1 : (f:ℝ) = ∏ p ∈ f.primeFactors, (p:ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    push_cast; rfl
  rw [h1, ← Finset.prod_const]
  gcongr with p hp
  have hp' := Nat.mem_primeFactors.mp hp
  exact (prime_dvd_Pz (by linarith) hp'.1).mp (hp'.2.1.trans hfd)

end Brun

end KcSatheTarget
