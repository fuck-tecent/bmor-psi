import Mathlib
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftEuler
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.MertensSmoothMertensB
import Main
import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift
import Conjectures.Goldbach.GrhProgressionError

-- Source: KcOmegaSatheShift.Brun by whyself.
section
namespace KcSatheShift

namespace Brun

open Finset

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

theorem prime_dvd_Pz {z : ℝ} (hz : 0 ≤ z) {p : ℕ} (hp : p.Prime) : p ∣ Pz z ↔ (p : ℝ) ≤ z := by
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

theorem rough_iff_gcd {z : ℝ} (hz : 0 ≤ z) {v : ℕ} (hv : v ≠ 0) :
    (∀ p ∈ v.primeFactors, z < (p : ℝ)) ↔ Nat.gcd v (Pz z) = 1 := by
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

theorem brun_Rz {z : ℝ} (hz : 0 ≤ z) {v : ℕ} (hv : v ≠ 0) (R : ℕ) :
    |(∑ f ∈ (Pz z).divisors.filter (fun f => f ∣ v ∧ f.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius f : ℝ)) -
      (if ∀ p ∈ v.primeFactors, z < (p : ℝ) then (1 : ℝ) else 0)| ≤
      ∑ f ∈ (Pz z).divisors.filter (fun f => f.primeFactors.card = R + 1),
        (if f ∣ v then (1 : ℝ) else 0) := by
  have hP0 : Pz z ≠ 0 := (Pz_squarefree z).ne_zero
  have hg : Squarefree (Nat.gcd v (Pz z)) :=
    (Pz_squarefree z).squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  have h := brun_truncation hg R
  rw [divisors_gcd v (Pz z) hP0, Finset.filter_filter, Finset.filter_filter] at h
  have hind : (if ∀ p ∈ v.primeFactors, z < (p : ℝ) then (1 : ℝ) else 0) =
      (if Nat.gcd v (Pz z) = 1 then 1 else 0) := by
    refine if_congr (rough_iff_gcd hz hv) rfl rfl
  rw [hind]
  have hR : ∑ f ∈ (Pz z).divisors.filter (fun f => f.primeFactors.card = R + 1),
      (if f ∣ v then (1 : ℝ) else 0) =
      (((Pz z).divisors.filter (fun f => f ∣ v ∧ f.primeFactors.card = R + 1)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    exact Finset.filter_congr (fun f _ => and_comm)
  rw [hR]
  exact_mod_cast h

noncomputable def Aw (g : ℕ → ℝ) (R : ℕ) (T : Finset ℕ) : ℝ :=
  ∑ t ∈ T.powerset, (if t.card ≤ R then (-1 : ℝ) ^ t.card * ∏ p ∈ t, g p else 0)

noncomputable def Sw (g : ℕ → ℝ) (n : ℕ) (T : Finset ℕ) : ℝ :=
  ∑ t ∈ T.powerset, (if t.card = n then ∏ p ∈ t, g p else 0)

lemma Aw_zero (g : ℕ → ℝ) (T : Finset ℕ) : Aw g 0 T = 1 := by
  unfold Aw
  rw [Finset.sum_eq_single (∅ : Finset ℕ)]
  · simp
  · intro t _ ht
    rw [ite_eq_right]
    intro h0
    exact (ht (Finset.card_eq_zero.mp (Nat.le_zero.mp h0))).elim
  · intro h; exact absurd (Finset.empty_mem_powerset T) h

lemma Sw_zero (g : ℕ → ℝ) (T : Finset ℕ) : Sw g 0 T = 1 := by
  unfold Sw
  rw [Finset.sum_eq_single (∅ : Finset ℕ)]
  · simp
  · intro t _ ht
    rw [ite_eq_right]
    intro h0
    exact (ht (Finset.card_eq_zero.mp h0)).elim
  · intro h; exact absurd (Finset.empty_mem_powerset T) h

lemma Aw_empty (g : ℕ → ℝ) (R : ℕ) : Aw g R ∅ = 1 := by
  unfold Aw; simp

lemma Sw_empty (g : ℕ → ℝ) (n : ℕ) : Sw g (n + 1) ∅ = 0 := by
  unfold Sw; simp

lemma Aw_insert_zero (g : ℕ → ℝ) {a : ℕ} {T : Finset ℕ} (_ha : a ∉ T) :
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
  · simp only [show t.card + 1 ≤ R + 1 by omega, hc, ite_true, pow_succ]; ring
  · simp only [show ¬ t.card + 1 ≤ R + 1 by omega, hc, ite_false]; ring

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
  · simp only [hc, ite_true]
  · simp only [show ¬ t.card + 1 = n + 1 by omega, hc, ite_false, mul_zero]

theorem bonferroni_weighted (g : ℕ → ℝ) (T : Finset ℕ) (hg : ∀ p ∈ T, 0 ≤ g p ∧ g p ≤ 1) :
    (0 ≤ ∏ p ∈ T, (1 - g p) ∧ ∏ p ∈ T, (1 - g p) ≤ 1) ∧
    ∀ R : ℕ, 0 ≤ (-1 : ℝ) ^ R * (Aw g R T - ∏ p ∈ T, (1 - g p)) ∧
      (-1 : ℝ) ^ R * (Aw g R T - ∏ p ∈ T, (1 - g p)) ≤ Sw g (R + 1) T := by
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
      have heq : (-1 : ℝ) ^ (R + 1) * (Aw g (R + 1) T - g a * Aw g R T - (1 - g a) * P) =
          (-1 : ℝ) ^ (R + 1) * (Aw g (R + 1) T - P) + g a * ((-1 : ℝ) ^ R * (Aw g R T - P)) := by
        rw [pow_succ]; ring
      rw [heq]
      constructor
      · exact add_nonneg h1 (mul_nonneg hg0 h3)
      · exact add_le_add h2 (mul_le_mul_of_nonneg_left h4 hg0)

theorem abs_bonferroni_weighted (g : ℕ → ℝ) (T : Finset ℕ) (hg : ∀ p ∈ T, 0 ≤ g p ∧ g p ≤ 1)
    (R : ℕ) : |Aw g R T - ∏ p ∈ T, (1 - g p)| ≤ Sw g (R + 1) T := by
  obtain ⟨h1, h2⟩ := (bonferroni_weighted g T hg).2 R
  have habs : |(-1 : ℝ) ^ R * (Aw g R T - ∏ p ∈ T, (1 - g p))| =
      |Aw g R T - ∏ p ∈ T, (1 - g p)| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_nonneg h1]
  exact h2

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
      have hbin : ∀ k : ℕ, x ^ (k + 1) + ((k : ℝ) + 1) * g a * x ^ k ≤ (g a + x) ^ (k + 1) := by
        intro k
        induction k with
        | zero => simp; linarith
        | succ k ihk =>
          have hxk : 0 ≤ x ^ k := pow_nonneg hx k
          have hxk1 : 0 ≤ x ^ (k + 1) := pow_nonneg hx (k + 1)
          calc x ^ (k + 1 + 1) + (((k + 1 : ℕ) : ℝ) + 1) * g a * x ^ (k + 1)
              ≤ (g a + x) * (x ^ (k + 1) + ((k : ℝ) + 1) * g a * x ^ k) := by
                push_cast; ring_nf; nlinarith [mul_nonneg hga hxk, mul_nonneg (mul_nonneg hga hga) hxk]
            _ ≤ (g a + x) * (g a + x) ^ (k + 1) := mul_le_mul_of_nonneg_left ihk (by linarith)
            _ = (g a + x) ^ (k + 1 + 1) := by ring
      have hf : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfp : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hb := hbin n
      calc Sw g (n + 1) T + g a * Sw g n T
          ≤ x ^ (n + 1) / ((n + 1).factorial : ℝ) + g a * (x ^ n / (n.factorial : ℝ)) :=
            (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hga))
        _ = (x ^ (n + 1) + ((n : ℝ) + 1) * g a * x ^ n) / ((n + 1).factorial : ℝ) := by
            rw [hf]; field_simp
        _ ≤ (g a + x) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            apply div_le_div_of_nonneg_right hb; positivity

lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((Nat.totient (∏ p ∈ S, p) : ℕ) : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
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

theorem brun_density (z : ℝ) (R0 M : ℕ) :
    |(∑ f ∈ (Pz z).divisors.filter (fun f => Nat.Coprime f M ∧ f.primeFactors.card ≤ R0),
        (ArithmeticFunction.moebius f : ℝ) / (Nat.totient f : ℝ)) -
      ∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ M),
        (1 - 1 / ((p : ℝ) - 1))| ≤
      ∑ f ∈ (Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
        (1 : ℝ) / (Nat.totient f : ℝ) := by
  set T0 := (Pz z).primeFactors with hT0
  set T := T0.filter (fun p => ¬ p ∣ M) with hT
  set g : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1) with hgdef
  have hprime : ∀ p ∈ T0, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hTT0 : T ⊆ T0 := Finset.filter_subset _ _
  have hg : ∀ p ∈ T, 0 ≤ g p ∧ g p ≤ 1 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p (hTT0 hp)).two_le
    refine ⟨by rw [hgdef]; dsimp only; apply div_nonneg <;> linarith, ?_⟩
    rw [hgdef]; dsimp only; rw [div_le_one (by linarith)]; linarith
  have hsq := Pz_squarefree z
  have hprod : (Finset.range (Nat.floor z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ M) = T := by
    rw [hT, hT0, primeFactors_Pz, Finset.filter_filter]
  rw [hprod]
  have hval : ∀ S ⊆ T0, (ArithmeticFunction.moebius (∏ p ∈ S, p) : ℝ) /
      (Nat.totient (∏ p ∈ S, p) : ℝ) = (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p := by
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
      have hcopS : Nat.Coprime (∏ p ∈ S, p) M := (hcop S hS0).mpr hS'
      exact if_congr ⟨fun h => h.2, fun h => ⟨hcopS, h⟩⟩ rfl rfl
    · intro S hS hST
      have hS' := Finset.mem_powerset.mp hS
      rw [ite_eq_right]
      rintro ⟨h1, -⟩
      exact (hST (Finset.mem_powerset.mpr ((hcop S hS').mp h1))).elim
  have hR : (∑ f ∈ (Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
      (1 : ℝ) / (Nat.totient f : ℝ)) = Sw g (R0 + 1) T0 := by
    rw [Finset.sum_filter, sum_divisors_eq_sum_powerset hsq, ← hT0, Sw]
    apply Finset.sum_congr rfl
    intro S hS
    have hS0 := Finset.mem_powerset.mp hS
    rw [card_primeFactors_prod_of_subset hS0]
    by_cases hc : S.card = R0 + 1
    · simp only [hc, ite_true, totient_prod_primes S (fun p hp => hprime p (hS0 hp)), hgdef]
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    · simp only [hc, ite_false]
  have hmono : Sw g (R0 + 1) T ≤ Sw g (R0 + 1) T0 := by
    unfold Sw
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hTT0)
    intro S hS _
    split_ifs
    · apply Finset.prod_nonneg
      intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p (Finset.mem_powerset.mp hS hp)).two_le
      rw [hgdef]; dsimp only; apply div_nonneg <;> linarith
    · exact le_rfl
  rw [hL, hR]
  exact le_trans (abs_bonferroni_weighted g T hg R0) hmono

theorem sum_inv_totient_omega (z : ℝ) (n : ℕ) :
    (∑ f ∈ (Pz z).divisors.filter (fun f => f.primeFactors.card = n),
      (1 : ℝ) / (Nat.totient f : ℝ)) = Sw (fun p => 1 / ((p : ℝ) - 1)) n (Pz z).primeFactors := by
  have hsq := Pz_squarefree z
  have hprime : ∀ p ∈ (Pz z).primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [Finset.sum_filter, sum_divisors_eq_sum_powerset hsq, Sw]
  apply Finset.sum_congr rfl
  intro S hS
  have hS0 := Finset.mem_powerset.mp hS
  rw [card_primeFactors_prod_of_subset hS0]
  by_cases hc : S.card = n
  · simp only [hc, ite_true, totient_prod_primes S (fun p hp => hprime p (hS0 hp))]
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  · simp only [hc, ite_false]

theorem le_pow_of_mem_divisors_Pz {z : ℝ} (hz : 1 ≤ z) {f : ℕ} (hf : f ∈ (Pz z).divisors) :
    (f : ℝ) ≤ z ^ f.primeFactors.card := by
  have hfd := (Nat.mem_divisors.mp hf).1
  have hsq : Squarefree f := (Pz_squarefree z).squarefree_of_dvd hfd
  have h1 : (f : ℝ) = ∏ p ∈ f.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    push_cast; rfl
  rw [h1, ← Finset.prod_const]
  gcongr with p hp
  have hp' := Nat.mem_primeFactors.mp hp
  exact (prime_dvd_Pz (by linarith) hp'.1).mp (hp'.2.1.trans hfd)

noncomputable def zcutZ (ζ : ℝ) (x : ℕ) : ℝ := Real.exp (Real.log (x : ℝ) ^ ζ)

noncomputable def R0of (C1 : ℝ) (x : ℕ) : ℕ := Nat.ceil (C1 * Real.log (Real.log (x : ℝ)))

theorem brun_tail (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (A : ℝ) (hA : 0 < A) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ f ∈ (Pz (zcutZ ζ N)).divisors.filter (fun f => f.primeFactors.card = R0of C1 N + 1),
          (1 : ℝ) / (Nat.totient f : ℝ)) ≤ Real.log (N : ℝ) ^ (-A) ∧
      (((Pz (zcutZ ζ N)).divisors.filter (fun f => f.primeFactors.card ≤ R0of C1 N + 1)).card : ℝ)
          ≤ (N : ℝ) ^ δ ∧
      ∀ f ∈ (Pz (zcutZ ζ N)).divisors.filter (fun f => f.primeFactors.card ≤ R0of C1 N + 1),
          (f : ℝ) ≤ (N : ℝ) ^ δ := by
  obtain ⟨K, hK⟩ := Mertens.sum_prime_div_eq_log_log
  set C1 : ℝ := A + 20 with hC1
  set ε : ℝ := (1 - ζ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set K' : ℝ := |K|
  set B0 : ℝ := (C1 / ε + 2) / δ
  set Lbig : ℝ := max 1 (max (Real.exp (K' / (1 - ζ))) (B0 ^ (1 / ε)))
  refine ⟨C1, by positivity, Nat.ceil (Real.exp Lbig), fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N :=
    lt_of_lt_of_le (Real.exp_pos Lbig) (le_trans (Nat.le_ceil _) (by exact_mod_cast hN))
  set L := Real.log (N : ℝ) with hLdef
  have hLbig : Lbig ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hNpos]
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLbig
  have hL0 : 0 < L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  set z := zcutZ ζ N with hzdef
  have hzL : Real.log z = L ^ ζ := by rw [hzdef, zcutZ, Real.log_exp]
  have hLz1 : 1 ≤ L ^ ζ := Real.one_le_rpow hL1 hζ0.le
  have hz : Real.exp 1 ≤ z := by rw [hzdef, zcutZ]; exact Real.exp_le_exp.mpr hLz1
  have hz2 : (2 : ℝ) ≤ z := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hz
  have hz1 : (1 : ℝ) ≤ z := by linarith
  set n := R0of C1 N + 1 with hn
  have hnlow : C1 * Real.log L ≤ (n : ℝ) := by
    rw [hn]; push_cast
    have := Nat.le_ceil (C1 * Real.log L); unfold R0of; rw [← hLdef]; linarith
  have hnup : (n : ℝ) ≤ C1 * Real.log L + 2 := by
    rw [hn]; push_cast; unfold R0of; rw [← hLdef]
    have := Nat.ceil_lt_add_one (show 0 ≤ C1 * Real.log L by positivity); linarith
  have hexp : (n : ℝ) * L ^ ζ ≤ δ * L := by
    have hlog : Real.log L ≤ L ^ ε / ε := Real.log_le_rpow_div hL0.le hε0
    have hLε1 : 1 ≤ L ^ ε := Real.one_le_rpow hL1 hε0.le
    have hB : B0 ≤ L ^ ε := by
      have h1 : B0 ^ (1 / ε) ≤ L :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLbig
      have hB0 : 0 ≤ B0 := by positivity
      calc B0 = (B0 ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul hB0, one_div_mul_cancel hε0.ne', Real.rpow_one]
        _ ≤ L ^ ε := Real.rpow_le_rpow (by positivity) h1 hε0.le
    have h1 : (n : ℝ) ≤ (C1 / ε + 2) * L ^ ε := by
      have : C1 * Real.log L ≤ C1 * (L ^ ε / ε) := mul_le_mul_of_nonneg_left hlog (by positivity)
      have h2 : C1 * (L ^ ε / ε) = C1 / ε * L ^ ε := by ring
      nlinarith
    have h3 : L ^ ε * L ^ ζ * L ^ ε = L := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, hε]; ring_nf; exact Real.rpow_one L
    have h4 : (C1 / ε + 2) ≤ δ * L ^ ε := by
      have : B0 * δ = C1 / ε + 2 := by
        show (C1 / ε + 2) / δ * δ = C1 / ε + 2
        field_simp
      nlinarith
    have hLz0 : 0 ≤ L ^ ζ := by positivity
    calc (n : ℝ) * L ^ ζ ≤ (C1 / ε + 2) * L ^ ε * L ^ ζ := mul_le_mul_of_nonneg_right h1 hLz0
      _ ≤ δ * L ^ ε * L ^ ε * L ^ ζ := by
          apply mul_le_mul_of_nonneg_right _ hLz0
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = δ * (L ^ ε * L ^ ζ * L ^ ε) := by ring
      _ = δ * L := by rw [h3]
  have hzn : z ^ n ≤ (N : ℝ) ^ δ := by
    rw [← Real.exp_log (show 0 < z by linarith), ← Real.exp_nat_mul, hzL,
      Real.rpow_def_of_pos hNpos]
    apply Real.exp_le_exp.mpr
    rw [← hLdef]; linarith
  have hmem : ∀ f ∈ (Pz z).divisors.filter (fun f => f.primeFactors.card ≤ n), (f : ℝ) ≤ (N : ℝ) ^ δ := by
    intro f hf
    rw [Finset.mem_filter] at hf
    calc (f : ℝ) ≤ z ^ f.primeFactors.card := le_pow_of_mem_divisors_Pz hz1 hf.1
      _ ≤ z ^ n := pow_le_pow_right₀ hz1 hf.2
      _ ≤ _ := hzn
  refine ⟨?_, ?_, hmem⟩
  · rw [sum_inv_totient_omega]
    set g : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    set T0 := (Pz z).primeFactors
    have hprime : ∀ p ∈ T0, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hg0 : ∀ p ∈ T0, 0 ≤ g p := by
      intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
      show 0 ≤ 1 / ((p : ℝ) - 1); apply div_nonneg <;> linarith
    have hSw := Sw_le_pow g T0 hg0 n
    set S := ∑ p ∈ T0, g p
    have hS0 : 0 ≤ S := Finset.sum_nonneg hg0
    have hT0 : T0 = (Finset.Ioc 0 (Nat.floor z)).filter Nat.Prime := by
      show (Pz z).primeFactors = _
      rw [primeFactors_Pz]
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2.pos, by omega⟩, h2⟩
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨by omega, h2⟩
    have hS2 : S ≤ 2 * ∑ p ∈ (Finset.Ioc 0 (Nat.floor z)).filter Nat.Prime, (1 : ℝ) / p := by
      rw [Finset.mul_sum, ← hT0]
      apply Finset.sum_le_sum
      intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
      show 1 / ((p : ℝ) - 1) ≤ 2 * (1 / (p : ℝ))
      rw [div_le_iff₀ (by linarith)]
      field_simp
      linarith
    have hM := hK z hz2
    have hll : Real.log (Real.log z) = ζ * Real.log L := by
      rw [hzL, Real.log_rpow hL0]
    have hK' : K' ≤ (1 - ζ) * Real.log L := by
      have h1 : Real.exp (K' / (1 - ζ)) ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLbig
      have h2 : K' / (1 - ζ) ≤ Real.log L := by
        rw [Real.le_log_iff_exp_le hL0]; exact h1
      rw [div_le_iff₀ (by linarith)] at h2; linarith
    have hKabs : K ≤ K' := le_abs_self K
    have hSL : S ≤ 2 * Real.log L := by
      have := (abs_le.mp hM).2
      rw [hll] at this
      nlinarith
    have hfact : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n :=
      Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
    have hn0 : (0 : ℝ) < n := by rw [hn]; positivity
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    have hratio : S * Real.exp 1 ≤ Real.exp (-1) * n := by
      have hem : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      have hEE : Real.exp 1 * Real.exp 1 ≤ 2.7182818286 * 2.7182818286 :=
        mul_le_mul he.le he.le he0.le (by norm_num)
      have h1 : 2 * (Real.exp 1 * Real.exp 1) ≤ C1 := by rw [hC1]; linarith
      have h2 : S * Real.exp 1 ≤ 2 * Real.log L * Real.exp 1 :=
        mul_le_mul_of_nonneg_right hSL he0.le
      have h3 : 2 * Real.log L * Real.exp 1 * Real.exp 1 ≤ C1 * Real.log L := by
        have := mul_le_mul_of_nonneg_right h1 hlogL0
        linarith
      have hEi : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
      calc S * Real.exp 1 ≤ 2 * Real.log L * Real.exp 1 := h2
        _ = Real.exp (-1) * (2 * Real.log L * Real.exp 1 * Real.exp 1) := by
            linear_combination (-(2 * Real.log L * Real.exp 1)) * hem
        _ ≤ Real.exp (-1) * (C1 * Real.log L) := mul_le_mul_of_nonneg_left h3 hEi
        _ ≤ Real.exp (-1) * n := mul_le_mul_of_nonneg_left hnlow hEi
    have hbase : S * Real.exp 1 / n ≤ Real.exp (-1) := by
      rw [div_le_iff₀ hn0]; linarith
    have hfac0 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    calc Sw g n T0 ≤ S ^ n / (n.factorial : ℝ) := hSw
      _ = (S / n) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
          rw [div_pow]; field_simp
      _ ≤ (S / n) ^ n * Real.exp n :=
          mul_le_mul_of_nonneg_left hfact (pow_nonneg (div_nonneg hS0 hn0.le) n)
      _ = (S * Real.exp 1 / n) ^ n := by
          rw [mul_div_right_comm, mul_pow, ← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp (-1) ^ n := pow_le_pow_left₀ (by positivity) hbase n
      _ = Real.exp (-(n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(C1 * Real.log L)) := Real.exp_le_exp.mpr (by linarith)
      _ = L ^ (-C1) := by
          rw [Real.rpow_def_of_pos hL0]; ring_nf
      _ ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hC1]; linarith)
  · have hsub : (Pz z).divisors.filter (fun f => f.primeFactors.card ≤ n) ⊆
        Finset.Icc 1 (Nat.floor ((N : ℝ) ^ δ)) := by
      intro f hf
      have h1 := hmem f hf
      rw [Finset.mem_filter, Nat.mem_divisors] at hf
      rw [Finset.mem_Icc]
      exact ⟨Nat.pos_of_ne_zero (fun h => by rw [h] at hf; exact hf.1.2 (by simpa using hf.1.1)),
        Nat.le_floor h1⟩
    calc (((Pz z).divisors.filter (fun f => f.primeFactors.card ≤ n)).card : ℝ)
        ≤ ((Finset.Icc 1 (Nat.floor ((N : ℝ) ^ δ))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (N : ℝ) ^ δ := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]
          exact Nat.floor_le (by positivity)

theorem brun_tail_zcut (A : ℝ) (hA : 0 < A) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ f ∈ (Pz (zcut N)).divisors.filter (fun f => f.primeFactors.card = R0of C1 N + 1),
          (1 : ℝ) / (Nat.totient f : ℝ)) ≤ Real.log (N : ℝ) ^ (-A) ∧
      (((Pz (zcut N)).divisors.filter (fun f => f.primeFactors.card ≤ R0of C1 N + 1)).card : ℝ)
          ≤ (N : ℝ) ^ δ ∧
      ∀ f ∈ (Pz (zcut N)).divisors.filter (fun f => f.primeFactors.card ≤ R0of C1 N + 1),
          (f : ℝ) ≤ (N : ℝ) ^ δ :=
  brun_tail ((3 : ℝ) / 10) (by norm_num) (by norm_num) A hA δ hδ

end Brun

end KcSatheShift

end

-- Source: KcOmegaSatheShift.Prop118TIMainA by whyself.
section
namespace KcSatheShift
namespace TIM

noncomputable section

open Finset Filter
open scoped BigOperators Classical

def coP (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ∉ P

def indF (P : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ Nat.factoredNumbers P then 1 else 0, by
    have : (0:ℕ) ∉ Nat.factoredNumbers P := fun h => Nat.ne_zero_of_mem_factoredNumbers h rfl
    simp [this]⟩

def indC (P : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ coP P n then 1 else 0, by simp⟩

lemma indF_apply (P : Finset ℕ) (n : ℕ) :
    indF P n = if n ∈ Nat.factoredNumbers P then 1 else 0 := rfl

lemma indC_apply (P : Finset ℕ) (n : ℕ) : indC P n = if n ≠ 0 ∧ coP P n then 1 else 0 := rfl

lemma indF_mult (P : Finset ℕ) : (indF P).IsMultiplicative := by
  refine ⟨by simp [indF_apply, Nat.mem_factoredNumbers_iff_primeFactors_subset], ?_⟩
  intro m n _
  simp only [indF_apply]
  by_cases hm : m = 0
  · subst hm; have : (0:ℕ) ∉ Nat.factoredNumbers P := fun h => Nat.ne_zero_of_mem_factoredNumbers h rfl
    simp [this]
  by_cases hn : n = 0
  · subst hn; have : (0:ℕ) ∉ Nat.factoredNumbers P := fun h => Nat.ne_zero_of_mem_factoredNumbers h rfl
    simp [this]
  have key : m * n ∈ Nat.factoredNumbers P ↔ m ∈ Nat.factoredNumbers P ∧ n ∈ Nat.factoredNumbers P := by
    simp only [Nat.mem_factoredNumbers_iff_primeFactors_subset, Nat.primeFactors_mul hm hn,
      Finset.union_subset_iff]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨⟨hm, h1⟩, ⟨hn, h2⟩⟩
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨mul_ne_zero hm hn, h1, h2⟩
  by_cases h1 : m ∈ Nat.factoredNumbers P <;> by_cases h2 : n ∈ Nat.factoredNumbers P <;>
    simp [key, h1, h2]

lemma indC_mult (P : Finset ℕ) : (indC P).IsMultiplicative := by
  refine ⟨by simp [indC_apply, coP], ?_⟩
  intro m n _
  simp only [indC_apply]
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  have key : coP P (m * n) ↔ coP P m ∧ coP P n := by
    simp only [coP, Nat.primeFactors_mul hm hn, Finset.mem_union]
    constructor
    · intro h; exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
    · rintro ⟨h1, h2⟩ p (hp | hp); exacts [h1 p hp, h2 p hp]
  by_cases h1 : coP P m <;> by_cases h2 : coP P n <;> simp [key, h1, h2, hm, hn]

lemma mu_pow_succ_succ {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) (p ^ (i + 2))) = 0 := by
  rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
  simp

lemma conv_eq (P : Finset ℕ) : ((ArithmeticFunction.moebius : ArithmeticFunction ℝ).pmul (indC P)) =
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * indF P := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (ArithmeticFunction.isMultiplicative_moebius.intCast.pmul (indC_mult P)) _
    (ArithmeticFunction.isMultiplicative_moebius.intCast.mul (indF_mult P))]
  intro p k hp
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x *
      indF P y), Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hp0 : p ≠ 0 := hp.ne_zero
  rcases k with _ | j
  · simp [indC_apply, indF_apply, coP, Nat.mem_factoredNumbers_iff_primeFactors_subset]
  · rw [sum_range_succ', sum_range_succ']
    rw [sum_eq_zero (fun i _ => by rw [mu_pow_succ_succ hp i, zero_mul])]
    have hd0 : p ^ (j + 1) / p ^ 0 = p ^ (j + 1) := by simp
    have hd1 : p ^ (j + 1) / p ^ (0 + 1) = p ^ j := by
      rw [zero_add, pow_one, pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [hd0, hd1]
    have hpj : ∀ i, (p ^ i ∈ Nat.factoredNumbers P ↔ i = 0 ∨ p ∈ P) := by
      intro i
      rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
      rcases i with _ | i
      · simp
      · rw [Nat.primeFactors_prime_pow (by omega) hp]
        simp [hp0]
    have hC : coP P (p ^ (j + 1)) ↔ p ∉ P := by
      rw [coP, Nat.primeFactors_prime_pow (by omega) hp]; simp
    simp only [indF_apply, indC_apply, hpj, hC, pow_zero, ArithmeticFunction.intCoe_apply]
    simp only [zero_add, pow_one, ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime_pow hp
        (show j + 1 ≠ 0 by omega)]
    by_cases hP : p ∈ P
    · simp [hP]
    · rcases j with _ | j <;> simp [hP, hp0]

lemma mu_coP_eq (P : Finset ℕ) (n : ℕ) (hn : n ≠ 0) :
    (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) =
      ∑ b ∈ n.divisors, (if b ∈ Nat.factoredNumbers P then (ArithmeticFunction.moebius (n / b) : ℝ)
        else 0) := by
  have h := congrArg (fun F : ArithmeticFunction ℝ => F n) (conv_eq P)
  simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.mul_apply, indC_apply,
    ArithmeticFunction.intCoe_apply] at h
  rw [Nat.sum_divisorsAntidiagonal' (fun x y => ((ArithmeticFunction.moebius x : ℤ) : ℝ) * indF P y)] at h
  simp only [indF_apply, mul_ite, mul_one, mul_zero] at h
  rw [← h]
  by_cases hc : coP P n <;> simp [hc, hn]

lemma sum_divisors_swap (F : ℕ → ℕ → ℝ) (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, ∑ b ∈ n.divisors, F b (n / b) =
      ∑ b ∈ Icc 1 Y, ∑ a ∈ Icc 1 (Y / b), F b a := by
  rw [sum_comm' (t' := Icc 1 Y) (s' := fun b => (Icc 1 Y).filter (fun n => b ∣ n))]
  · refine sum_congr rfl fun b hb => ?_
    rw [mem_Icc] at hb
    apply sum_nbij' (fun n => n / b) (fun a => a * b)
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn ⊢
      obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hn
      rw [Nat.mul_div_cancel_left _ (by omega)]
      constructor
      · rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at h1
        · exact h
      · exact Nat.le_div_iff_mul_le (by omega) |>.2 (by rw [Nat.mul_comm]; exact h2)
    · intro a ha
      simp only [mem_filter, mem_Icc] at ha ⊢
      refine ⟨⟨Nat.mul_pos (by omega) (by omega) |> Nat.succ_le_of_lt, ?_⟩, Dvd.intro_left a rfl⟩
      exact (Nat.le_div_iff_mul_le (by omega)).1 ha.2
    · intro n hn
      simp only [mem_filter] at hn
      exact Nat.div_mul_cancel hn.2
    · intro a _
      exact Nat.mul_div_cancel a (by omega)
    · intro n _; rfl
  · intro n b
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, hd, _⟩
      have := Nat.le_of_dvd (by omega) hd
      exact ⟨⟨⟨h1, h2⟩, hd⟩, Nat.pos_of_dvd_of_pos hd (by omega), by omega⟩
    · rintro ⟨⟨⟨h1, h2⟩, hd⟩, hb1, hb2⟩
      exact ⟨⟨h1, h2⟩, hd, by omega⟩

def PiP (P : Finset ℕ) (τ : ℝ) : ℝ := ∏ p ∈ P with Nat.Prime p, (1 - (p:ℝ) ^ (-τ))⁻¹

def facW (P : Finset ℕ) (τ : ℝ) (n : ℕ) : ℝ :=
  if n ∈ Nat.factoredNumbers P then (n:ℝ) ^ (-τ) else 0

lemma facW_nonneg (P : Finset ℕ) (τ : ℝ) (n : ℕ) : 0 ≤ facW P τ n := by
  unfold facW; split_ifs <;> positivity

lemma hasSum_facW (P : Finset ℕ) (τ : ℝ) (hτ : 0 < τ) : HasSum (facW P τ) (PiP P τ) := by
  set f : ℕ → ℝ := fun n => (n:ℝ) ^ (-τ) with hf
  have h1 : f 1 = 1 := by simp [hf]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n _
    simp only [hf, Nat.cast_mul]
    exact Real.mul_rpow (by positivity) (by positivity)
  have hp : ∀ {p : ℕ}, p.Prime → Summable (fun n => ‖f (p ^ n)‖) := by
    intro p hp
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have e : (fun n => ‖f (p ^ n)‖) = fun n => ((p:ℝ) ^ (-τ)) ^ n := by
      funext n
      simp only [hf, Nat.cast_pow]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
    rw [e]
    apply summable_geometric_of_lt_one (by positivity)
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  obtain ⟨_, hs⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum h1 hmul hp P
  have hv : ∀ p ∈ P.filter Nat.Prime, ∑' n : ℕ, f (p ^ n) = (1 - (p:ℝ) ^ (-τ))⁻¹ := by
    intro p hpP
    have hp := (mem_filter.mp hpP).2
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have e : (fun n => f (p ^ n)) = fun n => ((p:ℝ) ^ (-τ)) ^ n := by
      funext n
      simp only [hf, Nat.cast_pow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_comm]
    rw [e, tsum_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))]
  rw [prod_congr rfl hv] at hs
  have hs' := (hasSum_subtype_iff_indicator (s := Nat.factoredNumbers P) (f := f)).mp hs
  have e2 : (Nat.factoredNumbers P).indicator f = facW P τ := by
    funext n; simp only [Set.indicator_apply, facW, hf]
  rw [e2] at hs'
  exact hs'

lemma sum_facW_le (P : Finset ℕ) (τ : ℝ) (hτ : 0 < τ) (s : Finset ℕ) :
    ∑ n ∈ s, facW P τ n ≤ PiP P τ :=
  sum_le_hasSum s (fun n _ => facW_nonneg P τ n) (hasSum_facW P τ hτ)

lemma PiP_nonneg (P : Finset ℕ) (τ : ℝ) (hτ : 0 < τ) : 0 ≤ PiP P τ :=
  (hasSum_facW P τ hτ).nonneg (facW_nonneg P τ)

lemma facW_one_eq (P : Finset ℕ) (n : ℕ) :
    facW P 1 n = if n ∈ Nat.factoredNumbers P then 1 / (n:ℝ) else 0 := by
  unfold facW; split_ifs
  · rw [Real.rpow_neg_one, one_div]
  · rfl

lemma rankin_term (P : Finset ℕ) (σ Y : ℝ) (hσ : 0 < σ) (hY : 0 < Y) (n : ℕ) (hn : Y < n) :
    facW P 1 n ≤ Y ^ (-σ) * facW P (1 - σ) n := by
  unfold facW
  split_ifs
  · have hn0 : (0:ℝ) < n := lt_trans hY hn
    have h1 : (n:ℝ) ^ (-(1:ℝ)) = (n:ℝ) ^ (-σ) * (n:ℝ) ^ (-(1 - σ)) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [h1]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos hY hn.le (by linarith)
  · simp

lemma rankin_sum (P : Finset ℕ) (σ Y : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (hY : 0 < Y) (s : Finset ℕ) :
    ∑ n ∈ s.filter (fun n : ℕ => Y < (n:ℝ)), facW P 1 n ≤ Y ^ (-σ) * PiP P (1 - σ) := by
  calc ∑ n ∈ s.filter (fun n : ℕ => Y < (n:ℝ)), facW P 1 n
      ≤ ∑ n ∈ s.filter (fun n : ℕ => Y < (n:ℝ)), Y ^ (-σ) * facW P (1 - σ) n :=
        sum_le_sum fun n hn => rankin_term P σ Y hσ hY n (mem_filter.mp hn).2
    _ = Y ^ (-σ) * ∑ n ∈ s.filter (fun n : ℕ => Y < (n:ℝ)), facW P (1 - σ) n := by rw [mul_sum]
    _ ≤ Y ^ (-σ) * PiP P (1 - σ) :=
        mul_le_mul_of_nonneg_left (sum_facW_le P (1 - σ) (by linarith) _) (by positivity)

lemma rankin_tail (P : Finset ℕ) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (Y : ℕ) (hY : 1 ≤ Y) :
    0 ≤ PiP P 1 - ∑ n ∈ Icc 1 Y, facW P 1 n ∧
    PiP P 1 - ∑ n ∈ Icc 1 Y, facW P 1 n ≤ (Y:ℝ) ^ (-σ) * PiP P (1 - σ) := by
  have hE := hasSum_facW P 1 one_pos
  have hfin : HasSum (fun n => if n ∈ Icc 1 Y then facW P 1 n else 0)
      (∑ n ∈ Icc 1 Y, facW P 1 n) := by
    have : HasSum (fun n : ℕ => if n ∈ Icc 1 Y then facW P 1 n else 0)
        (∑ n ∈ Icc 1 Y, if n ∈ Icc 1 Y then facW P 1 n else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hn])
    rw [sum_congr rfl (fun n hn => (if_pos hn : (if n ∈ Icc 1 Y then facW P 1 n else 0) = facW P 1 n))] at this
    exact this
  have hg := hE.sub hfin
  set g : ℕ → ℝ := fun n => facW P 1 n - if n ∈ Icc 1 Y then facW P 1 n else 0 with hgdef
  have hg0 : ∀ n, 0 ≤ g n := by
    intro n; simp only [hgdef]; split_ifs
    · simp
    · simp only [sub_zero]; exact facW_nonneg P 1 n
  have hYpos : (0:ℝ) < Y := by exact_mod_cast hY
  have hgle : ∀ n, g n ≤ (Y:ℝ) ^ (-σ) * facW P (1 - σ) n := by
    intro n; simp only [hgdef]; split_ifs with hn
    · simp only [sub_self]; exact mul_nonneg (by positivity) (facW_nonneg P _ n)
    · simp only [sub_zero]
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; unfold facW
        have : (0:ℕ) ∉ Nat.factoredNumbers P := fun h => Nat.ne_zero_of_mem_factoredNumbers h rfl
        simp [this]
      · have hYn : (Y:ℝ) < n := by
          have : Y < n := by
            by_contra hc; exact hn (mem_Icc.mpr ⟨hpos, by omega⟩)
          exact_mod_cast this
        exact rankin_term P σ Y hσ hYpos n hYn
  have hR := (hasSum_facW P (1 - σ) (by linarith)).mul_left ((Y:ℝ) ^ (-σ))
  exact ⟨hg.nonneg hg0, hasSum_le hgle hg hR⟩

lemma mu_sum_bound : ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
    |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ K * (X:ℝ) ^ ((7:ℝ)/8) := by
  obtain ⟨C, hC, h⟩ := GoldbachQuasiRh.q9r (Θ := (1/2:ℝ)) (eps := 1/8) (by norm_num) (by norm_num)
    GoldbachSubexp.grh_half (by norm_num)
  refine ⟨C * 2, by positivity, fun X hX => ?_⟩
  have h1 := h 1 1 X hX (1 : DirichletCharacter ℂ 1) 0
  have hq : GoldbachQuasiRh.q0a (1/2:ℝ) = 3/4 := by unfold GoldbachQuasiRh.q0a; norm_num
  rw [hq] at h1
  have hsum : (∑ n ∈ Icc 1 X, ((1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
      (if n.Coprime 1 then (1:ℂ) else 0)) * ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
      (n:ℂ) ^ (((0:ℝ):ℂ) * Complex.I)) =
      ((∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ) : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun n hn => ?_
    have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
    simp [MulChar.one_apply hu]
  rw [hsum, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 : ((1:ℕ):ℝ) * ((1:ℕ):ℝ) * (2 + |(0:ℝ)|) = 2 := by norm_num
  rw [h2] at h1
  have h3 : (2:ℝ) ^ ((1:ℝ)/8) ≤ 2 := by
    calc (2:ℝ) ^ ((1:ℝ)/8) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : (3:ℝ)/4 + 1/8 = 7/8 := by norm_num
  rw [h4] at h1
  have hX0 : 0 ≤ (X:ℝ) ^ ((7:ℝ)/8) := by positivity
  calc _ ≤ _ := h1
    _ ≤ C * 2 * (X:ℝ) ^ ((7:ℝ)/8) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left h3 (by linarith)

lemma sum_mul_div_eq (a : ℕ → ℝ) (X : ℕ) :
    ∑ n ∈ Icc 1 X, a n * ((X / n : ℕ) : ℝ) = ∑ j ∈ Icc 1 X, ∑ d ∈ j.divisors, a d := by
  have hI : Icc 1 X = Ioc 0 X := rfl
  have h1 : ∀ n, ((X / n : ℕ) : ℝ) = ∑ j ∈ (Ioc 0 X).filter (fun j => n ∣ j), (1:ℝ) := by
    intro n
    rw [sum_const, nsmul_eq_mul, mul_one, Nat.Ioc_filter_dvd_card_eq_div]
  simp_rw [h1, mul_sum, mul_one, hI]
  rw [sum_comm' (t' := Ioc 0 X) (s' := fun j : ℕ => j.divisors)]
  intro n j
  simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hn0, hnX⟩, ⟨hj0, hjX⟩, hd⟩
    exact ⟨⟨hd, by omega⟩, hj0, hjX⟩
  · rintro ⟨⟨hd, hj⟩, hj0, hjX⟩
    have := Nat.le_of_dvd hj0 hd
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hj0, by omega⟩, ⟨hj0, hjX⟩, hd⟩

lemma sum_divisors_mu (j : ℕ) :
    ∑ d ∈ j.divisors, (ArithmeticFunction.moebius d : ℝ) = if j = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℝ => F j)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at h
  exact h

lemma sum_mu_div_eq_one (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ) * ((X / n : ℕ) : ℝ) = 1 := by
  rw [sum_mul_div_eq]
  simp_rw [sum_divisors_mu]
  rw [sum_ite_eq' (Icc 1 X) 1 (fun _ => (1:ℝ))]
  simp [hX]

lemma sum_mulog_div_eq (X : ℕ) :
    ∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ) * Real.log n * ((X / n : ℕ) : ℝ) =
      -∑ j ∈ Icc 1 X, ArithmeticFunction.vonMangoldt j := by
  rw [sum_mul_div_eq (fun n => (ArithmeticFunction.moebius n : ℝ) * Real.log n)]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  exact ArithmeticFunction.sum_moebius_mul_log_eq

lemma abel_ioc (a w : ℕ → ℝ) (u X : ℕ) (h : u ≤ X) :
    ∑ n ∈ Ioc u X, w n * a n = w X * ∑ n ∈ Ioc u X, a n -
      ∑ k ∈ Ico u X, (w (k+1) - w k) * ∑ n ∈ Ioc u k, a n := by
  induction X, h using Nat.le_induction with
  | base => simp [Finset.Ioc_self]
  | succ X hX ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ico_succ_top hX, ih]
    ring

lemma telescope_Ico (w : ℕ → ℝ) (u X : ℕ) (h : u ≤ X) :
    ∑ k ∈ Ico u X, (w k - w (k+1)) = w u - w X := by
  induction X, h using Nat.le_induction with
  | base => simp
  | succ X hX ih => rw [Finset.sum_Ico_succ_top hX, ih]; ring

lemma abel_anti (a w : ℕ → ℝ) (u X : ℕ) (h : u ≤ X) (B : ℝ)
    (hB : ∀ k, u ≤ k → k ≤ X → |∑ n ∈ Ioc u k, a n| ≤ B)
    (hw : ∀ k, u ≤ k → k < X → w (k+1) ≤ w k) (hw0 : 0 ≤ w X) :
    |∑ n ∈ Ioc u X, w n * a n| ≤ w u * B := by
  rw [abel_ioc a w u X h]
  have h1 : |w X * ∑ n ∈ Ioc u X, a n| ≤ w X * B := by
    rw [abs_mul, abs_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_left (hB X h le_rfl) hw0
  have h2 : |∑ k ∈ Ico u X, (w (k+1) - w k) * ∑ n ∈ Ioc u k, a n| ≤
      ∑ k ∈ Ico u X, (w k - w (k+1)) * B := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [mem_Ico] at hk
    rw [abs_mul, abs_of_nonpos (by linarith [hw k hk.1 hk.2])]
    have := hB k hk.1 hk.2.le
    have h0 : 0 ≤ -(w (k+1) - w k) := by linarith [hw k hk.1 hk.2]
    calc -(w (k+1) - w k) * |∑ n ∈ Ioc u k, a n| ≤ -(w (k+1) - w k) * B :=
          mul_le_mul_of_nonneg_left this h0
      _ = (w k - w (k+1)) * B := by ring
  rw [← sum_mul, telescope_Ico w u X h] at h2
  calc _ ≤ |w X * ∑ n ∈ Ioc u X, a n| + |∑ k ∈ Ico u X, (w (k+1) - w k) * ∑ n ∈ Ioc u k, a n| :=
        abs_sub _ _
    _ ≤ w X * B + (w u - w X) * B := add_le_add h1 h2
    _ = w u * B := by ring

lemma abel_mono (a w : ℕ → ℝ) (u X : ℕ) (h : u ≤ X) (B : ℝ)
    (hB : ∀ k, u ≤ k → k ≤ X → |∑ n ∈ Ioc u k, a n| ≤ B)
    (hw : ∀ k, u ≤ k → k < X → w k ≤ w (k+1)) (hw0 : 0 ≤ w u) :
    |∑ n ∈ Ioc u X, w n * a n| ≤ 2 * w X * B := by
  rw [abel_ioc a w u X h]
  have hwX : w u ≤ w X := by
    have := telescope_Ico w u X h
    have hs : ∑ k ∈ Ico u X, (w k - w (k+1)) ≤ 0 :=
      sum_nonpos fun k hk => by rw [mem_Ico] at hk; linarith [hw k hk.1 hk.2]
    linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB u le_rfl h)
  have h1 : |w X * ∑ n ∈ Ioc u X, a n| ≤ w X * B := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (hB X h le_rfl) (by linarith)
  have h2 : |∑ k ∈ Ico u X, (w (k+1) - w k) * ∑ n ∈ Ioc u k, a n| ≤
      ∑ k ∈ Ico u X, (w (k+1) - w k) * B := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [mem_Ico] at hk
    have h0 : 0 ≤ w (k+1) - w k := by linarith [hw k hk.1 hk.2]
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hB k hk.1 hk.2.le) h0
  have h3 : ∑ k ∈ Ico u X, (w (k+1) - w k) * B = (w X - w u) * B := by
    rw [← sum_mul]
    have := telescope_Ico w u X h
    have e : ∑ k ∈ Ico u X, (w (k+1) - w k) = -∑ k ∈ Ico u X, (w k - w (k+1)) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [e, this]; ring
  rw [h3] at h2
  calc _ ≤ |w X * ∑ n ∈ Ioc u X, a n| + |∑ k ∈ Ico u X, (w (k+1) - w k) * ∑ n ∈ Ioc u k, a n| :=
        abs_sub _ _
    _ ≤ w X * B + (w X - w u) * B := add_le_add h1 h2
    _ ≤ 2 * w X * B := by nlinarith

lemma Ioc_sub (a : ℕ → ℝ) (u k : ℕ) (h : u ≤ k) :
    ∑ n ∈ Ioc u k, a n = ∑ n ∈ Icc 1 k, a n - ∑ n ∈ Icc 1 u, a n := by
  have : Icc 1 k = Icc 1 u ∪ Ioc u k := by
    ext n; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  rw [this, sum_union (by rw [disjoint_left]; intro n h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega)]
  ring

lemma div_eq_card (X n : ℕ) (hn : 1 ≤ n) :
    ((X / n : ℕ) : ℝ) = ∑ k ∈ Icc 1 X, if k * n ≤ X then (1:ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have : (Icc 1 X).filter (fun k => k * n ≤ X) = Icc 1 (X / n) := by
    ext k
    simp only [mem_filter, mem_Icc, Nat.le_div_iff_mul_le (by omega : 0 < n)]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans (Nat.le_mul_of_pos_right k (by omega)) h2⟩, h2⟩
  rw [this, Nat.card_Icc]; simp

lemma hyperbola (a : ℕ → ℝ) (X u : ℕ) (hu : 1 ≤ u) (huX : u ≤ X) (B amax : ℝ)
    (hB : ∀ t, t ≤ X → |∑ n ∈ Icc 1 t, a n| ≤ B) (ha : ∀ n, 1 ≤ n → n ≤ X → |a n| ≤ amax) :
    |(X:ℝ) * ∑ n ∈ Icc 1 X, a n / n - ∑ n ∈ Icc 1 X, a n * ((X / n : ℕ) : ℝ)| ≤
      u * amax + 4 * B * X / u := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hu0 : (0:ℝ) < u := by exact_mod_cast hu
  have hsplit : ∀ f : ℕ → ℝ, ∑ n ∈ Icc 1 X, f n = ∑ n ∈ Icc 1 u, f n + ∑ n ∈ Ioc u X, f n := by
    intro f; rw [Ioc_sub f u X huX]; ring
  have hiii : |∑ n ∈ Ioc u X, a n / n| ≤ 2 * B / u := by
    have := abel_anti a (fun n => 1 / (n:ℝ)) u X huX (2 * B)
      (fun k hk hkX => by
        rw [Ioc_sub a u k hk]
        calc _ ≤ |∑ n ∈ Icc 1 k, a n| + |∑ n ∈ Icc 1 u, a n| := abs_sub _ _
          _ ≤ B + B := add_le_add (hB k hkX) (hB u huX)
          _ = 2 * B := by ring)
      (fun k hk _ => by
        have : (1:ℝ) ≤ k := by exact_mod_cast le_trans hu hk
        apply one_div_le_one_div_of_le (by linarith); push_cast; linarith)
      (by positivity)
    calc |∑ n ∈ Ioc u X, a n / n| = |∑ n ∈ Ioc u X, 1 / (n:ℝ) * a n| := by
          congr 1; exact sum_congr rfl fun n _ => by ring
      _ ≤ 1 / u * (2 * B) := this
      _ = 2 * B / u := by ring
  have hii : |(X:ℝ) * ∑ n ∈ Icc 1 u, a n / n - ∑ n ∈ Icc 1 u, a n * ((X / n : ℕ) : ℝ)| ≤
      u * amax := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Icc 1 u, |(X:ℝ) * (a n / n) - a n * ((X / n : ℕ) : ℝ)|
        ≤ ∑ n ∈ Icc 1 u, amax := sum_le_sum fun n hn => by
          rw [mem_Icc] at hn
          have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have e : (X:ℝ) * (a n / n) - a n * ((X / n : ℕ) : ℝ) =
              a n * ((X:ℝ) / n - ((X / n : ℕ) : ℝ)) := by ring
          have f1 : ((X / n : ℕ) : ℝ) ≤ (X:ℝ) / n := Nat.cast_div_le
          have f2 : (X:ℝ) / n - ((X / n : ℕ) : ℝ) < 1 := by
            have := Nat.lt_div_mul_add (a := X) (by omega : 0 < n)
            rw [sub_lt_iff_lt_add, div_lt_iff₀ hn0]
            have : (X:ℝ) < ((X / n : ℕ):ℝ) * n + n := by exact_mod_cast this
            nlinarith
          rw [e, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (X:ℝ) / n - ((X / n : ℕ) : ℝ) by linarith)]
          have := ha n hn.1 (le_trans hn.2 huX)
          calc |a n| * ((X:ℝ) / n - ((X / n : ℕ) : ℝ)) ≤ |a n| * 1 :=
                mul_le_mul_of_nonneg_left f2.le (abs_nonneg _)
            _ ≤ amax := by linarith
      _ = u * amax := by rw [sum_const, Nat.card_Icc]; simp
  have hi : |∑ n ∈ Ioc u X, a n * ((X / n : ℕ) : ℝ)| ≤ 2 * B * X / u := by
    have e : ∑ n ∈ Ioc u X, a n * ((X / n : ℕ) : ℝ) =
        ∑ k ∈ Icc 1 X, ∑ n ∈ Ioc u (X / k), a n := by
      have e1 : ∀ n ∈ Ioc u X, a n * ((X / n : ℕ) : ℝ) =
          ∑ k ∈ Icc 1 X, if k * n ≤ X then a n else 0 := by
        intro n hn
        rw [mem_Ioc] at hn
        rw [div_eq_card X n (by omega), mul_sum]
        exact sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [sum_congr rfl e1, sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Icc] at hk
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext n
      simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le (by omega : 0 < k)]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by linarith [Nat.mul_comm k n]⟩
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, ?_⟩, by linarith [Nat.mul_comm k n]⟩
        exact le_trans (Nat.le_mul_of_pos_right n (by omega)) h3
    rw [e]
    have hk : ∀ k ∈ Icc 1 X, |∑ n ∈ Ioc u (X / k), a n| ≤
        if k * (u+1) ≤ X then 2 * B else 0 := by
      intro k hk
      rw [mem_Icc] at hk
      split_ifs with hc
      · have hle : u ≤ X / k := by
          rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
        rw [Ioc_sub a u _ hle]
        calc _ ≤ |∑ n ∈ Icc 1 (X / k), a n| + |∑ n ∈ Icc 1 u, a n| := abs_sub _ _
          _ ≤ B + B := add_le_add (hB _ (Nat.div_le_self _ _)) (hB u huX)
          _ = 2 * B := by ring
      · have : X / k < u + 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; have hc' := not_le.mp hc; linarith [Nat.mul_comm k (u+1)]
        rw [Finset.Ioc_eq_empty (by omega)]; simp
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hk).trans ?_)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : (((Icc 1 X).filter (fun k => k * (u+1) ≤ X)).card : ℝ) ≤ X / u := by
      have hsub : (Icc 1 X).filter (fun k => k * (u+1) ≤ X) ⊆ Icc 1 (X / (u+1)) := by
        intro k hk
        simp only [mem_filter, mem_Icc] at hk ⊢
        exact ⟨hk.1.1, (Nat.le_div_iff_mul_le (by omega)).2 hk.2⟩
      have h1 := card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      have h2 : ((X / (u+1) : ℕ) : ℝ) ≤ (X:ℝ) / (u+1:ℕ) := Nat.cast_div_le
      have h3 : (X:ℝ) / (u+1:ℕ) ≤ X / u := by
        apply div_le_div_of_nonneg_left (by positivity) hu0; push_cast; linarith
      calc _ ≤ ((X / (u+1) : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ _ := h2.trans h3
    calc _ ≤ ((X:ℝ) / u) * (2 * B) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * B * X / u := by ring
  rw [hsplit (fun n => a n / n), hsplit (fun n => a n * ((X / n : ℕ) : ℝ))]
  have e : (X:ℝ) * (∑ n ∈ Icc 1 u, a n / n + ∑ n ∈ Ioc u X, a n / n) -
      (∑ n ∈ Icc 1 u, a n * ((X / n : ℕ) : ℝ) + ∑ n ∈ Ioc u X, a n * ((X / n : ℕ) : ℝ)) =
      ((X:ℝ) * ∑ n ∈ Icc 1 u, a n / n - ∑ n ∈ Icc 1 u, a n * ((X / n : ℕ) : ℝ)) +
      (X:ℝ) * ∑ n ∈ Ioc u X, a n / n - ∑ n ∈ Ioc u X, a n * ((X / n : ℕ) : ℝ) := by ring
  rw [e]
  have hX0 : (0:ℝ) ≤ X := by positivity
  have hm : |(X:ℝ) * ∑ n ∈ Ioc u X, a n / n| ≤ 2 * B * X / u := by
    rw [abs_mul, abs_of_nonneg hX0]
    calc (X:ℝ) * |∑ n ∈ Ioc u X, a n / n| ≤ X * (2 * B / u) := mul_le_mul_of_nonneg_left hiii hX0
      _ = 2 * B * X / u := by ring
  calc _ ≤ |((X:ℝ) * ∑ n ∈ Icc 1 u, a n / n - ∑ n ∈ Icc 1 u, a n * ((X / n : ℕ) : ℝ)) +
        (X:ℝ) * ∑ n ∈ Ioc u X, a n / n| + |∑ n ∈ Ioc u X, a n * ((X / n : ℕ) : ℝ)| := abs_sub _ _
    _ ≤ (u * amax + 2 * B * X / u) + 2 * B * X / u := add_le_add ((abs_add_le _ _).trans (add_le_add hii hm)) hi
    _ = u * amax + 4 * B * X / u := by ring

lemma floor_bounds (y : ℝ) (hy : 1 ≤ y) : 1 ≤ ⌊y⌋₊ ∧ (⌊y⌋₊ : ℝ) ≤ y ∧ y ≤ 2 * (⌊y⌋₊ : ℝ) := by
  have h1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have h2 := Nat.floor_le (by linarith : (0:ℝ) ≤ y)
  have h3 := Nat.lt_floor_add_one y
  have h4 : (1:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast h1
  exact ⟨h1, h2, by linarith⟩

lemma psi_icc (X : ℕ) : ∑ k ∈ Finset.range (X + 1) with Nat.mod k 1 = Nat.mod 0 1,
    ArithmeticFunction.vonMangoldt k = ∑ k ∈ Icc 1 X, ArithmeticFunction.vonMangoldt k := by
  have h1 : (Finset.range (X + 1)).filter (fun k => Nat.mod k 1 = Nat.mod 0 1) = Finset.range (X+1) := by
    apply Finset.filter_true_of_mem
    intro k _
    exact (Nat.mod_one k).trans (Nat.mod_one 0).symm
  have h2 : Icc 1 X = (Finset.range (X+1)).erase 0 := by
    ext k; simp only [mem_Icc, mem_erase, mem_range]; omega
  rw [h1, h2, sum_erase _ (by simp)]

set_option maxRecDepth 8000 in
theorem mob_bound : ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
    |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ) / n| ≤ K * (X:ℝ) ^ (-(1:ℝ)/40) ∧
    |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ) * Real.log n / n + 1| ≤
      K * (X:ℝ) ^ (-(1:ℝ)/40) := by
  obtain ⟨K, hK, hmu⟩ := mu_sum_bound
  obtain ⟨Cp, hCp, hpsi⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨100 + 2000 * K + 7000 * Cp, by positivity, fun X hX => ?_⟩
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (X:ℝ) := ⟨_, rfl⟩
  rw [← hxdef]
  have hx1 : (1:ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hX
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = x ^ ((1:ℝ)/80) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hrdef]; exact Real.one_le_rpow hx1 (by norm_num)
  have hpow : ∀ k : ℕ, x ^ ((k:ℝ)/80) = r ^ k := by
    intro k
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; ring
  have hxr : x = r ^ 80 := by
    rw [← hpow 80]; norm_num
  have hneg : x ^ (-(1:ℝ)/40) = 1 / r ^ 2 := by
    rw [show (-(1:ℝ)/40) = -((2:ℕ):ℝ)/80 by norm_num, neg_div, Real.rpow_neg (by linarith), hpow 2]
    ring
  have h78 : x ^ ((7:ℝ)/8) = r ^ 70 := by rw [← hpow 70]; norm_num
  have hlogx : Real.log x ≤ 80 * r := by
    have : Real.log x = 80 * Real.log r := by
      rw [hxr, Real.log_pow]; norm_num
    rw [this]
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < r)
    linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [hneg]
  have hBmu : ∀ t, t ≤ X → |∑ n ∈ Icc 1 t, (ArithmeticFunction.moebius n : ℝ)| ≤ K * r ^ 70 := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0; simp; positivity
    · refine (hmu t hpos).trans ?_
      rw [← h78]
      apply mul_le_mul_of_nonneg_left _ hK.le
      exact Real.rpow_le_rpow (by positivity) (by rw [hxdef]; exact_mod_cast ht) (by norm_num)
  have hBlog : ∀ t, t ≤ X → |∑ n ∈ Icc 1 t, (ArithmeticFunction.moebius n : ℝ) * Real.log n| ≤
      160 * K * r ^ 71 := by
    intro t ht
    have := abel_mono (fun n => (ArithmeticFunction.moebius n : ℝ)) (fun n => Real.log n) 0 t
      (Nat.zero_le _) (K * r ^ 70) (fun k _ hk => hBmu k (le_trans hk ht))
      (fun k _ _ => by
        rcases Nat.eq_zero_or_pos k with h0 | hpos
        · subst h0; simp
        · apply Real.log_le_log (by exact_mod_cast hpos); push_cast; linarith)
      (by simp)
    have e : ∑ n ∈ Icc 1 t, (ArithmeticFunction.moebius n : ℝ) * Real.log n =
        ∑ n ∈ Ioc 0 t, Real.log n * (ArithmeticFunction.moebius n : ℝ) :=
      sum_congr rfl fun _ _ => by ring
    rw [e]
    refine this.trans ?_
    have hlt : Real.log t ≤ Real.log x := by
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0; simp; exact hlog0
      · exact Real.log_le_log (by exact_mod_cast hpos) (by rw [hxdef]; exact_mod_cast ht)
    have : 2 * Real.log t * (K * r ^ 70) ≤ 2 * (80 * r) * (K * r ^ 70) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    refine this.trans (le_of_eq (by ring))
  obtain ⟨hu1, hux, hu2⟩ := floor_bounds (r ^ 75) (one_le_pow₀ hr1)
  obtain ⟨u, hudef⟩ : ∃ u : ℕ, u = ⌊r ^ 75⌋₊ := ⟨_, rfl⟩
  rw [← hudef] at hu1 hux hu2
  have huX : u ≤ X := by
    have : (u:ℝ) ≤ X := by
      calc (u:ℝ) ≤ r ^ 75 := hux
        _ ≤ r ^ 80 := pow_le_pow_right₀ hr1 (by norm_num)
        _ = X := by rw [← hxr]; exact hxdef
    exact_mod_cast this
  have hu0 : (0:ℝ) < u := by exact_mod_cast hu1
  have hr0 : (0:ℝ) < r := by linarith
  have hr78 : 0 < r ^ 78 := by positivity
  have h75 : r ^ 75 ≤ r ^ 78 := pow_le_pow_right₀ hr1 (by norm_num)
  have h1_78 : 1 ≤ r ^ 78 := one_le_pow₀ hr1
  have hsplit80 : r ^ 80 = r ^ 2 * r ^ 78 := by ring
  set Kt : ℝ := 100 + 2000 * K + 7000 * Cp with hKt
  have hfin : ∀ (E c : ℝ), |E| * x ≤ c * r ^ 78 → c ≤ Kt → |E| ≤ Kt * (1 / r ^ 2) := by
    intro E c hE hc
    rw [hxr, hsplit80, ← mul_assoc] at hE
    have h1 : |E| * r ^ 2 ≤ c := le_of_mul_le_mul_right hE hr78
    have hr2 : 0 < r ^ 2 := by positivity
    calc |E| = |E| * r ^ 2 * (1 / r ^ 2) := by field_simp
      _ ≤ Kt * (1 / r ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  constructor
  · have hh := hyperbola (fun n => (ArithmeticFunction.moebius n : ℝ)) X u hu1 huX (K * r ^ 70) 1
      hBmu (fun n _ _ => by
        have := ArithmeticFunction.abs_moebius_le_one (n := n)
        exact_mod_cast this)
    rw [sum_mu_div_eq_one X hX, ← hxdef] at hh
    set M := ∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ) / n
    have e1 : 4 * (K * r ^ 70) * x / u ≤ 8 * K * r ^ 75 := by
      rw [div_le_iff₀ hu0, hxr]
      calc 4 * (K * r ^ 70) * r ^ 80 = 4 * K * r ^ 75 * r ^ 75 := by ring
        _ ≤ 4 * K * r ^ 75 * (2 * u) := mul_le_mul_of_nonneg_left hu2 (by positivity)
        _ = 8 * K * r ^ 75 * u := by ring
    have hb : |x * M - 1| ≤ (1 + 8 * K) * r ^ 75 := by
      calc _ ≤ _ := hh
        _ ≤ r ^ 75 + 8 * K * r ^ 75 := add_le_add (by rw [mul_one]; exact hux) e1
        _ = (1 + 8 * K) * r ^ 75 := by ring
    have hxM : |M| * x ≤ (2 + 8 * K) * r ^ 78 := by
      have h := abs_add_le (x * M - 1) 1
      rw [sub_add_cancel, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ x), abs_one] at h
      have : (1 + 8 * K) * r ^ 75 ≤ (1 + 8 * K) * r ^ 78 :=
        mul_le_mul_of_nonneg_left h75 (by linarith)
      linarith
    exact hfin M (2 + 8 * K) hxM (by rw [hKt]; linarith)
  · have hh := hyperbola (fun n => (ArithmeticFunction.moebius n : ℝ) * Real.log n) X u hu1 huX
      (160 * K * r ^ 71) (80 * r) hBlog (fun n hn hnX => by
        rw [abs_mul]
        have h1 := ArithmeticFunction.abs_moebius_le_one (n := n)
        have h1' : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by exact_mod_cast h1
        have h2 : Real.log n ≤ Real.log x :=
          Real.log_le_log (by exact_mod_cast hn) (by rw [hxdef]; exact_mod_cast hnX)
        have h3 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
        rw [abs_of_nonneg h3]
        calc |(ArithmeticFunction.moebius n : ℝ)| * Real.log n ≤ 1 * Real.log n :=
              mul_le_mul_of_nonneg_right h1' h3
          _ ≤ 80 * r := by linarith)
    rw [sum_mulog_div_eq X, ← hxdef] at hh
    set Ml := ∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ) * Real.log n / n
    set ps := ∑ j ∈ Icc 1 X, ArithmeticFunction.vonMangoldt j
    have e1 : 4 * (160 * K * r ^ 71) * x / u ≤ 1280 * K * r ^ 76 := by
      rw [div_le_iff₀ hu0, hxr]
      calc 4 * (160 * K * r ^ 71) * r ^ 80 = 640 * K * r ^ 76 * r ^ 75 := by ring
        _ ≤ 640 * K * r ^ 76 * (2 * u) := mul_le_mul_of_nonneg_left hu2 (by positivity)
        _ = 1280 * K * r ^ 76 * u := by ring
    have e2 : (u:ℝ) * (80 * r) ≤ 80 * r ^ 76 := by
      calc (u:ℝ) * (80 * r) ≤ r ^ 75 * (80 * r) := mul_le_mul_of_nonneg_right hux (by positivity)
        _ = 80 * r ^ 76 := by ring
    have hb : |x * Ml + ps| ≤ (80 + 1280 * K) * r ^ 76 := by
      rw [sub_neg_eq_add] at hh
      calc _ ≤ _ := hh
        _ ≤ 80 * r ^ 76 + 1280 * K * r ^ 76 := add_le_add e2 e1
        _ = (80 + 1280 * K) * r ^ 76 := by ring
    have hps : |ps - x| ≤ (6561 * Cp + 1) * r ^ 42 := by
      rcases Nat.lt_or_ge X 2 with hX2 | hX2
      · have hX1 : X = 1 := by omega
        have hps0 : ps = 0 := by
          simp only [ps, hX1]; simp
        have hx1' : x = 1 := by rw [hxdef, hX1]; simp
        rw [hps0, hx1']
        have : (1:ℝ) ≤ r ^ 42 := one_le_pow₀ hr1
        norm_num
        nlinarith [mul_pos hCp (by positivity : (0:ℝ) < r ^ 42)]
      · have := hpsi 1 0 X one_pos (Nat.coprime_one_right 0) hX2
        erw [psi_icc] at this
        simp only [Nat.totient_one, Nat.cast_one, div_one] at this
        rw [← hxdef] at this
        refine this.trans ?_
        have hsq : Real.sqrt x = r ^ 40 := by
          rw [hxr, show r ^ 80 = (r ^ 40) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        have hl2 : Real.log (2 * 1 * x) ≤ 81 * r := by
          have : Real.log (2 * 1 * x) = Real.log 2 + Real.log x := by
            rw [mul_one, Real.log_mul (by norm_num) (by linarith)]
          rw [this]
          have := Real.log_two_lt_d9
          linarith
        have hl0 : 0 ≤ Real.log (2 * 1 * x) := Real.log_nonneg (by linarith)
        rw [hsq]
        have : Real.log (2 * 1 * x) ^ 2 ≤ (81 * r) ^ 2 := pow_le_pow_left₀ hl0 hl2 2
        calc Cp * r ^ 40 * Real.log (2 * 1 * x) ^ 2 ≤ Cp * r ^ 40 * (81 * r) ^ 2 :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ ≤ (6561 * Cp + 1) * r ^ 42 := by nlinarith [(by positivity : (0:ℝ) < r ^ 42)]
    have hsum : |Ml + 1| * x ≤ (81 + 1280 * K + 6561 * Cp) * r ^ 78 := by
      have e : x * (Ml + 1) = (x * Ml + ps) - (ps - x) := by ring
      have h76 : r ^ 76 ≤ r ^ 78 := pow_le_pow_right₀ hr1 (by norm_num)
      have h42 : r ^ 42 ≤ r ^ 78 := pow_le_pow_right₀ hr1 (by norm_num)
      have h := abs_sub (x * Ml + ps) (ps - x)
      rw [← e, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ x)] at h
      have a1 : (80 + 1280 * K) * r ^ 76 ≤ (80 + 1280 * K) * r ^ 78 :=
        mul_le_mul_of_nonneg_left h76 (by positivity)
      have a2 : (6561 * Cp + 1) * r ^ 42 ≤ (6561 * Cp + 1) * r ^ 78 :=
        mul_le_mul_of_nonneg_left h42 (by positivity)
      linarith
    exact hfin (Ml + 1) _ hsum (by rw [hKt]; linarith)

def Mf (Y : ℕ) : ℝ := ∑ n ∈ Icc 1 Y, (ArithmeticFunction.moebius n : ℝ) / n

def Mlf (Y : ℕ) : ℝ := ∑ n ∈ Icc 1 Y, (ArithmeticFunction.moebius n : ℝ) * Real.log n / n

def TP (P : Finset ℕ) (Y : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 Y, (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) / n

def TlP (P : Finset ℕ) (Y : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 Y, (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * Real.log n / n

lemma conv_sum (P : Finset ℕ) (Y : ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ Icc 1 Y, (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * w n =
      ∑ b ∈ Icc 1 Y, ∑ a ∈ Icc 1 (Y / b),
        (if b ∈ Nat.factoredNumbers P then (ArithmeticFunction.moebius a : ℝ) else 0) * w (b * a) := by
  have h1 : ∀ n ∈ Icc 1 Y, (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * w n =
      ∑ b ∈ n.divisors, (if b ∈ Nat.factoredNumbers P then
        (ArithmeticFunction.moebius (n / b) : ℝ) else 0) * w (b * (n / b)) := by
    intro n hn
    rw [mem_Icc] at hn
    rw [mu_coP_eq P n (by omega), sum_mul]
    refine sum_congr rfl fun b hb => ?_
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)]
  rw [sum_congr rfl h1]
  exact sum_divisors_swap (fun b a => (if b ∈ Nat.factoredNumbers P then
    (ArithmeticFunction.moebius a : ℝ) else 0) * w (b * a)) Y

lemma TP_eq (P : Finset ℕ) (Y : ℕ) :
    TP P Y = ∑ b ∈ Icc 1 Y, facW P 1 b * Mf (Y / b) := by
  have h := conv_sum P Y (fun n => 1 / (n:ℝ))
  have e : TP P Y = ∑ n ∈ Icc 1 Y,
      (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * (1 / (n:ℝ)) :=
    sum_congr rfl fun n _ => by ring
  rw [e, h]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_Icc] at hb
  have hb0 : (b:ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  rw [facW_one_eq, Mf]
  split_ifs
  · rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_Icc] at ha
    have ha0 : (a:ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    push_cast
    field_simp
  · simp

lemma TlP_eq (P : Finset ℕ) (Y : ℕ) :
    TlP P Y = ∑ b ∈ Icc 1 Y, facW P 1 b * (Mlf (Y / b) + Real.log b * Mf (Y / b)) := by
  have h := conv_sum P Y (fun n => Real.log n / (n:ℝ))
  have e : TlP P Y = ∑ n ∈ Icc 1 Y,
      (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * (Real.log n / (n:ℝ)) :=
    sum_congr rfl fun n _ => by ring
  rw [e, h]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_Icc] at hb
  have hb0 : (b:ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  rw [facW_one_eq, Mf, Mlf]
  split_ifs
  · rw [mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_Icc] at ha
    have ha0 : (a:ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    push_cast
    rw [Real.log_mul hb0 ha0]
    field_simp
    ring
  · simp

lemma split_bound (P : Finset ℕ) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (Y V : ℕ) (hV : 1 ≤ V)
    (g : ℕ → ℝ) (A B : ℝ) (hA : ∀ b, 1 ≤ b → b ≤ V → |g b| ≤ A) (hB : ∀ b, 1 ≤ b → b ≤ Y → |g b| ≤ B)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) :
    |∑ b ∈ Icc 1 Y, facW P 1 b * g b| ≤ A * PiP P 1 + B * ((V:ℝ) ^ (-σ) * PiP P (1 - σ)) := by
  have hV0 : (0:ℝ) < V := by exact_mod_cast hV
  rw [← sum_filter_add_sum_filter_not (Icc 1 Y) (fun b : ℕ => (V:ℝ) < b)]
  have h1 : |∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => (V:ℝ) < b), facW P 1 b * g b| ≤
      B * ((V:ℝ) ^ (-σ) * PiP P (1 - σ)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => (V:ℝ) < b), facW P 1 b * B :=
          sum_le_sum fun b hb => by
            have hb' := mem_Icc.mp (mem_filter.mp hb).1
            rw [abs_mul, abs_of_nonneg (facW_nonneg P 1 b)]
            exact mul_le_mul_of_nonneg_left (hB b hb'.1 hb'.2) (facW_nonneg P 1 b)
      _ = B * ∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => (V:ℝ) < b), facW P 1 b := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rankin_sum P σ V hσ hσ1 hV0 _) hB0
  have h2 : |∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => ¬ (V:ℝ) < b), facW P 1 b * g b| ≤
      A * PiP P 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => ¬ (V:ℝ) < b), facW P 1 b * A :=
          sum_le_sum fun b hb => by
            have hb' := mem_Icc.mp (mem_filter.mp hb).1
            have hbV : b ≤ V := by
              have := (mem_filter.mp hb).2; push Not at this; exact_mod_cast this
            rw [abs_mul, abs_of_nonneg (facW_nonneg P 1 b)]
            exact mul_le_mul_of_nonneg_left (hA b hb'.1 hbV) (facW_nonneg P 1 b)
      _ = A * ∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => ¬ (V:ℝ) < b), facW P 1 b := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_facW_le P 1 one_pos _) hA0
  exact (abs_add_le _ _).trans (by linarith)

lemma PiP_one_le (P : Finset ℕ) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) :
    PiP P 1 ≤ PiP P (1 - σ) := by
  refine hasSum_le (fun n => ?_) (hasSum_facW P 1 one_pos) (hasSum_facW P (1 - σ) (by linarith))
  unfold facW
  split_ifs with h
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_mem_factoredNumbers h)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  · rfl

theorem core_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ (P : Finset ℕ) (σ : ℝ), 0 < σ → σ < 1 →
    ∀ (Y V : ℕ), 1 ≤ V → V * V ≤ Y →
      |TP P Y| ≤ K * ((V:ℝ) ^ (-(1:ℝ)/40) + (V:ℝ) ^ (-σ)) * PiP P (1 - σ) ∧
      |TlP P Y + PiP P 1| ≤
        K * (1 + Real.log Y) * ((V:ℝ) ^ (-(1:ℝ)/40) + (V:ℝ) ^ (-σ)) * PiP P (1 - σ) := by
  obtain ⟨K0, hK0, hmob⟩ := mob_bound
  refine ⟨K0 + 1, by linarith, fun P σ hσ hσ1 Y V hV hVY => ?_⟩
  have hY : 1 ≤ Y := le_trans (Nat.mul_le_mul hV hV) hVY
  have hV0 : (0:ℝ) < V := by exact_mod_cast hV
  have hPi0 := PiP_nonneg P (1 - σ) (by linarith)
  have hPi1 := PiP_one_le P σ hσ hσ1
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast hY)
  set c : ℝ := -(1:ℝ)/40
  have hq : ∀ b, 1 ≤ b → b ≤ Y → 1 ≤ Y / b := fun b hb hbY =>
    (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hqV : ∀ b, 1 ≤ b → b ≤ V → V ≤ Y / b := fun b hb hbV =>
    (Nat.le_div_iff_mul_le (by omega)).2 (le_trans (Nat.mul_le_mul_left V hbV) hVY)
  have hpowV : ∀ b, 1 ≤ b → b ≤ V → ((Y / b : ℕ) : ℝ) ^ c ≤ (V:ℝ) ^ c := fun b hb hbV =>
    Real.rpow_le_rpow_of_nonpos hV0 (by exact_mod_cast hqV b hb hbV) (by norm_num [c])
  have hpow1 : ∀ b, 1 ≤ b → b ≤ Y → ((Y / b : ℕ) : ℝ) ^ c ≤ 1 := fun b hb hbY =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq b hb hbY) (by norm_num [c])
  have hVc : 0 ≤ (V:ℝ) ^ c := by positivity
  have hVs : 0 ≤ (V:ℝ) ^ (-σ) := by positivity
  have hVc1 : (V:ℝ) ^ c ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hV) (by norm_num [c])
  constructor
  · rw [TP_eq]
    have := split_bound P σ hσ hσ1 Y V hV (fun b => Mf (Y / b)) (K0 * (V:ℝ) ^ c) K0
      (fun b hb hbV => ((hmob _ (hq b hb (le_trans hbV (le_trans (Nat.le_mul_self V) hVY)))).1).trans
        (mul_le_mul_of_nonneg_left (hpowV b hb hbV) hK0.le))
      (fun b hb hbY => ((hmob _ (hq b hb hbY)).1).trans
        (by have := hpow1 b hb hbY; nlinarith))
      (by positivity) hK0.le
    refine this.trans ?_
    have e1 : K0 * (V:ℝ) ^ c * PiP P 1 ≤ (K0 + 1) * (V:ℝ) ^ c * PiP P (1 - σ) := by
      have := mul_le_mul_of_nonneg_left hPi1 (by positivity : 0 ≤ K0 * (V:ℝ) ^ c)
      nlinarith [mul_nonneg hVc hPi0]
    have e2 : K0 * ((V:ℝ) ^ (-σ) * PiP P (1 - σ)) ≤ (K0 + 1) * (V:ℝ) ^ (-σ) * PiP P (1 - σ) := by
      nlinarith [mul_nonneg hVs hPi0]
    nlinarith
  · rw [TlP_eq]
    have hYsum := rankin_tail P σ hσ hσ1 Y hY
    have hsplit : ∑ b ∈ Icc 1 Y, facW P 1 b * (Mlf (Y / b) + Real.log b * Mf (Y / b)) + PiP P 1 =
        ∑ b ∈ Icc 1 Y, facW P 1 b * ((Mlf (Y / b) + 1) + Real.log b * Mf (Y / b)) +
          (PiP P 1 - ∑ b ∈ Icc 1 Y, facW P 1 b) := by
      have : ∑ b ∈ Icc 1 Y, facW P 1 b * ((Mlf (Y / b) + 1) + Real.log b * Mf (Y / b)) =
          ∑ b ∈ Icc 1 Y, facW P 1 b * (Mlf (Y / b) + Real.log b * Mf (Y / b)) +
            ∑ b ∈ Icc 1 Y, facW P 1 b := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [this]; ring
    rw [hsplit]
    have hlogb : ∀ b, 1 ≤ b → b ≤ Y → 0 ≤ Real.log b ∧ Real.log b ≤ Real.log Y := fun b hb hbY =>
      ⟨Real.log_nonneg (by exact_mod_cast hb),
        Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast hbY)⟩
    have hg : ∀ b, 1 ≤ b → b ≤ Y → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        |Mf (Y / b)| ≤ K0 * u → |Mlf (Y / b) + 1| ≤ K0 * u →
        |(Mlf (Y / b) + 1) + Real.log b * Mf (Y / b)| ≤ K0 * (1 + Real.log Y) * u := by
      intro b hb hbY u _ _ h1 h2
      obtain ⟨l0, l1⟩ := hlogb b hb hbY
      calc _ ≤ |Mlf (Y / b) + 1| + |Real.log b * Mf (Y / b)| := abs_add_le _ _
        _ ≤ K0 * u + Real.log Y * (K0 * u) := by
            rw [abs_mul, abs_of_nonneg l0]
            exact add_le_add h2 (mul_le_mul l1 h1 (abs_nonneg _) hlogY)
        _ = K0 * (1 + Real.log Y) * u := by ring
    have := split_bound P σ hσ hσ1 Y V hV (fun b => (Mlf (Y / b) + 1) + Real.log b * Mf (Y / b))
      (K0 * (1 + Real.log Y) * (V:ℝ) ^ c) (K0 * (1 + Real.log Y) * 1)
      (fun b hb hbV => by
        have hbY : b ≤ Y := le_trans hbV (le_trans (Nat.le_mul_self V) hVY)
        have hm := hmob _ (hq b hb hbY)
        refine hg b hb hbY _ hVc hVc1 (hm.1.trans ?_) (hm.2.trans ?_) <;>
          exact mul_le_mul_of_nonneg_left (hpowV b hb hbV) hK0.le)
      (fun b hb hbY => by
        have hm := hmob _ (hq b hb hbY)
        refine hg b hb hbY 1 zero_le_one le_rfl (hm.1.trans ?_) (hm.2.trans ?_) <;>
          exact mul_le_mul_of_nonneg_left (hpow1 b hb hbY) hK0.le)
      (by positivity) (by positivity)
    have hYs : (Y:ℝ) ^ (-σ) ≤ (V:ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hV0 (by exact_mod_cast le_trans (Nat.le_mul_self V) hVY)
        (by linarith)
    have htail : |PiP P 1 - ∑ b ∈ Icc 1 Y, facW P 1 b| ≤ (V:ℝ) ^ (-σ) * PiP P (1 - σ) := by
      rw [abs_of_nonneg hYsum.1]
      exact hYsum.2.trans (mul_le_mul_of_nonneg_right hYs hPi0)
    have hL1 : 1 ≤ 1 + Real.log Y := by linarith
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (K0 * (1 + Real.log Y) * (V:ℝ) ^ c * PiP P 1 +
            K0 * (1 + Real.log Y) * 1 * ((V:ℝ) ^ (-σ) * PiP P (1 - σ))) +
          (V:ℝ) ^ (-σ) * PiP P (1 - σ) := add_le_add this htail
      _ ≤ _ := by
          have a1 : K0 * (1 + Real.log Y) * (V:ℝ) ^ c * PiP P 1 ≤
              K0 * (1 + Real.log Y) * (V:ℝ) ^ c * PiP P (1 - σ) :=
            mul_le_mul_of_nonneg_left hPi1 (by positivity)
          have a2 : (V:ℝ) ^ (-σ) * PiP P (1 - σ) ≤
              (1 + Real.log Y) * ((V:ℝ) ^ (-σ) * PiP P (1 - σ)) := by
            nlinarith [mul_nonneg hVs hPi0]
          have a3 : 0 ≤ (1 + Real.log Y) * (V:ℝ) ^ c * PiP P (1 - σ) := by positivity
          nlinarith [mul_nonneg hVs hPi0]

end

end TIM
end KcSatheShift

end
