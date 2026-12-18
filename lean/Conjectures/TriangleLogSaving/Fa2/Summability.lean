import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators Classical

namespace Conjectures.TriangleLogSaving.Fa2

lemma prod_le_prod_nn {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (le_trans hfa hga)

lemma prod_le_one_nn {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  have h := prod_le_prod_nn s f (fun _ => (1 : ℝ)) hf0 hf1
  simpa using h

lemma prod_le_prod_subset_one_le {α : Type*} {s t : Finset α} (hst : s ⊆ t) (f : α → ℝ)
    (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have hrew : ∏ i ∈ s, f i = ∏ i ∈ t, if i ∈ s then f i else 1 := by
    rw [← Finset.prod_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hx => ⟨hst hx, hx⟩, fun h => h.2⟩
  rw [hrew]
  refine prod_le_prod_nn t _ f (fun i hi => ?_) (fun i hi => ?_)
  · split_ifs
    · linarith [hf i hi]
    · norm_num
  · split_ifs
    · exact le_rfl
    · exact hf i hi

lemma sqrt_pow_eq (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = (Real.sqrt x) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]

lemma card_divisors_mul_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    (m * n).divisors.card = m.divisors.card * n.divisors.card := by
  let g : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hg_img : (m.divisors ×ˢ n.divisors).image g = (m * n).divisors := by
    ext d
    simp only [Finset.mem_image, Finset.mem_product, Nat.mem_divisors, g]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ham, _⟩, ⟨hbn, _⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul ham hbn, mul_ne_zero hm hn⟩
    · rintro ⟨hd, _⟩
      refine ⟨(Nat.gcd d m, Nat.gcd d n), ⟨⟨Nat.gcd_dvd_right d m, hm⟩, ⟨Nat.gcd_dvd_right d n, hn⟩⟩, ?_⟩
      have h1 : Nat.gcd d (m * n) = d := Nat.gcd_eq_left hd
      have h2 : Nat.gcd d (m * n) = Nat.gcd d m * Nat.gcd d n :=
        Nat.Coprime.gcd_mul d hcop
      linarith
  have hg_inj : Set.InjOn g ↑(m.divisors ×ˢ n.divisors) := by
    intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hp1 hp2
    dsimp [g] at heq
    have hcop12 : Nat.Coprime p1.1 p2.2 :=
      Nat.Coprime.coprime_dvd_left hp1.1.1 (Nat.Coprime.coprime_dvd_right hp2.2.1 hcop)
    have hcop21 : Nat.Coprime p2.1 p1.2 :=
      Nat.Coprime.coprime_dvd_left hp2.1.1 (Nat.Coprime.coprime_dvd_right hp1.2.1 hcop)
    have h1 : p1.1 ∣ p2.1 := hcop12.dvd_of_dvd_mul_right ⟨p1.2, heq.symm⟩
    have h2 : p2.1 ∣ p1.1 := hcop21.dvd_of_dvd_mul_right ⟨p2.2, heq⟩
    have ha : p1.1 = p2.1 := Nat.dvd_antisymm h1 h2
    have ha0 : p1.1 ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hp1
      exact hm hp1.1.1
    have hb : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0) (by rw [← ha] at heq; exact heq)
    exact Prod.ext ha hb
  rw [← hg_img, Finset.card_image_of_injOn hg_inj, Finset.card_product]

lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    norm_num

noncomputable def cFn (a n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (-1 : ℝ) ^ (n.factorization p - 1) *
      ((if p ∣ a then 0 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) - 1)

noncomputable def muFn (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ)

noncomputable def bPrime (a p : ℕ) : ℝ :=
  if p ∣ a then 1 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1

lemma bPrime_pos {a p : ℕ} (hp : p.Prime) : 0 < bPrime a p := by
  unfold bPrime
  split_ifs with h
  · norm_num
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hgt : (1 : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := by
      rw [one_lt_div hpm]
      linarith
    have hsq : (1 : ℝ) < ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by nlinarith
    linarith

lemma bPrime_nonneg {a p : ℕ} (hp : p.Prime) : 0 ≤ bPrime a p :=
  le_of_lt (bPrime_pos hp)

lemma bPrime_le_three {a p : ℕ} (hp : p.Prime) : bPrime a p ≤ 3 := by
  unfold bPrime
  split_ifs with h
  · norm_num
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hle : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hpm]
      linarith
    have h0 : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := div_nonneg (by linarith) (le_of_lt hpm)
    nlinarith

lemma bPrime_three_le {a : ℕ} : bPrime a 3 ≤ 2 := by
  unfold bPrime
  split_ifs <;> norm_num

lemma bPrime_le_three_div {a p : ℕ} (hp5 : 5 ≤ p) (hnd : ¬ p ∣ a) :
    bPrime a p ≤ 3 / (p : ℝ) := by
  unfold bPrime
  simp only [hnd, ↓reduceIte]
  have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpos : (0 : ℝ) < p := by linarith
  have hsq : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
    field_simp
    ring
  rw [hsq, div_le_div_iff₀ (sq_pos_of_pos hpm) hpos]
  nlinarith

lemma bPrime_le_one {a p : ℕ} (hp5 : 5 ≤ p) : bPrime a p ≤ 1 := by
  by_cases hnd : p ∣ a
  · unfold bPrime
    simp only [hnd, ↓reduceIte, le_rfl]
  · have h := bPrime_le_three_div hp5 hnd
    have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    have h3 : 3 / (p : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith

lemma abs_cFn_eq {a n : ℕ} (hn : n ≠ 0) :
    |cFn a n| = ∏ p ∈ n.primeFactors, bPrime a p := by
  unfold cFn
  simp only [hn, ↓reduceIte]
  rw [Finset.abs_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  unfold bPrime
  split_ifs with h
  · norm_num
  · have hpos : 0 < ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hgt : (1 : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := by
        rw [one_lt_div hpm]
        linarith
      nlinarith
    exact abs_of_pos hpos

lemma abs_cFn_one (a : ℕ) : |cFn a 1| = 1 := by
  rw [abs_cFn_eq one_ne_zero, Nat.primeFactors_one, Finset.prod_empty]

lemma abs_cFn_prime_pow {a p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    |cFn a (p ^ k)| = bPrime a p := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  rw [abs_cFn_eq hne, Nat.primeFactors_pow p (Nat.ne_of_gt hk), hp.primeFactors,
      Finset.prod_singleton]

lemma abs_cFn_mul_coprime {a m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    |cFn a (m * n)| = |cFn a m| * |cFn a n| := by
  rw [abs_cFn_eq (mul_ne_zero hm hn), abs_cFn_eq hm, abs_cFn_eq hn,
      Nat.primeFactors_mul hm hn, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]

lemma abs_cFn_three_way {a g d' e' : ℕ} (hg : g ≠ 0) (hd : d' ≠ 0) (he : e' ≠ 0)
    (hcop : Nat.Coprime d' e') :
    |cFn a (g * d')| * |cFn a (g * e')| ≤ 6 * |cFn a g| * |cFn a d'| * |cFn a e'| := by
  rw [abs_cFn_eq (mul_ne_zero hg hd), abs_cFn_eq (mul_ne_zero hg he),
      abs_cFn_eq hg, abs_cFn_eq hd, abs_cFn_eq he]
  set P := (g * d' * e').primeFactors
  have hsub_gd : (g * d').primeFactors ⊆ P := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_mul_of_dvd_left hp.2.1 e', mul_ne_zero (mul_ne_zero hg hd) he⟩
  have hsub_ge : (g * e').primeFactors ⊆ P := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    refine ⟨hp.1, ?_, mul_ne_zero (mul_ne_zero hg hd) he⟩
    have hmul : g * d' * e' = (g * e') * d' := by ring
    rw [hmul]
    exact dvd_mul_of_dvd_left hp.2.1 d'
  have hsub_g : g.primeFactors ⊆ P := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp.2.1 d') e',
      mul_ne_zero (mul_ne_zero hg hd) he⟩
  have hsub_d : d'.primeFactors ⊆ P := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp.2.1 g) e',
      mul_ne_zero (mul_ne_zero hg hd) he⟩
  have hsub_e : e'.primeFactors ⊆ P := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_mul_of_dvd_right hp.2.1 (g * d'), mul_ne_zero (mul_ne_zero hg hd) he⟩
  have rewrite_prod : ∀ S ⊆ P,
      ∏ p ∈ S, bPrime a p = ∏ p ∈ P, if p ∈ S then bPrime a p else 1 := fun S hS => by
    rw [← Finset.prod_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun hp => ⟨hS hp, hp⟩, fun h => h.2⟩
  rw [rewrite_prod _ hsub_gd, rewrite_prod _ hsub_ge,
      rewrite_prod _ hsub_g, rewrite_prod _ hsub_d, rewrite_prod _ hsub_e]
  rw [← Finset.prod_mul_distrib, mul_assoc (6 : ℝ), mul_assoc (6 : ℝ),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have h6 : (∏ p ∈ P, (if p = 2 then (3 : ℝ) else if p = 3 then 2 else 1)) ≤ 6 := by
    have hsub23 : P.filter (fun p => p = 2 ∨ p = 3) ⊆ {2, 3} := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      exact hp.2
    have hprod_eq :
        ∏ p ∈ P, (if p = 2 then (3 : ℝ) else if p = 3 then 2 else 1) =
        ∏ p ∈ P.filter (fun p => p = 2 ∨ p = 3),
          (if p = 2 then (3 : ℝ) else if p = 3 then 2 else 1) := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases h2 : p = 2
      · simp [h2]
      · by_cases h3 : p = 3
        · simp [h3]
        · simp [h2, h3]
    rw [hprod_eq]
    have hle := prod_le_prod_subset_one_le hsub23
      (fun p => if p = 2 then (3 : ℝ) else if p = 3 then 2 else 1)
      (fun p _ => by split_ifs <;> norm_num)
    have hval : ∏ p ∈ ({2, 3} : Finset ℕ),
        (if p = 2 then (3 : ℝ) else if p = 3 then 2 else 1) = 6 := by
      norm_num
    linarith
  have hterm :
      ∏ p ∈ P, (if p ∈ (g * d').primeFactors then bPrime a p else 1) *
        (if p ∈ (g * e').primeFactors then bPrime a p else 1) ≤
      ∏ p ∈ P, (if p = 2 then (3 : ℝ) else if p = 3 then 2 else 1) *
        ((if p ∈ g.primeFactors then bPrime a p else 1) *
         ((if p ∈ d'.primeFactors then bPrime a p else 1) *
          (if p ∈ e'.primeFactors then bPrime a p else 1))) := by
    refine prod_le_prod_nn P _ _ (fun p hp => ?_) (fun p hp => ?_)
    · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hb : 0 ≤ bPrime a p := bPrime_nonneg hpr
      split_ifs <;> positivity
    · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hb : 0 ≤ bPrime a p := bPrime_nonneg hpr
      have hnotboth : ¬ (p ∈ d'.primeFactors ∧ p ∈ e'.primeFactors) := fun ⟨h1, h2⟩ =>
        Finset.disjoint_left.mp (Nat.Coprime.disjoint_primeFactors hcop) h1 h2
      have hgd_iff : p ∈ (g * d').primeFactors ↔ p ∈ g.primeFactors ∨ p ∈ d'.primeFactors := by
        rw [Nat.primeFactors_mul hg hd, Finset.mem_union]
      have hge_iff : p ∈ (g * e').primeFactors ↔ p ∈ g.primeFactors ∨ p ∈ e'.primeFactors := by
        rw [Nat.primeFactors_mul hg he, Finset.mem_union]
      by_cases hpg : p ∈ g.primeFactors
      · have hgd : p ∈ (g * d').primeFactors := hgd_iff.mpr (Or.inl hpg)
        have hge : p ∈ (g * e').primeFactors := hge_iff.mpr (Or.inl hpg)
        simp only [hgd, hge, hpg, ↓reduceIte]
        by_cases hpd : p ∈ d'.primeFactors
        · have hpe : p ∉ e'.primeFactors := fun h => hnotboth ⟨hpd, h⟩
          simp only [hpd, hpe, ↓reduceIte, mul_one]
          have hfac : (1 : ℝ) ≤ if p = 2 then 3 else if p = 3 then 2 else 1 := by
            split_ifs <;> norm_num
          nlinarith [mul_nonneg hb hb]
        · by_cases hpe : p ∈ e'.primeFactors
          · simp only [hpd, hpe, ↓reduceIte, one_mul]
            have hfac : (1 : ℝ) ≤ if p = 2 then 3 else if p = 3 then 2 else 1 := by
              split_ifs <;> norm_num
            nlinarith [mul_nonneg hb hb]
          · simp only [hpd, hpe, ↓reduceIte, mul_one]
            by_cases h2 : p = 2
            · subst h2
              simp only [↓reduceIte]
              have h3 : bPrime a 2 ≤ 3 := bPrime_le_three hpr
              nlinarith
            · by_cases h3 : p = 3
              · subst h3
                simp only [h2, ↓reduceIte]
                have h2' : bPrime a 3 ≤ 2 := bPrime_three_le
                nlinarith
              · simp only [h2, h3, ↓reduceIte, one_mul]
                have hp5 : 5 ≤ p := by
                  have h2le := hpr.two_le
                  have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hpr (by decide)
                  omega
                have h1 : bPrime a p ≤ 1 := bPrime_le_one hp5
                nlinarith
      · simp only [hpg, ↓reduceIte, one_mul]
        by_cases hpd : p ∈ d'.primeFactors
        · have hpe : p ∉ e'.primeFactors := fun h => hnotboth ⟨hpd, h⟩
          have hgd : p ∈ (g * d').primeFactors := hgd_iff.mpr (Or.inr hpd)
          have hge : p ∉ (g * e').primeFactors := by rw [hge_iff]; tauto
          simp only [hgd, hge, hpd, hpe, ↓reduceIte, mul_one]
          have hfac : (1 : ℝ) ≤ if p = 2 then 3 else if p = 3 then 2 else 1 := by
            split_ifs <;> norm_num
          nlinarith
        · by_cases hpe : p ∈ e'.primeFactors
          · have hgd : p ∉ (g * d').primeFactors := by rw [hgd_iff]; tauto
            have hge : p ∈ (g * e').primeFactors := hge_iff.mpr (Or.inr hpe)
            simp only [hgd, hge, hpd, hpe, ↓reduceIte, one_mul]
            have hfac : (1 : ℝ) ≤ if p = 2 then 3 else if p = 3 then 2 else 1 := by
              split_ifs <;> norm_num
            nlinarith
          · have hgd : p ∉ (g * d').primeFactors := by rw [hgd_iff]; tauto
            have hge : p ∉ (g * e').primeFactors := by rw [hge_iff]; tauto
            simp only [hgd, hge, hpd, hpe, ↓reduceIte, mul_one]
            split_ifs <;> norm_num
  have hterm' :
      ∏ p ∈ P, (if p ∈ (g * d').primeFactors then bPrime a p else 1) *
        (if p ∈ (g * e').primeFactors then bPrime a p else 1) ≤
      (∏ p ∈ P, (if p = 2 then (3 : ℝ) else if p = 3 then 2 else 1)) *
      (∏ p ∈ P, (if p ∈ g.primeFactors then bPrime a p else 1) *
         ((if p ∈ d'.primeFactors then bPrime a p else 1) *
          (if p ∈ e'.primeFactors then bPrime a p else 1))) := by
    calc
      _ ≤ ∏ p ∈ P, (if p = 2 then (3 : ℝ) else if p = 3 then 2 else 1) *
            ((if p ∈ g.primeFactors then bPrime a p else 1) *
             ((if p ∈ d'.primeFactors then bPrime a p else 1) *
              (if p ∈ e'.primeFactors then bPrime a p else 1))) := hterm
      _ = _ := Finset.prod_mul_distrib
  have hprod_nonneg :
      0 ≤ ∏ p ∈ P, (if p ∈ g.primeFactors then bPrime a p else 1) *
        ((if p ∈ d'.primeFactors then bPrime a p else 1) *
         (if p ∈ e'.primeFactors then bPrime a p else 1)) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hb : 0 ≤ bPrime a p := bPrime_nonneg (Nat.prime_of_mem_primeFactors hp)
    split_ifs <;> positivity
  have hassoc :
      ∏ p ∈ P, (if p ∈ g.primeFactors then bPrime a p else 1) *
        ((if p ∈ d'.primeFactors then bPrime a p else 1) *
         (if p ∈ e'.primeFactors then bPrime a p else 1)) =
      ∏ p ∈ P, ((if p ∈ g.primeFactors then bPrime a p else 1) *
        (if p ∈ d'.primeFactors then bPrime a p else 1)) *
        (if p ∈ e'.primeFactors then bPrime a p else 1) :=
    Finset.prod_congr rfl fun p _ => by ring
  rw [← hassoc]
  exact le_trans hterm' (mul_le_mul_of_nonneg_right h6 hprod_nonneg)

noncomputable def phiFn (a n : ℕ) : ℝ :=
  if n = 0 then 0 else |cFn a n| * (n.divisors.card : ℝ) / Real.sqrt (n : ℝ)

lemma phiFn_nonneg (a n : ℕ) : 0 ≤ phiFn a n := by
  unfold phiFn
  split_ifs
  · exact le_rfl
  · positivity

lemma phiFn_one (a : ℕ) : phiFn a 1 = 1 := by
  unfold phiFn
  simp [abs_cFn_one]

lemma phiFn_mul_coprime {a m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    phiFn a (m * n) = phiFn a m * phiFn a n := by
  unfold phiFn
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [hmn, hm, hn, ↓reduceIte]
  rw [abs_cFn_mul_coprime hm hn hcop, card_divisors_mul_coprime hm hn hcop,
      Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  ring

lemma sum_k_plus_one_r_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) + 1) * r ^ k ≤ 2 * r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  have hkey :
      (1 - r) ^ 2 * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) + 1) * r ^ k =
      2 * r - r ^ 2 - ((N : ℝ) + 2) * r ^ (N + 1) + ((N : ℝ) + 1) * r ^ (N + 2) := by
    induction N with
    | zero =>
      simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
      push_cast
      ring
  have htail : ((N : ℝ) + 1) * r ^ (N + 2) ≤ ((N : ℝ) + 2) * r ^ (N + 1) := by
    have hpow : r ^ (N + 2) = r * r ^ (N + 1) := by ring
    rw [hpow]
    have hle1 : ((N : ℝ) + 1) * r ≤ (N : ℝ) + 2 := by nlinarith
    have hrp : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
    calc
      ((N : ℝ) + 1) * (r * r ^ (N + 1)) = (((N : ℝ) + 1) * r) * r ^ (N + 1) := by ring
      _ ≤ ((N : ℝ) + 2) * r ^ (N + 1) := mul_le_mul_of_nonneg_right hle1 hrp
  have hbound : (1 - r) ^ 2 * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) + 1) * r ^ k ≤ 2 * r := by
    rw [hkey]
    nlinarith [sq_nonneg r]
  rw [le_div_iff₀ (sq_pos_of_pos h1r)]
  linarith

lemma phiFn_prime_pow_sum_le_const {a p N : ℕ} (hp : p.Prime) :
    ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k) ≤ 72 := by
  have hrew : ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k) =
      bPrime a p * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) + 1) * (1 / Real.sqrt (p : ℝ)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    unfold phiFn
    simp only [hne, ↓reduceIte]
    rw [abs_cFn_prime_pow hp hk1]
    have hdiv : (p ^ k).divisors.card = k + 1 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    rw [hdiv, Nat.cast_add, Nat.cast_one, Nat.cast_pow, sqrt_pow_eq (p : ℝ) (Nat.cast_nonneg p) k,
        one_div_pow]
    ring
  rw [hrew]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsq2 : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num
    linarith
  set r : ℝ := 1 / Real.sqrt (p : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr34 : r ≤ 3 / 4 := by
    dsimp [r]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hr1 : r < 1 := by linarith
  have hsum := sum_k_plus_one_r_pow_le hr0 hr1 N
  have h24 : 2 * r / (1 - r) ^ 2 ≤ 24 := by
    have h1r : (1 / 4 : ℝ) ≤ 1 - r := by linarith
    have hsq : (1 / 16 : ℝ) ≤ (1 - r) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hb3 : bPrime a p ≤ 3 := bPrime_le_three hp
  have hb0 : 0 ≤ bPrime a p := bPrime_nonneg hp
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) + 1) * r ^ k :=
    Finset.sum_nonneg fun k _ => by positivity
  nlinarith

lemma phiFn_prime_pow_sum_le_good {a p N : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hnd : ¬ p ∣ a) :
    ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k) ≤ 24 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
  have hrew : ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k) =
      bPrime a p * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) + 1) * (1 / Real.sqrt (p : ℝ)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    unfold phiFn
    simp only [hne, ↓reduceIte]
    rw [abs_cFn_prime_pow hp hk1]
    have hdiv : (p ^ k).divisors.card = k + 1 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    rw [hdiv, Nat.cast_add, Nat.cast_one, Nat.cast_pow, sqrt_pow_eq (p : ℝ) (Nat.cast_nonneg p) k,
        one_div_pow]
    ring
  rw [hrew]
  have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hsq2 : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  set r : ℝ := 1 / Real.sqrt (p : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr12 : r ≤ 1 / 2 := by
    dsimp [r]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hr1 : r < 1 := by linarith
  have hsum := sum_k_plus_one_r_pow_le hr0 hr1 N
  have h8r : 2 * r / (1 - r) ^ 2 ≤ 8 * r := by
    have h1r : (1 / 2 : ℝ) ≤ 1 - r := by linarith
    have hsq : (1 / 4 : ℝ) ≤ (1 - r) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hb := bPrime_le_three_div hp5 hnd
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) + 1) * r ^ k :=
    Finset.sum_nonneg fun k _ => by positivity
  have hprod : bPrime a p * (∑ k ∈ Finset.Icc 1 N, ((k : ℝ) + 1) * r ^ k) ≤
      (3 / (p : ℝ)) * (8 * r) :=
    mul_le_mul hb (le_trans hsum h8r) hsum_nonneg (by positivity)
  have hrpow : (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) * Real.sqrt (p : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have hpos : (0 : ℝ) < p := by linarith
    calc
      (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := by norm_num
      _ = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_add hpos 1 (1 / 2)
      _ = (p : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
  calc
    _ ≤ (3 / (p : ℝ)) * (8 * (1 / Real.sqrt (p : ℝ))) := hprod
    _ = 24 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
    _ = 24 / (p : ℝ) ^ ((3 : ℝ) / 2) := by rw [hrpow]

lemma smooth_sum_phiFn_le (a M : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ S), phiFn a n ≤
    ∏ p ∈ S, (1 + ∑ k ∈ Finset.Icc 1 M, phiFn a (p ^ k)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 M).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
        imp_false, Finset.mem_singleton] at hn ⊢
      have hempty : n.primeFactors = ∅ := by
        ext p
        simp only [Finset.notMem_empty, iff_false]
        exact hn.2 p
      have hn0 : n ≠ 0 := by omega
      by_contra hne1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
      have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty p hmem
    calc
      ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)),
          phiFn a n
        ≤ ∑ n ∈ ({1} : Finset ℕ), phiFn a n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => phiFn_nonneg a n
      _ = 1 := by simp [phiFn_one]
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS]
    set A := (Finset.Icc 1 M).filter (fun n => ∀ q ∈ n.primeFactors, q ∈ insert p S)
    set B := (Finset.Icc 1 M).filter (fun n => ∀ q ∈ n.primeFactors, q ∈ S)
    let f : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ (n.factorization p))
    have hf_maps : ∀ n ∈ A, f n ∈ Finset.range (M + 1) ×ˢ B := by
      intro n hn
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      set k := n.factorization p
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ k
      have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm0 : m ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hnm
        exact hn0 hnm
      have hkle : k ≤ M := by
        have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        have hpk_le : p ^ k ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpk_dvd
        have hk2k : k < 2 ^ k := Nat.lt_two_pow_self
        omega
      have hmle : m ≤ M := by
        have hm_le_n : m ≤ n := Nat.div_le_self n (p ^ k)
        omega
      have hpndm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
      have hmS : ∀ q ∈ m.primeFactors, q ∈ S := by
        intro q hq
        have hqn : q ∈ n.primeFactors := by
          rw [Nat.mem_primeFactors] at hq ⊢
          exact ⟨hq.1, dvd_trans hq.2.1 (by rw [hnm]; exact dvd_mul_left m _), hn0⟩
        have hqins := hn.2 q hqn
        rcases Finset.mem_insert.mp hqins with rfl | hqS
        · exfalso
          exact hpndm (Nat.dvd_of_mem_primeFactors hq)
        · exact hqS
      simp only [f, Finset.mem_product, Finset.mem_range, B, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨by omega, ⟨Nat.pos_of_ne_zero hm0, hmle⟩, hmS⟩
    have hf_inj : Set.InjOn f A := by
      intro n1 _ n2 _ heq
      simp only [f, Prod.mk.injEq] at heq
      have h1 : p ^ (n1.factorization p) * (n1 / p ^ (n1.factorization p)) = n1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n1 p)
      have h2 : p ^ (n2.factorization p) * (n2 / p ^ (n2.factorization p)) = n2 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n2 p)
      calc
        n1 = p ^ (n1.factorization p) * (n1 / p ^ (n1.factorization p)) := h1.symm
        _ = p ^ (n2.factorization p) * (n2 / p ^ (n2.factorization p)) := by rw [heq.2, heq.1]
        _ = n2 := h2
    have hphi_eq : ∀ n ∈ A, phiFn a n = phiFn a (p ^ (f n).1) * phiFn a (f n).2 := by
      intro n hn
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      set k := n.factorization p
      set m := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm0 : m ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hnm
        exact hn0 hnm
      have hpndm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
      have hcop : Nat.Coprime (p ^ k) m :=
        (hp.coprime_iff_not_dvd.mpr hpndm).pow_left k
      change phiFn a n = phiFn a (p ^ k) * phiFn a m
      conv_lhs => rw [hnm]
      exact phiFn_mul_coprime (pow_ne_zero k hp.ne_zero) hm0 hcop
    have hsum_le :
        ∑ n ∈ A, phiFn a n ≤
        ∑ x ∈ Finset.range (M + 1) ×ˢ B, phiFn a (p ^ x.1) * phiFn a x.2 := by
      calc
        ∑ n ∈ A, phiFn a n
          = ∑ n ∈ A, phiFn a (p ^ (f n).1) * phiFn a (f n).2 := Finset.sum_congr rfl hphi_eq
        _ = ∑ x ∈ A.image f, phiFn a (p ^ x.1) * phiFn a x.2 :=
            (Finset.sum_image (f := fun x : ℕ × ℕ => phiFn a (p ^ x.1) * phiFn a x.2)
              (fun x hx y hy hxy => hf_inj hx hy hxy)).symm
        _ ≤ ∑ x ∈ Finset.range (M + 1) ×ˢ B, phiFn a (p ^ x.1) * phiFn a x.2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ =>
              mul_nonneg (phiFn_nonneg a _) (phiFn_nonneg a _))
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
            exact hf_maps n hn
    have hprod_sum :
        ∑ x ∈ Finset.range (M + 1) ×ˢ B, phiFn a (p ^ x.1) * phiFn a x.2 =
        (1 + ∑ k ∈ Finset.Icc 1 M, phiFn a (p ^ k)) * ∑ m ∈ B, phiFn a m := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      congr 1
      have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      have h0not : 0 ∉ Finset.Icc 1 M := by simp
      rw [hrange, Finset.sum_insert h0not, pow_zero, phiFn_one]
    have hfac_nonneg : 0 ≤ 1 + ∑ k ∈ Finset.Icc 1 M, phiFn a (p ^ k) := by
      have : 0 ≤ ∑ k ∈ Finset.Icc 1 M, phiFn a (p ^ k) :=
        Finset.sum_nonneg fun k _ => phiFn_nonneg a _
      linarith
    calc
      ∑ n ∈ A, phiFn a n
        ≤ (1 + ∑ k ∈ Finset.Icc 1 M, phiFn a (p ^ k)) * ∑ m ∈ B, phiFn a m := by
          rw [← hprod_sum]; exact hsum_le
      _ ≤ (1 + ∑ k ∈ Finset.Icc 1 M, phiFn a (p ^ k)) *
          ∏ q ∈ S, (1 + ∑ k ∈ Finset.Icc 1 M, phiFn a (q ^ k)) :=
          mul_le_mul_of_nonneg_left (ih hS') hfac_nonneg

lemma summable_phiFn {a : ℕ} (ha : 1 ≤ a) : Summable (phiFn a) := by
  have hs32 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    have h := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < (3 : ℝ) / 2)
    simpa [one_div] using h
  set Z32 : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)
  set C : ℝ := (73 : ℝ) ^ (2 + a.primeFactors.card) * Real.exp (24 * Z32)
  refine summable_of_sum_range_le (c := C) (fun n => phiFn_nonneg a n) fun N => ?_
  have hrange : ∑ n ∈ Finset.range N, phiFn a n ≤ ∑ n ∈ Finset.Icc 1 N, phiFn a n := by
    cases N with
    | zero => simp
    | succ m =>
      have h1 : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0 : 0 ∉ Finset.Icc 1 m := by simp
      rw [h1, Finset.sum_insert h0]
      have hphi0 : phiFn a 0 = 0 := by simp [phiFn]
      rw [hphi0, zero_add]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => phiFn_nonneg a n)
      intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      omega
  set P := (Finset.Icc 1 N).filter Nat.Prime
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hfilt : (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ P) = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, P, and_iff_left_iff_imp]
    intro hn p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hpd
    exact ⟨⟨hpr.one_le, by omega⟩, hpr⟩
  have heuler := smooth_sum_phiFn_le a N P hP_prime
  rw [hfilt] at heuler
  set Pbad := P.filter (fun p => p ≤ 3 ∨ p ∣ a)
  set Pgood := P.filter (fun p => ¬ (p ≤ 3 ∨ p ∣ a))
  have hsplit : ∏ p ∈ P, (1 + ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k)) =
      (∏ p ∈ Pbad, (1 + ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k))) *
      (∏ p ∈ Pgood, (1 + ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k))) := by
    exact (Finset.prod_filter_mul_prod_filter_not P (fun p => p ≤ 3 ∨ p ∣ a) _).symm
  have hbad_le : ∏ p ∈ Pbad, (1 + ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k)) ≤
      (73 : ℝ) ^ (2 + a.primeFactors.card) := by
    have h1 : ∏ p ∈ Pbad, (1 + ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k)) ≤
        ∏ _p ∈ Pbad, (73 : ℝ) := by
      refine prod_le_prod_nn Pbad _ _ (fun p _ => ?_) (fun p hp => ?_)
      · have : 0 ≤ ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k) :=
          Finset.sum_nonneg fun k _ => phiFn_nonneg a _
        linarith
      · have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        linarith [phiFn_prime_pow_sum_le_const (a := a) (N := N) hpr]
    rw [Finset.prod_const] at h1
    have hsub_bad : Pbad ⊆ ({2, 3} : Finset ℕ) ∪ a.primeFactors := by
      intro p hp
      simp only [Pbad, P, Finset.mem_filter, Finset.mem_Icc] at hp
      have hpr : p.Prime := hp.1.2
      rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.mem_primeFactors]
      rcases hp.2 with h3 | hdvd
      · left
        have h2 := hpr.two_le
        omega
      · right
        exact ⟨hpr, hdvd, by omega⟩
    have hcard : Pbad.card ≤ 2 + a.primeFactors.card := by
      calc
        Pbad.card ≤ (({2, 3} : Finset ℕ) ∪ a.primeFactors).card := Finset.card_le_card hsub_bad
        _ ≤ ({2, 3} : Finset ℕ).card + a.primeFactors.card := Finset.card_union_le _ _
        _ = 2 + a.primeFactors.card := by norm_num
    have hpow_le : (73 : ℝ) ^ Pbad.card ≤ (73 : ℝ) ^ (2 + a.primeFactors.card) :=
      pow_le_pow_right₀ (by norm_num) hcard
    exact le_trans h1 hpow_le
  have hgood_le : ∏ p ∈ Pgood, (1 + ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k)) ≤
      Real.exp (24 * Z32) := by
    have h1 : ∏ p ∈ Pgood, (1 + ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k)) ≤
        ∏ p ∈ Pgood, Real.exp (24 / (p : ℝ) ^ ((3 : ℝ) / 2)) := by
      refine prod_le_prod_nn Pgood _ _ (fun p _ => ?_) (fun p hp => ?_)
      · have : 0 ≤ ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k) :=
          Finset.sum_nonneg fun k _ => phiFn_nonneg a _
        linarith
      · simp only [Pgood, P, Finset.mem_filter, Finset.mem_Icc, not_or] at hp
        have hpr : p.Prime := hp.1.2
        have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hpr (by decide)
        have hp5 : 5 ≤ p := by omega
        have hnd : ¬ p ∣ a := hp.2.2
        have hsum_good := phiFn_prime_pow_sum_le_good (N := N) hpr hp5 hnd
        have hexp := Real.add_one_le_exp (24 / (p : ℝ) ^ ((3 : ℝ) / 2))
        linarith
    rw [← Real.exp_sum] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have hsum_eq : ∑ p ∈ Pgood, (24 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) =
        24 * ∑ p ∈ Pgood, (1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsum_eq]
    have hle_tsum : ∑ p ∈ Pgood, (1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) ≤ Z32 :=
      hs32.sum_le_tsum Pgood (fun n _ => by positivity)
    linarith
  have hgood_nn : 0 ≤ ∏ p ∈ Pgood, (1 + ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k)) :=
    Finset.prod_nonneg fun p _ => by
      have : 0 ≤ ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k) :=
        Finset.sum_nonneg fun k _ => phiFn_nonneg a _
      linarith
  calc
    ∑ n ∈ Finset.range N, phiFn a n
      ≤ ∑ n ∈ Finset.Icc 1 N, phiFn a n := hrange
    _ ≤ ∏ p ∈ P, (1 + ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k)) := heuler
    _ = (∏ p ∈ Pbad, (1 + ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k))) *
        (∏ p ∈ Pgood, (1 + ∑ k ∈ Finset.Icc 1 N, phiFn a (p ^ k))) := hsplit
    _ ≤ C := mul_le_mul hbad_le hgood_le hgood_nn (by positivity)

noncomputable def LFn (d e : ℕ) (z : ℕ × ℕ) : ℝ :=
  let u := z.1
  let v := z.2
  let g : ℝ := Nat.gcd (d * u ^ 2) (e * v ^ 2)
  let rho := (6 / Real.pi ^ 2) * ∏ q ∈ (u * v).primeFactors, (q : ℝ) / ((q : ℝ) + 1)
  if 0 < u ∧ 0 < v ∧ Nat.Coprime u v then
    muFn u * muFn v * rho * g * Real.sqrt g / ((d : ℝ) * e * u ^ 2 * v ^ 2)
  else 0

def sqCeil (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors, p ^ ((k.factorization p + 1) / 2)

lemma sqCeil_pos {k : ℕ} : 0 < sqCeil k := by
  unfold sqCeil
  exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

lemma factorization_prod_prime_pow (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (e : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ S, q ^ (e q)).factorization p = if p ∈ S then e p else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hqS ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hprod_ne : (∏ r ∈ S, r ^ e r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr => pow_ne_zero _ (hS' r hr).ne_zero
    rw [Finset.prod_insert hqS, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hprod_ne,
        Finsupp.add_apply, ih hS', Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        hq.factorization, Finsupp.single_apply]
    by_cases hpq : q = p
    · subst hpq
      simp [hqS]
    · have hpq' : p ≠ q := Ne.symm hpq
      simp [hpq, hpq']

lemma dvd_sqCeil_sq {k : ℕ} (hk : 1 ≤ k) : k ∣ (sqCeil k) ^ 2 := by
  have hk0 : k ≠ 0 := by omega
  have hsq0 : (sqCeil k) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.ne_of_gt sqCeil_pos)
  rw [← Nat.factorization_le_iff_dvd hk0 hsq0]
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  unfold sqCeil
  rw [factorization_prod_prime_pow k.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq)]
  by_cases hp : p ∈ k.primeFactors
  · simp only [hp, ↓reduceIte]
    omega
  · have h0 : k.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hp
    rw [h0]
    exact Nat.zero_le _

lemma sqCeil_dvd_of_dvd_sq {k u : ℕ} (hk : 1 ≤ k) (hu : 1 ≤ u) (hdvd : k ∣ u ^ 2) :
    sqCeil k ∣ u := by
  have hk0 : k ≠ 0 := by omega
  have hu0 : u ≠ 0 := by omega
  have hsc0 : sqCeil k ≠ 0 := Nat.ne_of_gt sqCeil_pos
  have hfac := (Nat.factorization_le_iff_dvd hk0 (pow_ne_zero 2 hu0)).mpr hdvd
  rw [← Nat.factorization_le_iff_dvd hsc0 hu0]
  intro p
  unfold sqCeil
  rw [factorization_prod_prime_pow k.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq)]
  by_cases hp : p ∈ k.primeFactors
  · simp only [hp, ↓reduceIte]
    have hp_le := hfac p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp_le
    omega
  · simp only [hp, ↓reduceIte]
    exact Nat.zero_le _

lemma tsum_inv_sq_summable : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
  have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  exact h

lemma sum_div_sq_of_dvd {k : ℕ} (hk : 1 ≤ k) (S : Finset ℕ) :
    ∑ u ∈ S.filter (fun u => 0 < u ∧ k ∣ u ^ 2),
      ((k : ℝ) * Real.sqrt (k : ℝ)) / ((u : ℝ) ^ 2) ≤
    Real.sqrt (k : ℝ) * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) ^ 2) := by
  set m := sqCeil k
  have hm_pos : 0 < m := sqCeil_pos
  have hk_le_msq : (k : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hd : k ∣ m ^ 2 := dvd_sqCeil_sq hk
    exact_mod_cast Nat.le_of_dvd (pow_pos hm_pos 2) hd
  set A := S.filter (fun u => 0 < u ∧ k ∣ u ^ 2)
  have hsub : ∀ u ∈ A, m ∣ u := fun u hu => by
    simp only [A, Finset.mem_filter] at hu
    exact sqCeil_dvd_of_dvd_sq hk hu.2.1 hu.2.2
  have hterm : ∀ u ∈ A,
      ((k : ℝ) * Real.sqrt (k : ℝ)) / ((u : ℝ) ^ 2) ≤
      Real.sqrt (k : ℝ) * ((1 : ℝ) / (((u / m : ℕ) : ℝ) ^ 2)) := by
    intro u hu
    have hmdvd : m ∣ u := hsub u hu
    have hu_eq : u = m * (u / m) := (Nat.mul_div_cancel' hmdvd).symm
    have hupos : 0 < u := (Finset.mem_filter.mp hu).2.1
    have hqpos : 0 < u / m := Nat.div_pos (Nat.le_of_dvd hupos hmdvd) hm_pos
    have hu_cast : (u : ℝ) = (m : ℝ) * ((u / m : ℕ) : ℝ) := by exact_mod_cast hu_eq
    have hq_r : (0 : ℝ) < ((u / m : ℕ) : ℝ) := by exact_mod_cast hqpos
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    rw [hu_cast, mul_pow]
    have hden_pos : (0 : ℝ) < (m : ℝ) ^ 2 * ((u / m : ℕ) : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hden_pos]
    have hrew : Real.sqrt (k : ℝ) * (1 / ((u / m : ℕ) : ℝ) ^ 2) * ((m : ℝ) ^ 2 * ((u / m : ℕ) : ℝ) ^ 2) =
        (m : ℝ) ^ 2 * Real.sqrt (k : ℝ) := by
      field_simp
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hk_le_msq (Real.sqrt_nonneg _)
  have hinj : Set.InjOn (fun u => u / m) A := by
    intro u1 hu1 u2 hu2 heq
    dsimp only at heq
    have h1 := Nat.mul_div_cancel' (hsub u1 hu1)
    have h2 := Nat.mul_div_cancel' (hsub u2 hu2)
    calc
      u1 = m * (u1 / m) := h1.symm
      _ = m * (u2 / m) := by rw [heq]
      _ = u2 := h2
  calc
    ∑ u ∈ A, ((k : ℝ) * Real.sqrt (k : ℝ)) / ((u : ℝ) ^ 2)
      ≤ ∑ u ∈ A, Real.sqrt (k : ℝ) * ((1 : ℝ) / (((u / m : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = Real.sqrt (k : ℝ) * ∑ u ∈ A, (1 : ℝ) / (((u / m : ℕ) : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ = Real.sqrt (k : ℝ) * ∑ q ∈ A.image (fun u => u / m), (1 : ℝ) / ((q : ℝ) ^ 2) := by
        congr 1
        exact (Finset.sum_image (f := fun q : ℕ => (1 : ℝ) / ((q : ℝ) ^ 2))
          (fun x hx y hy hxy => hinj hx hy hxy)).symm
    _ ≤ Real.sqrt (k : ℝ) * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact tsum_inv_sq_summable.sum_le_tsum _ (fun n _ => by positivity)

lemma gcd_mul_sq_le {d' e' u v : ℕ} (hd : 0 < d') (he : 0 < e') (hu : 0 < u) (hv : 0 < v)
    (hde : Nat.Coprime d' e') (huv : Nat.Coprime u v) :
    Nat.gcd (d' * u ^ 2) (e' * v ^ 2) ≤ Nat.gcd (u ^ 2) e' * Nat.gcd d' (v ^ 2) := by
  have hlhs_pos : 0 < Nat.gcd (d' * u ^ 2) (e' * v ^ 2) :=
    Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hd (pow_pos hu 2))
  have hrhs_pos : 0 < Nat.gcd (u ^ 2) e' * Nat.gcd d' (v ^ 2) :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_right _ he) (Nat.gcd_pos_of_pos_left _ hd)
  refine Nat.le_of_dvd hrhs_pos ?_
  rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hlhs_pos) (Nat.ne_of_gt hrhs_pos)]
  intro p
  have h1 : (Nat.gcd (d' * u ^ 2) (e' * v ^ 2)).factorization p =
      min ((d' * u ^ 2).factorization p) ((e' * v ^ 2).factorization p) := by
    rw [Nat.factorization_gcd (Nat.ne_of_gt (Nat.mul_pos hd (pow_pos hu 2)))
        (Nat.ne_of_gt (Nat.mul_pos he (pow_pos hv 2)))]
    rfl
  have h2 : (Nat.gcd (u ^ 2) e' * Nat.gcd d' (v ^ 2)).factorization p =
      min ((u ^ 2).factorization p) (e'.factorization p) +
      min (d'.factorization p) ((v ^ 2).factorization p) := by
    rw [Nat.factorization_mul (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ he))
        (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hd)), Finsupp.add_apply,
        Nat.factorization_gcd (Nat.ne_of_gt (pow_pos hu 2)) (Nat.ne_of_gt he),
        Nat.factorization_gcd (Nat.ne_of_gt hd) (Nat.ne_of_gt (pow_pos hv 2))]
    rfl
  rw [h1, h2, Nat.factorization_mul (Nat.ne_of_gt hd) (Nat.ne_of_gt (pow_pos hu 2)),
      Nat.factorization_mul (Nat.ne_of_gt he) (Nat.ne_of_gt (pow_pos hv 2)),
      Finsupp.add_apply, Finsupp.add_apply]
  have hde_disj : d'.factorization p = 0 ∨ e'.factorization p = 0 := by
    by_contra h
    push Not at h
    have hp1 : p ∈ d'.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.1
    have hp2 : p ∈ e'.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.2
    exact Finset.disjoint_left.mp (Nat.Coprime.disjoint_primeFactors hde) hp1 hp2
  have huv_disj : (u ^ 2).factorization p = 0 ∨ (v ^ 2).factorization p = 0 := by
    by_contra h
    push Not at h
    have huv2 : Nat.Coprime (u ^ 2) (v ^ 2) := (huv.pow_left 2).pow_right 2
    have hp1 : p ∈ (u ^ 2).primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.1
    have hp2 : p ∈ (v ^ 2).primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.2
    exact Finset.disjoint_left.mp (Nat.Coprime.disjoint_primeFactors huv2) hp1 hp2
  rcases hde_disj with hd0 | he0 <;> rcases huv_disj with hu0 | hv0 <;> omega

lemma summable_and_tsum_abs_LFn_le {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    let g0 := Nat.gcd d e
    let d' := d / g0
    let e' := e / g0
    let Z2 := ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) ^ 2)
    Summable (fun z : ℕ × ℕ => |LFn d e z|) ∧
    ∑' z : ℕ × ℕ, |LFn d e z| ≤
      Z2 ^ 2 * (d'.divisors.card : ℝ) * (e'.divisors.card : ℝ) /
        (Real.sqrt (g0 : ℝ) * Real.sqrt (d' : ℝ) * Real.sqrt (e' : ℝ)) := by
  intro g0 d' e' Z2
  have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_left e (by omega)
  have hd_eq : d = g0 * d' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)).symm
  have he_eq : e = g0 * e' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
  have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d e)) hg0_pos
  have he'_pos : 0 < e' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d e)) hg0_pos
  have hcop_de : Nat.Coprime d' e' := Nat.coprime_div_gcd_div_gcd hg0_pos
  have hpi : 6 / Real.pi ^ 2 ≤ 1 := by
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [div_le_one (by positivity)]
    nlinarith
  have hfin_bound : ∀ F : Finset (ℕ × ℕ),
      ∑ z ∈ F, |LFn d e z| ≤
      Z2 ^ 2 * (d'.divisors.card : ℝ) * (e'.divisors.card : ℝ) /
        (Real.sqrt (g0 : ℝ) * Real.sqrt (d' : ℝ) * Real.sqrt (e' : ℝ)) := by
    intro F
    set U := F.image Prod.fst
    set V := F.image Prod.snd
    have hFsub : F ⊆ U ×ˢ V := fun z hz =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
    have hpoint : ∀ z ∈ F,
        |LFn d e z| ≤
        if 0 < z.1 ∧ 0 < z.2 ∧ Nat.Coprime z.1 z.2 then
          ((g0 : ℝ) * Real.sqrt (g0 : ℝ) / ((d : ℝ) * (e : ℝ))) *
          (∑ k1 ∈ e'.divisors, if k1 ∣ z.1 ^ 2 then
            ((k1 : ℝ) * Real.sqrt (k1 : ℝ)) / ((z.1 : ℝ) ^ 2) else 0) *
          (∑ k2 ∈ d'.divisors, if k2 ∣ z.2 ^ 2 then
            ((k2 : ℝ) * Real.sqrt (k2 : ℝ)) / ((z.2 : ℝ) ^ 2) else 0)
        else 0 := by
      intro z _
      unfold LFn
      dsimp only
      split_ifs with h
      · rcases h with ⟨hu, hv, huv⟩
        have hmu : |muFn z.1 * muFn z.2| ≤ 1 := by
          unfold muFn
          rw [abs_mul]
          have h1 := abs_moebius_le_one z.1
          have h2 := abs_moebius_le_one z.2
          nlinarith [abs_nonneg (ArithmeticFunction.moebius z.1 : ℝ),
                     abs_nonneg (ArithmeticFunction.moebius z.2 : ℝ)]
        have hrho_nn : 0 ≤ (6 / Real.pi ^ 2) *
            ∏ q ∈ (z.1 * z.2).primeFactors, (q : ℝ) / ((q : ℝ) + 1) := by
          refine mul_nonneg (by positivity) (Finset.prod_nonneg fun q _ => by positivity)
        have hrho_le : (6 / Real.pi ^ 2) *
            ∏ q ∈ (z.1 * z.2).primeFactors, (q : ℝ) / ((q : ℝ) + 1) ≤ 1 := by
          have hprod : ∏ q ∈ (z.1 * z.2).primeFactors, (q : ℝ) / ((q : ℝ) + 1) ≤ 1 := by
            refine prod_le_one_nn _ _ (fun q _ => by positivity) (fun q _ => ?_)
            rw [div_le_one (by positivity)]
            linarith
          have h6nn : (0 : ℝ) ≤ 6 / Real.pi ^ 2 := by positivity
          have hpnn : 0 ≤ ∏ q ∈ (z.1 * z.2).primeFactors, (q : ℝ) / ((q : ℝ) + 1) :=
            Finset.prod_nonneg fun q _ => by positivity
          nlinarith
        set g : ℕ := Nat.gcd (d * z.1 ^ 2) (e * z.2 ^ 2)
        have hcoeff_le : |muFn z.1 * muFn z.2 *
            ((6 / Real.pi ^ 2) * ∏ q ∈ (z.1 * z.2).primeFactors, (q : ℝ) / ((q : ℝ) + 1))| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hrho_nn]
          nlinarith [abs_nonneg (muFn z.1 * muFn z.2)]
        have habs_val :
            |muFn z.1 * muFn z.2 *
              ((6 / Real.pi ^ 2) * ∏ q ∈ (z.1 * z.2).primeFactors, (q : ℝ) / ((q : ℝ) + 1)) *
              (g : ℝ) * Real.sqrt (g : ℝ) / ((d : ℝ) * e * z.1 ^ 2 * z.2 ^ 2)| ≤
            (g : ℝ) * Real.sqrt (g : ℝ) / ((d : ℝ) * e * z.1 ^ 2 * z.2 ^ 2) := by
          rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) * e * z.1 ^ 2 * z.2 ^ 2)]
          have hrew_num : muFn z.1 * muFn z.2 *
              ((6 / Real.pi ^ 2) * ∏ q ∈ (z.1 * z.2).primeFactors, (q : ℝ) / ((q : ℝ) + 1)) *
              (g : ℝ) * Real.sqrt (g : ℝ) =
              (muFn z.1 * muFn z.2 *
                ((6 / Real.pi ^ 2) * ∏ q ∈ (z.1 * z.2).primeFactors, (q : ℝ) / ((q : ℝ) + 1))) *
              ((g : ℝ) * Real.sqrt (g : ℝ)) := by ring
          rw [hrew_num, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (g : ℝ) * Real.sqrt (g : ℝ))]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hnn : 0 ≤ (g : ℝ) * Real.sqrt (g : ℝ) := by positivity
          nlinarith
        set k1 := Nat.gcd (z.1 ^ 2) e'
        set k2 := Nat.gcd d' (z.2 ^ 2)
        have hg_le_nat : g ≤ g0 * k1 * k2 := by
          dsimp [g, k1, k2]
          conv_lhs => rw [hd_eq, he_eq, mul_assoc g0 d', mul_assoc g0 e', Nat.gcd_mul_left]
          rw [mul_assoc g0]
          exact Nat.mul_le_mul_left g0 (gcd_mul_sq_le hd'_pos he'_pos hu hv hcop_de huv)
        have hg_le : (g : ℝ) ≤ (g0 : ℝ) * (k1 : ℝ) * (k2 : ℝ) := by exact_mod_cast hg_le_nat
        have hg_sq_le : (g : ℝ) * Real.sqrt (g : ℝ) ≤
            ((g0 : ℝ) * Real.sqrt (g0 : ℝ)) *
            ((k1 : ℝ) * Real.sqrt (k1 : ℝ)) *
            ((k2 : ℝ) * Real.sqrt (k2 : ℝ)) := by
          have hrt : Real.sqrt (g : ℝ) ≤
              Real.sqrt (g0 : ℝ) * Real.sqrt (k1 : ℝ) * Real.sqrt (k2 : ℝ) := by
            calc
              Real.sqrt (g : ℝ) ≤ Real.sqrt ((g0 : ℝ) * (k1 : ℝ) * (k2 : ℝ)) :=
                Real.sqrt_le_sqrt hg_le
              _ = Real.sqrt ((g0 : ℝ) * (k1 : ℝ)) * Real.sqrt (k2 : ℝ) :=
                Real.sqrt_mul (by positivity) _
              _ = Real.sqrt (g0 : ℝ) * Real.sqrt (k1 : ℝ) * Real.sqrt (k2 : ℝ) := by
                rw [Real.sqrt_mul (Nat.cast_nonneg g0)]
          have h1 := mul_le_mul hg_le hrt (Real.sqrt_nonneg _) (by positivity)
          linarith [show ((g0 : ℝ) * (k1 : ℝ) * (k2 : ℝ)) *
              (Real.sqrt (g0 : ℝ) * Real.sqrt (k1 : ℝ) * Real.sqrt (k2 : ℝ)) =
              ((g0 : ℝ) * Real.sqrt (g0 : ℝ)) *
              ((k1 : ℝ) * Real.sqrt (k1 : ℝ)) *
              ((k2 : ℝ) * Real.sqrt (k2 : ℝ)) by ring]
        have hk1_mem : k1 ∈ e'.divisors :=
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, Nat.ne_of_gt he'_pos⟩
        have hk2_mem : k2 ∈ d'.divisors :=
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, Nat.ne_of_gt hd'_pos⟩
        have hk1_sum : ((k1 : ℝ) * Real.sqrt (k1 : ℝ)) / ((z.1 : ℝ) ^ 2) ≤
            ∑ k ∈ e'.divisors, if k ∣ z.1 ^ 2 then
              ((k : ℝ) * Real.sqrt (k : ℝ)) / ((z.1 : ℝ) ^ 2) else 0 := by
          have hle := Finset.single_le_sum (f := fun k => if k ∣ z.1 ^ 2 then
              ((k : ℝ) * Real.sqrt (k : ℝ)) / ((z.1 : ℝ) ^ 2) else 0)
            (fun k _ => by split_ifs <;> positivity) hk1_mem
          have hdvd1 : k1 ∣ z.1 ^ 2 := Nat.gcd_dvd_left (z.1 ^ 2) e'
          simp only [hdvd1, ↓reduceIte] at hle
          exact hle
        have hk2_sum : ((k2 : ℝ) * Real.sqrt (k2 : ℝ)) / ((z.2 : ℝ) ^ 2) ≤
            ∑ k ∈ d'.divisors, if k ∣ z.2 ^ 2 then
              ((k : ℝ) * Real.sqrt (k : ℝ)) / ((z.2 : ℝ) ^ 2) else 0 := by
          have hle := Finset.single_le_sum (f := fun k => if k ∣ z.2 ^ 2 then
              ((k : ℝ) * Real.sqrt (k : ℝ)) / ((z.2 : ℝ) ^ 2) else 0)
            (fun k _ => by split_ifs <;> positivity) hk2_mem
          have hdvd2 : k2 ∣ z.2 ^ 2 := Nat.gcd_dvd_right d' (z.2 ^ 2)
          simp only [hdvd2, ↓reduceIte] at hle
          exact hle
        have hstep1 : (g : ℝ) * Real.sqrt (g : ℝ) / ((d : ℝ) * e * z.1 ^ 2 * z.2 ^ 2) ≤
            ((g0 : ℝ) * Real.sqrt (g0 : ℝ) / ((d : ℝ) * (e : ℝ))) *
            (((k1 : ℝ) * Real.sqrt (k1 : ℝ)) / ((z.1 : ℝ) ^ 2)) *
            (((k2 : ℝ) * Real.sqrt (k2 : ℝ)) / ((z.2 : ℝ) ^ 2)) := by
          have hrew : ((g0 : ℝ) * Real.sqrt (g0 : ℝ) / ((d : ℝ) * (e : ℝ))) *
              (((k1 : ℝ) * Real.sqrt (k1 : ℝ)) / ((z.1 : ℝ) ^ 2)) *
              (((k2 : ℝ) * Real.sqrt (k2 : ℝ)) / ((z.2 : ℝ) ^ 2)) =
              (((g0 : ℝ) * Real.sqrt (g0 : ℝ)) *
               ((k1 : ℝ) * Real.sqrt (k1 : ℝ)) *
               ((k2 : ℝ) * Real.sqrt (k2 : ℝ))) / ((d : ℝ) * e * z.1 ^ 2 * z.2 ^ 2) := by
            ring
          rw [hrew]
          exact div_le_div_of_nonneg_right hg_sq_le (by positivity)
        have hstep2 :
            ((g0 : ℝ) * Real.sqrt (g0 : ℝ) / ((d : ℝ) * (e : ℝ))) *
            (((k1 : ℝ) * Real.sqrt (k1 : ℝ)) / ((z.1 : ℝ) ^ 2)) *
            (((k2 : ℝ) * Real.sqrt (k2 : ℝ)) / ((z.2 : ℝ) ^ 2)) ≤
            ((g0 : ℝ) * Real.sqrt (g0 : ℝ) / ((d : ℝ) * (e : ℝ))) *
            (∑ k ∈ e'.divisors, if k ∣ z.1 ^ 2 then
              ((k : ℝ) * Real.sqrt (k : ℝ)) / ((z.1 : ℝ) ^ 2) else 0) *
            (∑ k ∈ d'.divisors, if k ∣ z.2 ^ 2 then
              ((k : ℝ) * Real.sqrt (k : ℝ)) / ((z.2 : ℝ) ^ 2) else 0) := by
          have h12 : ((g0 : ℝ) * Real.sqrt (g0 : ℝ) / ((d : ℝ) * (e : ℝ))) *
              (((k1 : ℝ) * Real.sqrt (k1 : ℝ)) / ((z.1 : ℝ) ^ 2)) ≤
              ((g0 : ℝ) * Real.sqrt (g0 : ℝ) / ((d : ℝ) * (e : ℝ))) *
              (∑ k ∈ e'.divisors, if k ∣ z.1 ^ 2 then
                ((k : ℝ) * Real.sqrt (k : ℝ)) / ((z.1 : ℝ) ^ 2) else 0) :=
            mul_le_mul_of_nonneg_left hk1_sum (by positivity)
          exact mul_le_mul h12 hk2_sum (by positivity) (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun k _ => by split_ifs <;> positivity))
        exact le_trans habs_val (le_trans hstep1 hstep2)
      · simp
    let fU : ℕ → ℝ := fun u => if 0 < u then ∑ k1 ∈ e'.divisors, if k1 ∣ u ^ 2 then
      ((k1 : ℝ) * Real.sqrt (k1 : ℝ)) / ((u : ℝ) ^ 2) else 0 else 0
    let fV : ℕ → ℝ := fun v => if 0 < v then ∑ k2 ∈ d'.divisors, if k2 ∣ v ^ 2 then
      ((k2 : ℝ) * Real.sqrt (k2 : ℝ)) / ((v : ℝ) ^ 2) else 0 else 0
    have hfU_nn : ∀ u, 0 ≤ fU u := fun u => by
      dsimp [fU]; split_ifs
      · exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
      · exact le_rfl
    have hfV_nn : ∀ v, 0 ≤ fV v := fun v => by
      dsimp [fV]; split_ifs
      · exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
      · exact le_rfl
    set c0 : ℝ := (g0 : ℝ) * Real.sqrt (g0 : ℝ) / ((d : ℝ) * (e : ℝ))
    have hc0_nn : 0 ≤ c0 := by dsimp [c0]; positivity
    have hsum1 : ∑ z ∈ F, |LFn d e z| ≤ c0 * (∑ u ∈ U, fU u) * (∑ v ∈ V, fV v) := by
      have hle_UV : ∑ z ∈ F, |LFn d e z| ≤ ∑ z ∈ U ×ˢ V, c0 * fU z.1 * fV z.2 := by
        refine le_trans (Finset.sum_le_sum fun z hz => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg hFsub fun z _ _ =>
            mul_nonneg (mul_nonneg hc0_nn (hfU_nn z.1)) (hfV_nn z.2))
        refine le_trans (hpoint z hz) ?_
        split_ifs with h
        · dsimp [c0, fU, fV]
          simp only [h.1, h.2.1, ↓reduceIte, le_rfl]
        · exact mul_nonneg (mul_nonneg hc0_nn (hfU_nn z.1)) (hfV_nn z.2)
      refine le_trans hle_UV (le_of_eq ?_)
      rw [Finset.sum_product]
      have h1 : ∀ u ∈ U, ∑ v ∈ V, c0 * fU u * fV v = (c0 * fU u) * ∑ v ∈ V, fV v :=
        fun u _ => (Finset.mul_sum V fV (c0 * fU u)).symm
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum]
    have hZ2_nn : 0 ≤ Z2 := tsum_nonneg fun n => by positivity
    have hU_le : ∑ u ∈ U, fU u ≤ (e'.divisors.card : ℝ) * Real.sqrt (e' : ℝ) * Z2 := by
      have hswap : ∑ u ∈ U, fU u =
          ∑ k1 ∈ e'.divisors, ∑ u ∈ U.filter (fun u => 0 < u ∧ k1 ∣ u ^ 2),
            ((k1 : ℝ) * Real.sqrt (k1 : ℝ)) / ((u : ℝ) ^ 2) := by
        calc
          ∑ u ∈ U, fU u = ∑ u ∈ U, ∑ k1 ∈ e'.divisors, if 0 < u ∧ k1 ∣ u ^ 2 then
                ((k1 : ℝ) * Real.sqrt (k1 : ℝ)) / ((u : ℝ) ^ 2) else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              dsimp [fU]
              by_cases hu : 0 < u
              · simp only [hu, ↓reduceIte, true_and]
              · simp only [hu, ↓reduceIte, false_and, Finset.sum_const_zero]
          _ = ∑ k1 ∈ e'.divisors, ∑ u ∈ U, if 0 < u ∧ k1 ∣ u ^ 2 then
                ((k1 : ℝ) * Real.sqrt (k1 : ℝ)) / ((u : ℝ) ^ 2) else 0 := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun k1 _ => ?_
              rw [Finset.sum_filter]
      rw [hswap]
      calc
        ∑ k1 ∈ e'.divisors, ∑ u ∈ U.filter (fun u => 0 < u ∧ k1 ∣ u ^ 2),
            ((k1 : ℝ) * Real.sqrt (k1 : ℝ)) / ((u : ℝ) ^ 2)
          ≤ ∑ k1 ∈ e'.divisors, Real.sqrt (k1 : ℝ) * Z2 := by
            refine Finset.sum_le_sum fun k1 hk1 => ?_
            exact sum_div_sq_of_dvd (Nat.pos_of_mem_divisors hk1) U
        _ ≤ ∑ _k1 ∈ e'.divisors, Real.sqrt (e' : ℝ) * Z2 := by
            refine Finset.sum_le_sum fun k1 hk1 => ?_
            have hk1_le : (k1 : ℝ) ≤ (e' : ℝ) :=
              Nat.cast_le.mpr (Nat.le_of_dvd he'_pos (Nat.dvd_of_mem_divisors hk1))
            exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hk1_le) hZ2_nn
        _ = (e'.divisors.card : ℝ) * Real.sqrt (e' : ℝ) * Z2 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hV_le : ∑ v ∈ V, fV v ≤ (d'.divisors.card : ℝ) * Real.sqrt (d' : ℝ) * Z2 := by
      have hswap : ∑ v ∈ V, fV v =
          ∑ k2 ∈ d'.divisors, ∑ v ∈ V.filter (fun v => 0 < v ∧ k2 ∣ v ^ 2),
            ((k2 : ℝ) * Real.sqrt (k2 : ℝ)) / ((v : ℝ) ^ 2) := by
        calc
          ∑ v ∈ V, fV v = ∑ v ∈ V, ∑ k2 ∈ d'.divisors, if 0 < v ∧ k2 ∣ v ^ 2 then
                ((k2 : ℝ) * Real.sqrt (k2 : ℝ)) / ((v : ℝ) ^ 2) else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              dsimp [fV]
              by_cases hv : 0 < v
              · simp only [hv, ↓reduceIte, true_and]
              · simp only [hv, ↓reduceIte, false_and, Finset.sum_const_zero]
          _ = ∑ k2 ∈ d'.divisors, ∑ v ∈ V, if 0 < v ∧ k2 ∣ v ^ 2 then
                ((k2 : ℝ) * Real.sqrt (k2 : ℝ)) / ((v : ℝ) ^ 2) else 0 := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun k2 _ => ?_
              rw [Finset.sum_filter]
      rw [hswap]
      calc
        ∑ k2 ∈ d'.divisors, ∑ v ∈ V.filter (fun v => 0 < v ∧ k2 ∣ v ^ 2),
            ((k2 : ℝ) * Real.sqrt (k2 : ℝ)) / ((v : ℝ) ^ 2)
          ≤ ∑ k2 ∈ d'.divisors, Real.sqrt (k2 : ℝ) * Z2 := by
            refine Finset.sum_le_sum fun k2 hk2 => ?_
            exact sum_div_sq_of_dvd (Nat.pos_of_mem_divisors hk2) V
        _ ≤ ∑ _k2 ∈ d'.divisors, Real.sqrt (d' : ℝ) * Z2 := by
            refine Finset.sum_le_sum fun k2 hk2 => ?_
            have hk2_le : (k2 : ℝ) ≤ (d' : ℝ) :=
              Nat.cast_le.mpr (Nat.le_of_dvd hd'_pos (Nat.dvd_of_mem_divisors hk2))
            exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hk2_le) hZ2_nn
        _ = (d'.divisors.card : ℝ) * Real.sqrt (d' : ℝ) * Z2 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hV_nn : 0 ≤ ∑ v ∈ V, fV v := Finset.sum_nonneg fun v _ => hfV_nn v
    have hU_rhs_nn : 0 ≤ (e'.divisors.card : ℝ) * Real.sqrt (e' : ℝ) * Z2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hZ2_nn
    have hcomb : c0 * (∑ u ∈ U, fU u) * (∑ v ∈ V, fV v) ≤
        c0 * ((e'.divisors.card : ℝ) * Real.sqrt (e' : ℝ) * Z2) *
          ((d'.divisors.card : ℝ) * Real.sqrt (d' : ℝ) * Z2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hU_le hc0_nn) hV_le hV_nn
        (mul_nonneg hc0_nn hU_rhs_nn)
    refine le_trans hsum1 (le_trans hcomb (le_of_eq ?_))
    dsimp [c0]
    have hd_r : (d : ℝ) = (g0 : ℝ) * (d' : ℝ) := by exact_mod_cast hd_eq
    have he_r : (e : ℝ) = (g0 : ℝ) * (e' : ℝ) := by exact_mod_cast he_eq
    have hg0_r : (0 : ℝ) < (g0 : ℝ) := by exact_mod_cast hg0_pos
    have hd'_r : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'_pos
    have he'_r : (0 : ℝ) < (e' : ℝ) := by exact_mod_cast he'_pos
    have hsq_g0 : (Real.sqrt (g0 : ℝ)) ^ 2 = (g0 : ℝ) := Real.sq_sqrt (le_of_lt hg0_r)
    have hsq_d' : (Real.sqrt (d' : ℝ)) ^ 2 = (d' : ℝ) := Real.sq_sqrt (le_of_lt hd'_r)
    have hsq_e' : (Real.sqrt (e' : ℝ)) ^ 2 = (e' : ℝ) := Real.sq_sqrt (le_of_lt he'_r)
    rw [hd_r, he_r]
    have hsg0 : Real.sqrt (g0 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg0_r)
    have hsd' : Real.sqrt (d' : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd'_r)
    have hse' : Real.sqrt (e' : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr he'_r)
    have hden1 : (g0 : ℝ) * (d' : ℝ) * ((g0 : ℝ) * (e' : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (ne_of_gt hg0_r) (ne_of_gt hd'_r))
        (mul_ne_zero (ne_of_gt hg0_r) (ne_of_gt he'_r))
    have hden2 : Real.sqrt (g0 : ℝ) * Real.sqrt (d' : ℝ) * Real.sqrt (e' : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hsg0 hsd') hse'
    have hrew_lhs : (g0 : ℝ) * Real.sqrt (g0 : ℝ) / ((g0 : ℝ) * (d' : ℝ) * ((g0 : ℝ) * (e' : ℝ))) *
        ((e'.divisors.card : ℝ) * Real.sqrt (e' : ℝ) * Z2) *
        ((d'.divisors.card : ℝ) * Real.sqrt (d' : ℝ) * Z2) =
        ((g0 : ℝ) * Real.sqrt (g0 : ℝ) * ((e'.divisors.card : ℝ) * Real.sqrt (e' : ℝ) * Z2) *
          ((d'.divisors.card : ℝ) * Real.sqrt (d' : ℝ) * Z2)) /
        ((g0 : ℝ) * (d' : ℝ) * ((g0 : ℝ) * (e' : ℝ))) := by ring
    rw [hrew_lhs, div_eq_div_iff hden1 hden2]
    calc
      (g0 : ℝ) * Real.sqrt (g0 : ℝ) * ((e'.divisors.card : ℝ) * Real.sqrt (e' : ℝ) * Z2) *
          ((d'.divisors.card : ℝ) * Real.sqrt (d' : ℝ) * Z2) *
          (Real.sqrt (g0 : ℝ) * Real.sqrt (d' : ℝ) * Real.sqrt (e' : ℝ))
        = (Z2 ^ 2 * (d'.divisors.card : ℝ) * (e'.divisors.card : ℝ)) *
          ((g0 : ℝ) * Real.sqrt (g0 : ℝ) ^ 2 * Real.sqrt (d' : ℝ) ^ 2 * Real.sqrt (e' : ℝ) ^ 2) := by ring
      _ = (Z2 ^ 2 * (d'.divisors.card : ℝ) * (e'.divisors.card : ℝ)) *
          ((g0 : ℝ) * (g0 : ℝ) * (d' : ℝ) * (e' : ℝ)) := by rw [hsq_g0, hsq_d', hsq_e']
      _ = Z2 ^ 2 * (d'.divisors.card : ℝ) * (e'.divisors.card : ℝ) *
          ((g0 : ℝ) * (d' : ℝ) * ((g0 : ℝ) * (e' : ℝ))) := by ring
  have hs : Summable (fun z : ℕ × ℕ => |LFn d e z|) :=
    summable_of_sum_le (fun z => abs_nonneg _) hfin_bound
  exact ⟨hs, hs.tsum_le_of_sum_le hfin_bound⟩

lemma summable_double_c_L {a : ℕ} (ha : 1 ≤ a) (Ival : ℝ) (hI : 0 ≤ Ival) :
    Summable (fun p : ℕ × ℕ =>
      if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        |cFn a p.1 * cFn a p.2 * (Ival * ∑' z : ℕ × ℕ, LFn p.1 p.2 z)|
      else 0) := by
  set Z2 : ℝ := ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) ^ 2)
  set Sphi : ℝ := ∑' n : ℕ, phiFn a n
  have hsphi : Summable (phiFn a) := summable_phiFn ha
  have hZ2_nn : 0 ≤ Z2 := tsum_nonneg fun n => by positivity
  have hSphi_nn : 0 ≤ Sphi := tsum_nonneg fun n => phiFn_nonneg a n
  refine summable_of_sum_le (c := 6 * Ival * Z2 ^ 2 * Sphi ^ 3)
    (fun p => by split_ifs <;> positivity) fun F => ?_
  set Fpos := F.filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2)
  have hFrew : ∑ p ∈ F,
      (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        |cFn a p.1 * cFn a p.2 * (Ival * ∑' z : ℕ × ℕ, LFn p.1 p.2 z)|
       else 0) =
      ∑ p ∈ Fpos, |cFn a p.1 * cFn a p.2 * (Ival * ∑' z : ℕ × ℕ, LFn p.1 p.2 z)| := by
    rw [Finset.sum_filter]
  rw [hFrew]
  let enc : ℕ × ℕ → ℕ × ℕ × ℕ := fun p =>
    let g := Nat.gcd p.1 p.2
    (g, p.1 / g, p.2 / g)
  have henc_inj : Set.InjOn enc Fpos := by
    intro p1 _ p2 _ heq
    simp only [enc, Prod.mk.injEq] at heq
    rcases heq with ⟨hg, hd, he⟩
    have h1a := Nat.mul_div_cancel' (Nat.gcd_dvd_left p1.1 p1.2)
    have h1b := Nat.mul_div_cancel' (Nat.gcd_dvd_right p1.1 p1.2)
    have h2a := Nat.mul_div_cancel' (Nat.gcd_dvd_left p2.1 p2.2)
    have h2b := Nat.mul_div_cancel' (Nat.gcd_dvd_right p2.1 p2.2)
    ext
    · calc
        p1.1 = Nat.gcd p1.1 p1.2 * (p1.1 / Nat.gcd p1.1 p1.2) := h1a.symm
        _ = Nat.gcd p2.1 p2.2 * (p2.1 / Nat.gcd p2.1 p2.2) := by rw [hd, hg]
        _ = p2.1 := h2a
    · calc
        p1.2 = Nat.gcd p1.1 p1.2 * (p1.2 / Nat.gcd p1.1 p1.2) := h1b.symm
        _ = Nat.gcd p2.1 p2.2 * (p2.2 / Nat.gcd p2.1 p2.2) := by rw [he, hg]
        _ = p2.2 := h2b
  have hterm : ∀ p ∈ Fpos,
      |cFn a p.1 * cFn a p.2 * (Ival * ∑' z : ℕ × ℕ, LFn p.1 p.2 z)| ≤
      6 * Ival * Z2 ^ 2 * (phiFn a (enc p).1 * phiFn a (enc p).2.1 * phiFn a (enc p).2.2) := by
    intro p hp
    have hp1 : 1 ≤ p.1 := (Finset.mem_filter.mp hp).2.1
    have hp2 : 1 ≤ p.2 := (Finset.mem_filter.mp hp).2.2
    set g := Nat.gcd p.1 p.2
    set d' := p.1 / g
    set e' := p.2 / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 (by omega)
    have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2)) hg_pos
    have he'_pos : 0 < e' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.1 p.2)) hg_pos
    have hp1_eq : p.1 = g * d' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
    have hp2_eq : p.2 = g * e' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
    have hcop : Nat.Coprime d' e' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hc3 : |cFn a p.1| * |cFn a p.2| ≤ 6 * |cFn a g| * |cFn a d'| * |cFn a e'| := by
      conv_lhs => rw [hp1_eq, hp2_eq]
      exact abs_cFn_three_way (Nat.ne_of_gt hg_pos) (Nat.ne_of_gt hd'_pos) (Nat.ne_of_gt he'_pos) hcop
    obtain ⟨hsL, hL_le⟩ := summable_and_tsum_abs_LFn_le hp1 hp2
    have habs_tsum : |∑' z : ℕ × ℕ, LFn p.1 p.2 z| ≤ ∑' z : ℕ × ℕ, |LFn p.1 p.2 z| := by
      have hnorm : ‖∑' z : ℕ × ℕ, LFn p.1 p.2 z‖ ≤ ∑' z : ℕ × ℕ, ‖LFn p.1 p.2 z‖ :=
        norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hsL)
      simpa [Real.norm_eq_abs] using hnorm
    have hdiv_ge1 : (1 : ℝ) ≤ (g.divisors.card : ℝ) := by
      have h1mem : 1 ∈ g.divisors := Nat.mem_divisors.mpr ⟨one_dvd g, Nat.ne_of_gt hg_pos⟩
      have hcard : 1 ≤ g.divisors.card := Finset.card_pos.mpr ⟨1, h1mem⟩
      exact_mod_cast hcard
    have hphi_g : |cFn a g| / Real.sqrt (g : ℝ) ≤ phiFn a g := by
      unfold phiFn
      have hne : g ≠ 0 := Nat.ne_of_gt hg_pos
      simp only [hne, ↓reduceIte]
      have hnn : 0 ≤ |cFn a g| := abs_nonneg _
      have hdiv_le : |cFn a g| ≤ |cFn a g| * (g.divisors.card : ℝ) := by nlinarith
      exact div_le_div_of_nonneg_right hdiv_le (Real.sqrt_nonneg _)
    have hphi_d' : phiFn a d' = |cFn a d'| * (d'.divisors.card : ℝ) / Real.sqrt (d' : ℝ) := by
      unfold phiFn
      have hne : d' ≠ 0 := Nat.ne_of_gt hd'_pos
      simp only [hne, ↓reduceIte]
    have hphi_e' : phiFn a e' = |cFn a e'| * (e'.divisors.card : ℝ) / Real.sqrt (e' : ℝ) := by
      unfold phiFn
      have hne : e' ≠ 0 := Nat.ne_of_gt he'_pos
      simp only [hne, ↓reduceIte]
    calc
      |cFn a p.1 * cFn a p.2 * (Ival * ∑' z : ℕ × ℕ, LFn p.1 p.2 z)|
        = (|cFn a p.1| * |cFn a p.2|) * (Ival * |∑' z : ℕ × ℕ, LFn p.1 p.2 z|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hI]
      _ ≤ (6 * |cFn a g| * |cFn a d'| * |cFn a e'|) *
          (Ival * (Z2 ^ 2 * (d'.divisors.card : ℝ) * (e'.divisors.card : ℝ) /
            (Real.sqrt (g : ℝ) * Real.sqrt (d' : ℝ) * Real.sqrt (e' : ℝ)))) := by
          refine mul_le_mul hc3 (mul_le_mul_of_nonneg_left (le_trans habs_tsum hL_le) hI)
            (by positivity) (by positivity)
      _ = 6 * Ival * Z2 ^ 2 *
          ((|cFn a g| / Real.sqrt (g : ℝ)) *
           (|cFn a d'| * (d'.divisors.card : ℝ) / Real.sqrt (d' : ℝ)) *
           (|cFn a e'| * (e'.divisors.card : ℝ) / Real.sqrt (e' : ℝ))) := by ring
      _ ≤ 6 * Ival * Z2 ^ 2 * (phiFn a g * phiFn a d' * phiFn a e') := by
          rw [← hphi_d', ← hphi_e']
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := mul_le_mul_of_nonneg_right hphi_g (phiFn_nonneg a d')
          exact mul_le_mul_of_nonneg_right h1 (phiFn_nonneg a e')
  set G := Fpos.image (fun p => (enc p).1)
  set D1 := Fpos.image (fun p => (enc p).2.1)
  set E1 := Fpos.image (fun p => (enc p).2.2)
  have himg_sub : Fpos.image enc ⊆ G ×ˢ (D1 ×ˢ E1) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
    simp only [Finset.mem_product, G, D1, E1]
    exact ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc
    ∑ p ∈ Fpos, |cFn a p.1 * cFn a p.2 * (Ival * ∑' z : ℕ × ℕ, LFn p.1 p.2 z)|
      ≤ ∑ p ∈ Fpos, 6 * Ival * Z2 ^ 2 *
          (phiFn a (enc p).1 * phiFn a (enc p).2.1 * phiFn a (enc p).2.2) :=
        Finset.sum_le_sum hterm
    _ = 6 * Ival * Z2 ^ 2 *
        ∑ p ∈ Fpos, phiFn a (enc p).1 * phiFn a (enc p).2.1 * phiFn a (enc p).2.2 := by
        rw [← Finset.mul_sum]
    _ = 6 * Ival * Z2 ^ 2 *
        ∑ t ∈ Fpos.image enc, phiFn a t.1 * phiFn a t.2.1 * phiFn a t.2.2 := by
        congr 1
        exact (Finset.sum_image (f := fun t : ℕ × ℕ × ℕ => phiFn a t.1 * phiFn a t.2.1 * phiFn a t.2.2)
          (fun x hx y hy hxy => henc_inj hx hy hxy)).symm
    _ ≤ 6 * Ival * Z2 ^ 2 *
        ∑ t ∈ G ×ˢ (D1 ×ˢ E1), phiFn a t.1 * phiFn a t.2.1 * phiFn a t.2.2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun t _ _ =>
          mul_nonneg (mul_nonneg (phiFn_nonneg a _) (phiFn_nonneg a _)) (phiFn_nonneg a _)
    _ = 6 * Ival * Z2 ^ 2 *
        ((∑ g ∈ G, phiFn a g) * (∑ d' ∈ D1, phiFn a d') * (∑ e' ∈ E1, phiFn a e')) := by
        congr 1
        rw [Finset.sum_product]
        have hstep : ∀ g ∈ G,
            ∑ q ∈ D1 ×ˢ E1, phiFn a g * phiFn a q.1 * phiFn a q.2 =
            phiFn a g * (∑ d' ∈ D1, phiFn a d') * (∑ e' ∈ E1, phiFn a e') := by
          intro g _
          rw [Finset.sum_product]
          have hinner : ∀ d' ∈ D1,
              ∑ e' ∈ E1, phiFn a g * phiFn a d' * phiFn a e' =
              (phiFn a g * phiFn a d') * ∑ e' ∈ E1, phiFn a e' :=
            fun d' _ => (Finset.mul_sum E1 (fun e' => phiFn a e') (phiFn a g * phiFn a d')).symm
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl hstep]
        simp_rw [← Finset.sum_mul]
    _ ≤ 6 * Ival * Z2 ^ 2 * (Sphi * Sphi * Sphi) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hG : ∑ g ∈ G, phiFn a g ≤ Sphi := hsphi.sum_le_tsum G (fun n _ => phiFn_nonneg a n)
        have hD : ∑ d' ∈ D1, phiFn a d' ≤ Sphi := hsphi.sum_le_tsum D1 (fun n _ => phiFn_nonneg a n)
        have hE : ∑ e' ∈ E1, phiFn a e' ≤ Sphi := hsphi.sum_le_tsum E1 (fun n _ => phiFn_nonneg a n)
        have hGD : (∑ g ∈ G, phiFn a g) * (∑ d' ∈ D1, phiFn a d') ≤ Sphi * Sphi :=
          mul_le_mul hG hD (Finset.sum_nonneg fun n _ => phiFn_nonneg a n) hSphi_nn
        exact mul_le_mul hGD hE (Finset.sum_nonneg fun n _ => phiFn_nonneg a n) (mul_nonneg hSphi_nn hSphi_nn)
    _ = 6 * Ival * Z2 ^ 2 * Sphi ^ 3 := by ring

end Conjectures.TriangleLogSaving.Fa2
