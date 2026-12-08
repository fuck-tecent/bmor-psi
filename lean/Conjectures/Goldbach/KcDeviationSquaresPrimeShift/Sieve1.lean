import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi

namespace PrimeSquareEnergy

open Real Finset BigOperators
open scoped Classical

/-! ### Part 1: Elementary analytic and divisor helpers -/

lemma real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : 0 ≤ g a := hfa.trans hfga
    exact mul_le_mul hfga (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hft hga

lemma real_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  have h := real_prod_le_prod s (f := fun _ => (1 : ℝ)) (g := f) (fun _ _ => zero_le_one) hf
  simpa using h

lemma real_prod_le_prod_of_subset_of_one_le {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (hf1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) (hf0 : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  have hsplit : t = s ∪ (t \ s) := (Finset.union_sdiff_of_subset hst).symm
  rw [hsplit, Finset.prod_union disjoint_sdiff_self_right]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hf0
  have hdiff1 : 1 ≤ ∏ i ∈ t \ s, f i := real_one_le_prod (t \ s) fun i hi =>
    hf1 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  exact le_mul_of_one_le_right hs0 hdiff1

lemma real_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : (∑ b ∈ t a ∪ u.biUnion t, f b) ≤ (∑ b ∈ t a, f b) + ∑ b ∈ u.biUnion t, f b := by
      have hsub := Finset.sum_union_inter (s₁ := t a) (s₂ := u.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ u.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

lemma real_sum_image_le {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.image g, f b) ≤ ∑ a ∈ s, f (g a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ u.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

lemma real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, (f i) ^ r) = (∏ i ∈ s, f i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Real.mul_rpow hfa hft]


lemma sum_inv_sq_le_two (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2)) ≤ 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have htel : ∀ m : ℕ, 1 ≤ m →
          (∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / ((n : ℝ) ^ 2)) ≤ 2 - 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ j ihj =>
          by_cases hj : j = 0
          · subst hj; norm_num
          · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
            have hsplit : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
            have hstep : (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) ≤
                1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
              push_cast
              rw [div_sub_div _ _ hjR.ne' (by positivity)]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith [ihj hj1]
      have h := htel (k + 1) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith

lemma log_succ_le_harmonic (N : ℕ) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
        1 / ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) hk1.ne']
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      have h2 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk1.ne']; ring
      linarith
    linarith

lemma sum_powerset_neg_one_pow (s : Finset ℕ) :
    (∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card) = if s = ∅ then 1 else 0 := by
  have hprod := Finset.prod_one_add (s := s) (f := fun _ : ℕ => (-1 : ℝ))
  have hlhs : (∏ _p ∈ s, (1 + (-1 : ℝ))) = if s = ∅ then 1 else 0 := by
    by_cases hs : s = ∅
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
      rcases hne with ⟨x, hx⟩
      exact Finset.prod_eq_zero hx (by norm_num)
  have hrhs : (∑ t ∈ s.powerset, ∏ _p ∈ t, (-1 : ℝ)) = ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp
  linarith

lemma prod_primeFactors_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, p) = d := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hfac := Nat.prod_factorization_pow_eq_self hd0
  rw [Finsupp.prod] at hfac
  have hsupp : d.factorization.support = d.primeFactors := Nat.support_factorization d
  rw [hsupp] at hfac
  have heq : (∏ p ∈ d.primeFactors, p) = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
    have hge1 : 1 ≤ d.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime hd0 hp_dvd
    have hle1 : d.factorization p ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ d.factorization p := by omega
      have hsq : p ^ 2 ∣ d := (hp_prime.pow_dvd_iff_le_factorization hd0).mpr hge2
      have hunit : IsUnit p := hd p (by simpa [sq] using hsq)
      exact hp_prime.not_isUnit hunit
    have h1 : d.factorization p = 1 := by omega
    simp [h1]
  exact heq.trans hfac

lemma card_divisors_of_squarefree {d : ℕ} (hd : Squarefree d) :
    d.divisors.card = 2 ^ d.primeFactors.card := by
  have hd0 : d ≠ 0 := hd.ne_zero
  rw [Nat.card_divisors hd0]
  have hcongr : (∏ p ∈ d.primeFactors, (d.factorization p + 1)) = ∏ _p ∈ d.primeFactors, 2 := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
    have hge1 : 1 ≤ d.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime hd0 hp_dvd
    have hle1 : d.factorization p ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ d.factorization p := by omega
      have hsq : p ^ 2 ∣ d := (hp_prime.pow_dvd_iff_le_factorization hd0).mpr hge2
      exact hp_prime.not_isUnit (hd p (by simpa [sq] using hsq))
    omega
  rw [hcongr, Finset.prod_const]

lemma squarefree_of_prod_prime_finset (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p) :
    Squarefree (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : Nat.Prime a := hT a (Finset.mem_insert_self a s)
    have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes ha_p (hs_p p hp)).mpr (fun heq => ha (heq ▸ hp))
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_p.squarefree, ih hs_p⟩

lemma primeFactors_prod_prime_finset (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p) :
    (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : Nat.Prime a := hT a (Finset.mem_insert_self a s)
    have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (hs_p p hp).ne_zero
    rw [Nat.primeFactors_mul ha_p.ne_zero hprod_ne, ha_p.primeFactors, ih hs_p]
    ext x; simp

lemma sum_sqfree_pow_omega_div_sq_le (C : ℝ) (hC : 0 ≤ C) (N : ℕ) :
    (∑ d ∈ (Finset.Icc 1 N).filter Squarefree, C ^ d.primeFactors.card / ((d : ℝ) ^ 2)) ≤
      Real.exp (2 * C) := by
  let S : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
  have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  let Dset := (Finset.Icc 1 N).filter Squarefree
  have hinj : ∀ d ∈ Dset, d.primeFactors ∈ S.powerset := by
    intro d hd
    rw [Finset.mem_powerset]
    intro p hp
    have hd_mem := Finset.mem_filter.mp hd
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd_mem.1).1
    have hd_le : d ≤ N := (Finset.mem_Icc.mp hd_mem.1).2
    have hp_p : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
    have hp_le : p ≤ d := Nat.le_of_dvd (by omega) hp_dvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_p.one_lt.le, hp_le.trans hd_le⟩, hp_p⟩
  have hsum_le' :
      (∑ d ∈ Dset, C ^ d.primeFactors.card / ((d : ℝ) ^ 2)) ≤
        ∑ T ∈ S.powerset, ∏ p ∈ T, (C / ((p : ℝ) ^ 2)) := by
    have hrewrite :
        (∑ d ∈ Dset, C ^ d.primeFactors.card / ((d : ℝ) ^ 2)) =
          ∑ d ∈ Dset, ∏ p ∈ d.primeFactors, (C / ((p : ℝ) ^ 2)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hsq : Squarefree d := (Finset.mem_filter.mp hd).2
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow]
      have hprod : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
        rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hsq]
      rw [hprod]
    rw [hrewrite]
    have himg : (∑ d ∈ Dset, ∏ p ∈ d.primeFactors, (C / ((p : ℝ) ^ 2))) =
        ∑ T ∈ Dset.image Nat.primeFactors, ∏ p ∈ T, (C / ((p : ℝ) ^ 2)) := by
      symm
      refine Finset.sum_image ?_
      intro d1 hd1 d2 hd2 heq
      have h1 := prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd1).2
      have h2 := prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd2).2
      rw [← h1, ← h2, heq]
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun T _ _ => Finset.prod_nonneg fun p _ => by positivity)
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨d, hd, rfl⟩
    exact hinj d hd
  have hprod_eq :
      (∑ T ∈ S.powerset, ∏ p ∈ T, (C / ((p : ℝ) ^ 2))) =
        ∏ p ∈ S, (1 + C / ((p : ℝ) ^ 2)) := (Finset.prod_one_add _).symm
  have hprod_le :
      (∏ p ∈ S, (1 + C / ((p : ℝ) ^ 2))) ≤ ∏ p ∈ S, Real.exp (C / ((p : ℝ) ^ 2)) := by
    refine real_prod_le_prod S (fun p _ => by positivity) (fun p _ => ?_)
    linarith [Real.add_one_le_exp (C / ((p : ℝ) ^ 2))]
  have hexp_eq :
      (∏ p ∈ S, Real.exp (C / ((p : ℝ) ^ 2))) = Real.exp (∑ p ∈ S, C / ((p : ℝ) ^ 2)) :=
    (Real.exp_sum S _).symm
  have hsum_p : (∑ p ∈ S, C / ((p : ℝ) ^ 2)) ≤ 2 * C := by
    calc
      (∑ p ∈ S, C / ((p : ℝ) ^ 2))
          = C * ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) ^ 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ C * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hC
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun n _ _ => by positivity)
      _ ≤ C * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two N) hC
      _ = 2 * C := by ring
  calc
    (∑ d ∈ Dset, C ^ d.primeFactors.card / ((d : ℝ) ^ 2))
        ≤ ∏ p ∈ S, (1 + C / ((p : ℝ) ^ 2)) := by rw [← hprod_eq]; exact hsum_le'
    _ ≤ Real.exp (∑ p ∈ S, C / ((p : ℝ) ^ 2)) := by rw [← hexp_eq]; exact hprod_le
    _ ≤ Real.exp (2 * C) := Real.exp_le_exp.mpr hsum_p

lemma card_divisors_le_rpow_quarter (m : ℕ) (hm : 1 ≤ m) :
    ((Nat.divisors m).card : ℝ) ≤ (3 : ℝ) ^ 16 * (m : ℝ) ^ (1 / 4 : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have he_bound : ∀ e : ℕ, ((e + 1 : ℕ) : ℝ) ^ 4 ≤ 81 * (2 : ℝ) ^ e := by
    intro e
    induction e with
    | zero => norm_num
    | succ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> norm_num
      · have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 5 ≤ k)
        have hstep : ((k + 2 : ℕ) : ℝ) ^ 4 ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ 4 := by
          push_cast
          have h1 : (0 : ℝ) ≤ (k : ℝ) - 5 := by linarith
          nlinarith [sq_nonneg ((k : ℝ) - 5), sq_nonneg ((k : ℝ) + 1)]
        calc
          ((k + 2 : ℕ) : ℝ) ^ 4 ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ 4 := hstep
          _ ≤ 2 * (81 * (2 : ℝ) ^ k) := by linarith
          _ = 81 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hsmall_p : ∀ e : ℕ, ((e + 1 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ ((e : ℝ) / 4) := by
    intro e
    have h4 := Real.rpow_le_rpow (by positivity) (he_bound e) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have hl : (((e + 1 : ℕ) : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = ((e + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hr : (81 * (2 : ℝ) ^ e) ^ (1 / 4 : ℝ) = 3 * (2 : ℝ) ^ ((e : ℝ) / 4) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have h81 : (81 : ℝ) ^ (1 / 4 : ℝ) = 3 := by
        rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have h2e : ((2 : ℝ) ^ e) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ ((e : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [h81, h2e]
    linarith
  have hbig_p : ∀ p e : ℕ, 16 ≤ p → ((e + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ ((e : ℝ) / 4) := by
    intro p e hp16
    have hpR : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp16
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num) hpR (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      linarith
    have hlin : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
      have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) e
      have : (1 + 1 : ℝ) ^ e = (2 : ℝ) ^ e := by norm_num
      push_cast; linarith
    calc
      ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := hlin
      _ ≤ ((p : ℝ) ^ (1 / 4 : ℝ)) ^ e := pow_le_pow_left₀ (by norm_num) h2le e
      _ = (p : ℝ) ^ ((e : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            congr 1; ring
  rw [Nat.card_divisors hm0]
  push_cast
  have hprod_le :
      (∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ)) ≤
        ∏ p ∈ m.primeFactors, ((if p < 16 then (3 : ℝ) else 1) * (p : ℝ) ^ ((m.factorization p : ℝ) / 4)) := by
    refine real_prod_le_prod m.primeFactors (fun p _ => by positivity) (fun p hp => ?_)
    have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    by_cases hlt : p < 16
    · simp only [hlt, ↓reduceIte]
      have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      calc
        ((m.factorization p + 1 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ ((m.factorization p : ℝ) / 4) :=
          hsmall_p (m.factorization p)
        _ ≤ 3 * (p : ℝ) ^ ((m.factorization p : ℝ) / 4) := by
          gcongr
    · simp only [hlt, ↓reduceIte, one_mul]
      exact hbig_p p (m.factorization p) (by omega)
  rw [Finset.prod_mul_distrib] at hprod_le
  have hconst : (∏ p ∈ m.primeFactors, if p < 16 then (3 : ℝ) else 1) ≤ (3 : ℝ) ^ 16 := by
    rw [← Finset.prod_filter]
    rw [Finset.prod_const]
    have hsub : m.primeFactors.filter (fun p => p < 16) ⊆ Finset.range 16 := by
      intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hcard : (m.primeFactors.filter (fun p => p < 16)).card ≤ 16 := by
      calc
        (m.primeFactors.filter (fun p => p < 16)).card ≤ (Finset.range 16).card := Finset.card_le_card hsub
        _ = 16 := Finset.card_range 16
    exact pow_le_pow_right₀ (by norm_num) hcard
  have hpow :
      (∏ p ∈ m.primeFactors, (p : ℝ) ^ ((m.factorization p : ℝ) / 4)) = (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : ∀ p ∈ m.primeFactors,
        (p : ℝ) ^ ((m.factorization p : ℝ) / 4) = ((p : ℝ) ^ (m.factorization p)) ^ (1 / 4 : ℝ) := by
      intro p hp
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [Finset.prod_congr rfl h1]
    rw [real_prod_rpow m.primeFactors _ _ (fun p _ => by positivity)]
    congr 1
    have hfac := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    have hcast : (∏ i ∈ m.primeFactors, (i : ℝ) ^ m.factorization i) =
        ((∏ i ∈ m.primeFactors, i ^ m.factorization i : ℕ) : ℝ) := by
      rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i _ => by push_cast; rfl
    rw [hcast, hfac]
  rw [hpow] at hprod_le
  have hfin := hprod_le.trans (mul_le_mul_of_nonneg_right hconst (by positivity))
  simpa only [Nat.cast_add, Nat.cast_one] using hfin

lemma card_primes_le_of_grh (Z : ℝ) (hZ : 18 ≤ Z) :
    (((Finset.Icc 1 (Nat.floor Z)).filter Nat.Prime).card : ℝ) ≤ 12 * Z / Real.log Z := by
  have hPsi := Conjectures.Goldbach.RhSchoenfeldPsi (fun s hs hs1 => by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      (LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)))
  have hlogZ_pos : 0 < Real.log Z := Real.log_pos (by linarith)
  by_cases h74 : 74 ≤ Z
  · have hpsi_le : (∑ k ∈ Finset.Icc 1 (Nat.floor Z), ArithmeticFunction.vonMangoldt k) ≤ 2 * Z := by
      have hbd := (abs_le.mp (hPsi Z (by linarith))).2
      have hlog : Real.log Z ≤ 4 * Z ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_rpow_div (by linarith : 0 ≤ Z) (show (0 : ℝ) < 1 / 4 by norm_num)
        linarith
      have hlog2 : (Real.log Z) ^ 2 ≤ 16 * Real.sqrt Z := by
        have h := pow_le_pow_left₀ hlogZ_pos.le hlog 2
        rw [mul_pow, ← Real.rpow_natCast (Z ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by linarith)] at h
        norm_num at h
        rwa [← Real.sqrt_eq_rpow] at h
      have herr : Real.sqrt Z * (Real.log Z) ^ 2 / (8 * Real.pi) ≤ Z := by
        rw [div_le_iff₀ (by positivity)]
        have hsq : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt (by linarith)
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        nlinarith [Real.sqrt_nonneg Z]
      linarith
    let P := (Finset.Icc 1 (Nat.floor Z)).filter Nat.Prime
    let Plo := P.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt Z)
    let Phi := P.filter (fun p : ℕ => Real.sqrt Z < (p : ℝ))
    have hcard_split : (P.card : ℝ) = (Plo.card : ℝ) + (Phi.card : ℝ) := by
      have hnat : P.card = Plo.card + Phi.card := by
        have hdisj : Disjoint Plo Phi := by
          rw [Finset.disjoint_left]; intro p h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
        have hunion : Plo ∪ Phi = P := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, Plo, Phi]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hle : (p : ℝ) ≤ Real.sqrt Z
            · exact Or.inl ⟨h, hle⟩
            · exact Or.inr ⟨h, lt_of_not_ge hle⟩
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      exact_mod_cast hnat
    have hPlo : (Plo.card : ℝ) ≤ Real.sqrt Z := by
      have hsub : Plo ⊆ Finset.Icc 1 (Nat.floor (Real.sqrt Z)) := by
        intro p hp
        have hp1 := Finset.mem_filter.mp hp
        have hp2 := Finset.mem_filter.mp hp1.1
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp2.1).1, Nat.le_floor hp1.2⟩
      have hnat : Plo.card ≤ Nat.floor (Real.sqrt Z) := by
        calc Plo.card ≤ (Finset.Icc 1 (Nat.floor (Real.sqrt Z))).card := Finset.card_le_card hsub
        _ = Nat.floor (Real.sqrt Z) := by simp
      exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (Real.sqrt_nonneg Z))
    have hPhi : (Phi.card : ℝ) * (Real.log Z / 2) ≤ 2 * Z := by
      have h1 : (Phi.card : ℝ) * (Real.log Z / 2) ≤
          ∑ p ∈ Phi, ArithmeticFunction.vonMangoldt p := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp1 := Finset.mem_filter.mp hp
        have hp2 := Finset.mem_filter.mp hp1.1
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp2.2]
        have hlog_sq : Real.log (Real.sqrt Z) = Real.log Z / 2 := by
          rw [Real.log_sqrt (by linarith)]
        rw [← hlog_sq]
        exact (Real.log_lt_log (Real.sqrt_pos.mpr (by linarith)) hp1.2).le
      have h2 : (∑ p ∈ Phi, ArithmeticFunction.vonMangoldt p) ≤
          ∑ k ∈ Finset.Icc 1 (Nat.floor Z), ArithmeticFunction.vonMangoldt k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        intro p hp
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      linarith
    have hPhi_le : (Phi.card : ℝ) ≤ 4 * Z / Real.log Z := by
      rw [le_div_iff₀ hlogZ_pos]; linarith
    have hsqrt_le : Real.sqrt Z ≤ 8 * Z / Real.log Z := by
      rw [le_div_iff₀ hlogZ_pos]
      have hlog : Real.log Z ≤ 2 * Real.sqrt Z := by
        have h := Real.log_le_rpow_div (by linarith : 0 ≤ Z) (show (0 : ℝ) < 1 / 2 by norm_num)
        rw [← Real.sqrt_eq_rpow] at h; linarith
      have hsq : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg Z]
    rw [hcard_split]
    linarith [show 4 * Z / Real.log Z + 8 * Z / Real.log Z = 12 * Z / Real.log Z by ring]
  · have hZle : Z ≤ 74 := le_of_not_ge h74
    have hcard_le : (((Finset.Icc 1 (Nat.floor Z)).filter Nat.Prime).card : ℝ) ≤ Z := by
      have hnat : ((Finset.Icc 1 (Nat.floor Z)).filter Nat.Prime).card ≤ Nat.floor Z := by
        calc _ ≤ (Finset.Icc 1 (Nat.floor Z)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Nat.floor Z := by simp
      exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by linarith))
    have hlog_le : Real.log Z ≤ 12 := by
      have h1 : Z ≤ Real.exp 12 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by
          have := Real.exp_one_gt_d9; linarith
        have h12 : (2.7 : ℝ) ^ 12 ≤ Real.exp 12 := by
          calc (2.7 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) he 12
          _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
        linarith [show (74 : ℝ) ≤ (2.7 : ℝ) ^ 12 by norm_num]
      calc Real.log Z ≤ Real.log (Real.exp 12) := Real.log_le_log (by linarith) h1
      _ = 12 := Real.log_exp 12
    rw [le_div_iff₀ hlogZ_pos]
    have hmul : (((Finset.Icc 1 (Nat.floor Z)).filter Nat.Prime).card : ℝ) * Real.log Z ≤ Z * 12 :=
      mul_le_mul hcard_le hlog_le hlogZ_pos.le (by linarith)
    linarith

/-! ### Part 2: Exact 2D congruence count for the 4-form product -/

def P_ab (a b : ℕ) : ℕ := 6 * a * b * (b ^ 4 - a ^ 4)

def F_ab (a b : ℕ) (x y : ℤ) : ℤ :=
  ((b : ℤ) * x + (a : ℤ) * y) * ((b : ℤ) * x - (a : ℤ) * y) *
  ((a : ℤ) * x + (b : ℤ) * y) * ((a : ℤ) * x - (b : ℤ) * y)

def F_zmod (a b : ℕ) {L : ℕ} (x y : ZMod L) : ZMod L :=
  ((b : ZMod L) * x + (a : ZMod L) * y) * ((b : ZMod L) * x - (a : ZMod L) * y) *
  ((a : ZMod L) * x + (b : ZMod L) * y) * ((a : ZMod L) * x - (b : ZMod L) * y)

lemma F_ab_cast_zmod (a b L : ℕ) (x y : ℤ) :
    ((F_ab a b x y : ℤ) : ZMod L) = F_zmod a b (x : ZMod L) (y : ZMod L) := by
  simp [F_ab, F_zmod]

lemma card_zmod_F_prime {a b q : ℕ} [NeZero q] (_ha : 1 ≤ a) (hab : a < b) (hq : Nat.Prime q)
    (hcop : Nat.Coprime q (P_ab a b)) :
    (Finset.univ.filter (fun p : ZMod q × ZMod q => F_zmod a b p.1 p.2 = 0)).card = 4 * q - 3 := by
  have : Fact q.Prime := ⟨hq⟩
  have hP_pos : 0 < b ^ 4 - a ^ 4 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hab (by norm_num))
  have hcop6 : Nat.Coprime q 6 := hcop.coprime_dvd_right (by dsimp [P_ab]; exact ⟨a * b * (b ^ 4 - a ^ 4), by ring⟩)
  have hcop_a : Nat.Coprime q a := hcop.coprime_dvd_right (by dsimp [P_ab]; exact ⟨6 * b * (b ^ 4 - a ^ 4), by ring⟩)
  have hcop_b : Nat.Coprime q b := hcop.coprime_dvd_right (by dsimp [P_ab]; exact ⟨6 * a * (b ^ 4 - a ^ 4), by ring⟩)
  have hcop_d4 : Nat.Coprime q (b ^ 4 - a ^ 4) := hcop.coprime_dvd_right (by dsimp [P_ab]; exact ⟨6 * a * b, by ring⟩)
  have hq2 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have : q ∣ 6 := hdvd.trans (by norm_num)
    exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop6.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl this))
  have ha0 : (a : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ a := (ZMod.natCast_eq_zero_iff a q).mp h0
    exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop_a.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd))
  have hb0 : (b : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ b := (ZMod.natCast_eq_zero_iff b q).mp h0
    exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop_b.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd))
  have hd40 : ((b : ZMod q) ^ 4 - (a : ZMod q) ^ 4) ≠ 0 := by
    intro h0
    have hcast : ((b ^ 4 - a ^ 4 : ℕ) : ZMod q) = (b : ZMod q) ^ 4 - (a : ZMod q) ^ 4 := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left hab.le 4)]; push_cast; rfl
    rw [← hcast] at h0
    have hdvd : q ∣ b ^ 4 - a ^ 4 := (ZMod.natCast_eq_zero_iff _ q).mp h0
    exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop_d4.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd))
  have hdiff2 : (b : ZMod q) ^ 2 - (a : ZMod q) ^ 2 ≠ 0 := by
    intro h0; apply hd40
    linear_combination ((b : ZMod q) ^ 2 + (a : ZMod q) ^ 2) * h0
  have hsum2 : (b : ZMod q) ^ 2 + (a : ZMod q) ^ 2 ≠ 0 := by
    intro h0; apply hd40
    linear_combination ((b : ZMod q) ^ 2 - (a : ZMod q) ^ 2) * h0
  let s1 : ZMod q := -((a : ZMod q) * (b : ZMod q)⁻¹)
  let s2 : ZMod q := (a : ZMod q) * (b : ZMod q)⁻¹
  let s3 : ZMod q := -((b : ZMod q) * (a : ZMod q)⁻¹)
  let s4 : ZMod q := (b : ZMod q) * (a : ZMod q)⁻¹
  have hs12 : s1 ≠ s2 := by
    intro heq; apply mul_ne_zero hq2 ha0
    have h1 : (2 : ZMod q) * ((a : ZMod q) * (b : ZMod q)⁻¹) = 0 := by
      dsimp [s1, s2] at heq; linear_combination -heq
    have h2 := congr_arg (fun z => z * (b : ZMod q)) h1
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hb0, mul_one, zero_mul] at h2
    exact h2
  have hs34 : s3 ≠ s4 := by
    intro heq; apply mul_ne_zero hq2 hb0
    have h1 : (2 : ZMod q) * ((b : ZMod q) * (a : ZMod q)⁻¹) = 0 := by
      dsimp [s3, s4] at heq; linear_combination -heq
    have h2 := congr_arg (fun z => z * (a : ZMod q)) h1
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ ha0, mul_one, zero_mul] at h2
    exact h2
  have hs13 : s1 ≠ s3 := by
    intro heq; apply hdiff2
    have h1 : (a : ZMod q) * (b : ZMod q)⁻¹ = (b : ZMod q) * (a : ZMod q)⁻¹ := by
      dsimp [s1, s3] at heq; linear_combination -heq
    have h2 := congr_arg (fun z => z * ((a : ZMod q) * (b : ZMod q))) h1
    have hL : (a : ZMod q) * (b : ZMod q)⁻¹ * ((a : ZMod q) * (b : ZMod q)) = (a : ZMod q) ^ 2 := by
      field_simp [hb0]
    have hR : (b : ZMod q) * (a : ZMod q)⁻¹ * ((a : ZMod q) * (b : ZMod q)) = (b : ZMod q) ^ 2 := by
      field_simp [ha0]
    rw [hL, hR] at h2; linear_combination -h2
  have hs24 : s2 ≠ s4 := by
    intro heq; apply hs13; dsimp [s1, s2, s3, s4] at *; rw [heq]
  have hs14 : s1 ≠ s4 := by
    intro heq; apply hsum2
    have h1 : (a : ZMod q) * (b : ZMod q)⁻¹ + (b : ZMod q) * (a : ZMod q)⁻¹ = 0 := by
      dsimp [s1, s4] at heq; linear_combination -heq
    have h2 := congr_arg (fun z => z * ((a : ZMod q) * (b : ZMod q))) h1
    have hL : ((a : ZMod q) * (b : ZMod q)⁻¹ + (b : ZMod q) * (a : ZMod q)⁻¹) *
        ((a : ZMod q) * (b : ZMod q)) = (b : ZMod q) ^ 2 + (a : ZMod q) ^ 2 := by
      field_simp [ha0, hb0]; ring
    rw [hL, zero_mul] at h2; exact h2
  have hs23 : s2 ≠ s3 := by
    intro heq; apply hs14; dsimp [s1, s2, s3, s4] at *; linear_combination -heq
  have hiff : ∀ x y : ZMod q,
      F_zmod a b x y = 0 ↔ x = s1 * y ∨ x = s2 * y ∨ x = s3 * y ∨ x = s4 * y := by
    intro x y
    dsimp [F_zmod]
    simp only [mul_eq_zero]
    have e1 : (b : ZMod q) * x + (a : ZMod q) * y = 0 ↔ x = s1 * y := by
      constructor
      · intro h; dsimp [s1]
        have h1 : (b : ZMod q) * x = -((a : ZMod q) * y) := eq_neg_of_add_eq_zero_left h
        have h2 := congr_arg (fun z => (b : ZMod q)⁻¹ * z) h1
        simp only [← mul_assoc, inv_mul_cancel₀ hb0, one_mul] at h2
        rw [h2]; ring
      · intro h; rw [h]; dsimp [s1]; field_simp [hb0]; ring
    have e2 : (b : ZMod q) * x - (a : ZMod q) * y = 0 ↔ x = s2 * y := by
      constructor
      · intro h; dsimp [s2]
        have h1 : (b : ZMod q) * x = (a : ZMod q) * y := sub_eq_zero.mp h
        have h2 := congr_arg (fun z => (b : ZMod q)⁻¹ * z) h1
        simp only [← mul_assoc, inv_mul_cancel₀ hb0, one_mul] at h2
        rw [h2]; ring
      · intro h; rw [h]; dsimp [s2]; field_simp [hb0]; ring
    have e3 : (a : ZMod q) * x + (b : ZMod q) * y = 0 ↔ x = s3 * y := by
      constructor
      · intro h; dsimp [s3]
        have h1 : (a : ZMod q) * x = -((b : ZMod q) * y) := eq_neg_of_add_eq_zero_left h
        have h2 := congr_arg (fun z => (a : ZMod q)⁻¹ * z) h1
        simp only [← mul_assoc, inv_mul_cancel₀ ha0, one_mul] at h2
        rw [h2]; ring
      · intro h; rw [h]; dsimp [s3]; field_simp [ha0]; ring
    have e4 : (a : ZMod q) * x - (b : ZMod q) * y = 0 ↔ x = s4 * y := by
      constructor
      · intro h; dsimp [s4]
        have h1 : (a : ZMod q) * x = (b : ZMod q) * y := sub_eq_zero.mp h
        have h2 := congr_arg (fun z => (a : ZMod q)⁻¹ * z) h1
        simp only [← mul_assoc, inv_mul_cancel₀ ha0, one_mul] at h2
        rw [h2]; ring
      · intro h; rw [h]; dsimp [s4]; field_simp [ha0]; ring
    rw [e1, e2, e3, e4]
    simp only [or_assoc]
  -- Count by fiber over y
  have hfiber :
      (Finset.univ.filter (fun p : ZMod q × ZMod q => F_zmod a b p.1 p.2 = 0)).card =
        ∑ y : ZMod q, (Finset.univ.filter (fun x : ZMod q => F_zmod a b x y = 0)).card := by
    have hprod : (Finset.univ : Finset (ZMod q × ZMod q)) = Finset.univ ×ˢ Finset.univ := rfl
    rw [hprod]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hfiber]
  have hy0 : (Finset.univ.filter (fun x : ZMod q => F_zmod a b x 0 = 0)).card = 1 := by
    have hset : Finset.univ.filter (fun x : ZMod q => F_zmod a b x 0 = 0) = {0} := by
      ext x; simp [hiff]
    rw [hset]; simp
  have hyne : ∀ y : ZMod q, y ≠ 0 →
      (Finset.univ.filter (fun x : ZMod q => F_zmod a b x y = 0)).card = 4 := by
    intro y hy
    have hset : Finset.univ.filter (fun x : ZMod q => F_zmod a b x y = 0) =
        {s1 * y, s2 * y, s3 * y, s4 * y} := by
      ext x; simp [hiff]
    rw [hset]
    have d12 : s1 * y ≠ s2 * y := fun h => hs12 (mul_right_cancel₀ hy h)
    have d13 : s1 * y ≠ s3 * y := fun h => hs13 (mul_right_cancel₀ hy h)
    have d14 : s1 * y ≠ s4 * y := fun h => hs14 (mul_right_cancel₀ hy h)
    have d23 : s2 * y ≠ s3 * y := fun h => hs23 (mul_right_cancel₀ hy h)
    have d24 : s2 * y ≠ s4 * y := fun h => hs24 (mul_right_cancel₀ hy h)
    have d34 : s3 * y ≠ s4 * y := fun h => hs34 (mul_right_cancel₀ hy h)
    rw [Finset.card_insert_of_notMem (by simp [d12, d13, d14])]
    rw [Finset.card_insert_of_notMem (by simp [d23, d24])]
    rw [Finset.card_insert_of_notMem (by simp [d34])]
    simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), hy0]
  have hsum_ne :
      (∑ y ∈ Finset.univ.erase (0 : ZMod q),
        (Finset.univ.filter (fun x : ZMod q => F_zmod a b x y = 0)).card) =
        ∑ _y ∈ Finset.univ.erase (0 : ZMod q), 4 := by
    refine Finset.sum_congr rfl fun y hy => hyne y (Finset.ne_of_mem_erase hy)
  rw [hsum_ne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card q, smul_eq_mul]
  have hq1 : 1 ≤ q := hq.one_lt.le
  omega

lemma card_zmod_F_mul {a b m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)] (hcop : Nat.Coprime m n) :
    (Finset.univ.filter (fun p : ZMod (m * n) × ZMod (m * n) => F_zmod a b p.1 p.2 = 0)).card =
      (Finset.univ.filter (fun p : ZMod m × ZMod m => F_zmod a b p.1 p.2 = 0)).card *
      (Finset.univ.filter (fun p : ZMod n × ZMod n => F_zmod a b p.1 p.2 = 0)).card := by
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  let φ : ZMod (m * n) × ZMod (m * n) ≃ (ZMod m × ZMod m) × (ZMod n × ZMod n) :=
    { toFun := fun p => (( (e p.1).1, (e p.2).1 ), ( (e p.1).2, (e p.2).2 ))
      invFun := fun q => (e.symm (q.1.1, q.2.1), e.symm (q.1.2, q.2.2))
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have hF_map : ∀ p : ZMod (m * n) × ZMod (m * n),
      F_zmod a b p.1 p.2 = 0 ↔
        F_zmod a b (φ p).1.1 (φ p).1.2 = 0 ∧ F_zmod a b (φ p).2.1 (φ p).2.2 = 0 := by
    intro p
    have he0 : F_zmod a b p.1 p.2 = 0 ↔ e (F_zmod a b p.1 p.2) = 0 := by
      constructor
      · intro h; rw [h, map_zero]
      · intro h; exact e.injective (h.trans (map_zero e).symm)
    rw [he0]
    have hcomp : e (F_zmod a b p.1 p.2) =
        (F_zmod a b (e p.1).1 (e p.2).1, F_zmod a b (e p.1).2 (e p.2).2) := by
      dsimp [F_zmod]
      simp only [map_mul, map_add, map_sub, map_natCast]
      rfl
    rw [hcomp, Prod.mk_eq_zero]
    rfl
  rw [← Finset.card_product]
  refine Finset.card_bij (fun p _ => φ p) ?_ ?_ ?_
  · intro p hp
    have h0 := (Finset.mem_filter.mp hp).2
    have hboth := (hF_map p).mp h0
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.2⟩⟩
  · intro p1 _ p2 _ heq; exact φ.injective heq
  · intro q hq
    refine ⟨φ.symm q, ?_, φ.apply_symm_apply q⟩
    have hq' := Finset.mem_product.mp hq
    have h1 := (Finset.mem_filter.mp hq'.1).2
    have h2 := (Finset.mem_filter.mp hq'.2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF_map (φ.symm q)).mpr ?_⟩
    rw [φ.apply_symm_apply]; exact ⟨h1, h2⟩

def N_ab (L : ℕ) : ℕ := ∏ q ∈ L.primeFactors, (4 * q - 3)

lemma card_zmod_F_squarefree {a b L : ℕ} [NeZero L] (ha : 1 ≤ a) (hab : a < b)
    (hsq : Squarefree L) (hcop : Nat.Coprime L (P_ab a b)) :
    (Finset.univ.filter (fun p : ZMod L × ZMod L => F_zmod a b p.1 p.2 = 0)).card = N_ab L := by
  have haux : ∀ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q ∧ Nat.Coprime q (P_ab a b)) →
      ∀ (M : ℕ) [NeZero M], (∏ q ∈ T, q) = M →
        (Finset.univ.filter (fun p : ZMod M × ZMod M => F_zmod a b p.1 p.2 = 0)).card = N_ab M := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ M _ hprod
      have hM1 : M = 1 := by simpa using hprod.symm
      subst hM1
      have hcard : (Finset.univ.filter (fun p : ZMod 1 × ZMod 1 => F_zmod a b p.1 p.2 = 0)).card = 1 := by
        have hsub : Finset.univ.filter (fun p : ZMod 1 × ZMod 1 => F_zmod a b p.1 p.2 = 0) = {(0, 0)} := by
          ext p; simp [Subsingleton.elim p (0, 0), Subsingleton.elim (F_zmod a b 0 0) 0]
        rw [hsub]; simp
      simpa [N_ab] using hcard
    | insert q s hqs ih =>
      intro hT_props M _ hprod
      rw [Finset.prod_insert hqs] at hprod
      have hqp : Nat.Prime q := (hT_props q (Finset.mem_insert_self q s)).1
      have hqcop : Nat.Coprime q (P_ab a b) := (hT_props q (Finset.mem_insert_self q s)).2
      have hs_props : ∀ p ∈ s, Nat.Prime p ∧ Nat.Coprime p (P_ab a b) :=
        fun p hp => hT_props p (Finset.mem_insert_of_mem hp)
      let K := ∏ p ∈ s, p
      have hKpos : 0 < K := Finset.prod_pos fun p hp => (hs_props p hp).1.pos
      have : NeZero q := ⟨hqp.ne_zero⟩
      have : NeZero K := ⟨hKpos.ne'⟩
      have : NeZero (q * K) := ⟨(Nat.mul_pos hqp.pos hKpos).ne'⟩
      have hqK : Nat.Coprime q K := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        exact (Nat.coprime_primes hqp (hs_props p hp).1).mpr (fun heq => hqs (heq ▸ hp))
      have hM_eq : M = q * K := hprod.symm
      subst hM_eq
      rw [card_zmod_F_mul hqK]
      rw [card_zmod_F_prime ha hab hqp hqcop]
      rw [ih hs_props K rfl]
      dsimp [N_ab]
      have hpf_K : K.primeFactors = s :=
        primeFactors_prod_prime_finset s (fun p hp => (hs_props p hp).1)
      have hpf_qK : (q * K).primeFactors = insert q s := by
        rw [Nat.primeFactors_mul hqp.ne_zero hKpos.ne', hqp.primeFactors, hpf_K]
        ext x; simp
      rw [hpf_K, hpf_qK, Finset.prod_insert hqs]
  refine haux L.primeFactors ?_ L (prod_primeFactors_of_squarefree hsq)
  intro q hq
  exact ⟨(Nat.mem_primeFactors.mp hq).1, hcop.coprime_dvd_left (Nat.mem_primeFactors.mp hq).2.1⟩

lemma card_block_F_eq {a b L x0 y0 : ℕ} [NeZero L] (_hL : 0 < L) :
    (((Finset.Ico x0 (x0 + L) ×ˢ Finset.Ico y0 (y0 + L)).filter
        (fun p : ℕ × ℕ => (L : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))).card) =
      (Finset.univ.filter (fun p : ZMod L × ZMod L => F_zmod a b p.1 p.2 = 0)).card := by
  have hcast_bij : ∀ t0 : ℕ, Function.Bijective (fun x : Finset.Ico t0 (t0 + L) => ((x.1 : ℕ) : ZMod L)) := by
    intro t0
    have hinj : Function.Injective (fun x : Finset.Ico t0 (t0 + L) => ((x.1 : ℕ) : ZMod L)) := by
      intro x y hxy
      apply Subtype.ext
      have hx := Finset.mem_Ico.mp x.2
      have hy := Finset.mem_Ico.mp y.2
      have hmodeq : x.1 ≡ y.1 [MOD L] := (ZMod.natCast_eq_natCast_iff x.1 y.1 L).mp hxy
      rcases le_total x.1 y.1 with hle | hle
      · have hdvd : L ∣ y.1 - x.1 := (Nat.modEq_iff_dvd' hle).mp hmodeq
        have hlt : y.1 - x.1 < L := by omega
        have h0 : y.1 - x.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
      · have hdvd : L ∣ x.1 - y.1 := (Nat.modEq_iff_dvd' hle).mp hmodeq.symm
        have hlt : x.1 - y.1 < L := by omega
        have h0 : x.1 - y.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
    have hcard : Fintype.card (Finset.Ico t0 (t0 + L)) = Fintype.card (ZMod L) := by
      simp [ZMod.card L]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  refine Finset.card_bij (fun p _ => (((p.1 : ℕ) : ZMod L), ((p.2 : ℕ) : ZMod L))) ?_ ?_ ?_
  · intro p hp
    have hdvd := (Finset.mem_filter.mp hp).2
    have h0 : ((F_ab a b (p.1 : ℤ) (p.2 : ℤ) : ℤ) : ZMod L) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mpr hdvd
    rw [F_ab_cast_zmod] at h0
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h0⟩
  · intro p1 hp1 p2 hp2 heq
    have hm1 := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
    have hm2 := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
    have h1 := (hcast_bij x0).1 (show ((⟨p1.1, hm1.1⟩ : Finset.Ico x0 (x0 + L)).1 : ZMod L) =
      ((⟨p2.1, hm2.1⟩ : Finset.Ico x0 (x0 + L)).1 : ZMod L) from congr_arg Prod.fst heq)
    have h2 := (hcast_bij y0).1 (show ((⟨p1.2, hm1.2⟩ : Finset.Ico y0 (y0 + L)).1 : ZMod L) =
      ((⟨p2.2, hm2.2⟩ : Finset.Ico y0 (y0 + L)).1 : ZMod L) from congr_arg Prod.snd heq)
    exact Prod.ext (congr_arg Subtype.val h1) (congr_arg Subtype.val h2)
  · intro q hq
    rcases (hcast_bij x0).2 q.1 with ⟨x, hx⟩
    rcases (hcast_bij y0).2 q.2 with ⟨y, hy⟩
    refine ⟨(x.1, y.1), ?_, Prod.ext hx hy⟩
    have h0 : F_zmod a b ((x.1 : ℕ) : ZMod L) ((y.1 : ℕ) : ZMod L) = 0 := by
      dsimp only at hx hy
      rw [hx, hy]; exact (Finset.mem_filter.mp hq).2
    have hdvd : (L : ℤ) ∣ F_ab a b (x.1 : ℤ) (y.1 : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp
      rw [F_ab_cast_zmod]; simpa using h0
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨x.2, y.2⟩, hdvd⟩

lemma card_grid_multiples_F {a b L k : ℕ} [NeZero L] (hL : 0 < L) :
    (((Finset.Ico 1 (1 + k * L) ×ˢ Finset.Ico 1 (1 + k * L)).filter
        (fun p : ℕ × ℕ => (L : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))).card) =
      k ^ 2 * (Finset.univ.filter (fun p : ZMod L × ZMod L => F_zmod a b p.1 p.2 = 0)).card := by
  have hdecomp : Finset.Ico 1 (1 + k * L) =
      (Finset.range k).biUnion (fun i => Finset.Ico (1 + i * L) (1 + (i + 1) * L)) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨(x - 1) / L, ?_, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
      · have hle := Nat.div_mul_le_self (x - 1) L; omega
      · have hlt := Nat.lt_mul_div_succ (x - 1) hL
        have hmul : ((x - 1) / L + 1) * L = L * ((x - 1) / L + 1) := mul_comm _ _
        omega
    · rintro ⟨i, hi, h1, h2⟩
      constructor
      · omega
      · have : (i + 1) * L ≤ k * L := Nat.mul_le_mul_right L hi
        omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range k) : Set ℕ)
      (fun i => Finset.Ico (1 + i * L) (1 + (i + 1) * L)) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_Ico] at hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (i + 1) * L ≤ j * L := Nat.mul_le_mul_right L hlt
      omega
    · have : (j + 1) * L ≤ i * L := Nat.mul_le_mul_right L hgt
      omega
  have hgrid : (Finset.Ico 1 (1 + k * L) ×ˢ Finset.Ico 1 (1 + k * L)) =
      ((Finset.range k ×ˢ Finset.range k)).biUnion
        (fun ij => Finset.Ico (1 + ij.1 * L) (1 + (ij.1 + 1) * L) ×ˢ
                   Finset.Ico (1 + ij.2 * L) (1 + (ij.2 + 1) * L)) := by
    ext p
    rw [hdecomp]
    simp only [Finset.mem_product, Finset.mem_biUnion, Prod.exists]
    constructor
    · rintro ⟨⟨i, hi, hpi⟩, ⟨j, hj, hpj⟩⟩
      exact ⟨i, j, ⟨hi, hj⟩, hpi, hpj⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, hpi, hpj⟩
      exact ⟨⟨i, hi, hpi⟩, ⟨j, hj, hpj⟩⟩
  have hgrid_disj : Set.PairwiseDisjoint (↑(Finset.range k ×ˢ Finset.range k) : Set (ℕ × ℕ))
      (fun ij => Finset.Ico (1 + ij.1 * L) (1 + (ij.1 + 1) * L) ×ˢ
                 Finset.Ico (1 + ij.2 * L) (1 + (ij.2 + 1) * L)) := by
    intro p1 hp1 p2 hp2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hm1 := Finset.mem_product.mp hx1
    have hm2 := Finset.mem_product.mp hx2
    by_cases h1 : p1.1 = p2.1
    · have h2 : p1.2 ≠ p2.2 := fun h => hne (Prod.ext h1 h)
      exact Finset.disjoint_left.mp (hdisj (Finset.mem_product.mp hp1).2 (Finset.mem_product.mp hp2).2 h2) hm1.2 hm2.2
    · exact Finset.disjoint_left.mp (hdisj (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1 h1) hm1.1 hm2.1
  rw [hgrid, Finset.filter_biUnion, Finset.card_biUnion]
  · have hcongr : ∀ ij ∈ Finset.range k ×ˢ Finset.range k,
        ((Finset.Ico (1 + ij.1 * L) (1 + (ij.1 + 1) * L) ×ˢ
          Finset.Ico (1 + ij.2 * L) (1 + (ij.2 + 1) * L)).filter
          (fun p : ℕ × ℕ => (L : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))).card =
          (Finset.univ.filter (fun p : ZMod L × ZMod L => F_zmod a b p.1 p.2 = 0)).card := by
      intro ij _
      have heq1 : 1 + (ij.1 + 1) * L = (1 + ij.1 * L) + L := by ring
      have heq2 : 1 + (ij.2 + 1) * L = (1 + ij.2 * L) + L := by ring
      rw [heq1, heq2]
      exact card_block_F_eq hL
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul, sq]
  · intro p1 hp1 p2 hp2 hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hgrid_disj hp1 hp2 hne)

noncomputable def rho (d : ℕ) : ℝ :=
  ∏ q ∈ d.primeFactors, ((4 * (q : ℝ) - 3) / ((q : ℝ) ^ 2))

lemma card_Icc_F_error {a b H L : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hsq : Squarefree L) (hcop : Nat.Coprime L (P_ab a b)) :
    |((((Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter
        (fun p : ℕ × ℕ => (L : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))).card : ℝ) -
        (H : ℝ) ^ 2 * rho L)| ≤
      (2 * (H : ℝ) + (L : ℝ)) * (4 : ℝ) ^ L.primeFactors.card := by
  have hLpos : 0 < L := Nat.pos_of_ne_zero hsq.ne_zero
  have : NeZero L := ⟨hLpos.ne'⟩
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  let qH : ℕ := H / L
  have hsub_lo : Finset.Ico 1 (1 + qH * L) ⊆ Finset.Icc 1 H := by
    intro x hx; simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢
    have hle : qH * L ≤ H := Nat.div_mul_le_self H L
    omega
  have hsub_hi : Finset.Icc 1 H ⊆ Finset.Ico 1 (1 + (qH + 1) * L) := by
    intro x hx; simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢
    have hlt := Nat.lt_mul_div_succ H hLpos
    have hmul : (qH + 1) * L = L * (H / L + 1) := mul_comm _ _
    omega
  have hcard_zmod := card_zmod_F_squarefree ha hab hsq hcop
  have hlo : qH ^ 2 * N_ab L ≤
      ((Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter
        (fun p : ℕ × ℕ => (L : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))).card := by
    rw [← hcard_zmod, ← card_grid_multiples_F (a := a) (b := b) (k := qH) hLpos]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hsub_lo hsub_lo))
  have hhi : ((Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter
        (fun p : ℕ × ℕ => (L : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))).card ≤
      (qH + 1) ^ 2 * N_ab L := by
    rw [← hcard_zmod, ← card_grid_multiples_F (a := a) (b := b) (k := qH + 1) hLpos]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hsub_hi hsub_hi))
  have hrho_eq : rho L = (N_ab L : ℝ) / ((L : ℝ) ^ 2) := by
    dsimp [rho, N_ab]
    rw [Finset.prod_div_distrib, Finset.prod_pow]
    have hprodL : (∏ q ∈ L.primeFactors, (q : ℝ)) = (L : ℝ) := by
      rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hsq]
    have hprodN : (∏ q ∈ L.primeFactors, (4 * (q : ℝ) - 3)) =
        ((∏ q ∈ L.primeFactors, (4 * q - 3) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqp : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
      have hq1 : 3 ≤ 4 * q := by have := hqp.two_le; omega
      rw [Nat.cast_sub hq1]; push_cast; rfl
    rw [hprodL, hprodN]
  have hN_div_L : (N_ab L : ℝ) / (L : ℝ) ≤ (4 : ℝ) ^ L.primeFactors.card := by
    have hprodL : (∏ q ∈ L.primeFactors, (q : ℝ)) = (L : ℝ) := by
      rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hsq]
    rw [← hprodL]
    dsimp [N_ab]
    rw [Nat.cast_prod, ← Finset.prod_div_distrib, ← Finset.prod_const]
    refine real_prod_le_prod L.primeFactors (fun q _ => by positivity) (fun q hq => ?_)
    have hqp : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
    have hq1 : 3 ≤ 4 * q := by have := hqp.two_le; omega
    rw [Nat.cast_sub hq1, div_le_iff₀ (Nat.cast_pos.mpr hqp.pos)]
    push_cast; linarith
  have hqH_le : (qH : ℝ) ≤ (H : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ hLR]
    exact_mod_cast Nat.div_mul_le_self H L
  have hqH_gt : (H : ℝ) / (L : ℝ) - 1 ≤ (qH : ℝ) := by
    have hlt : H < (qH + 1) * L := by
      have h := Nat.lt_mul_div_succ H hLpos
      rw [mul_comm] at h; exact h
    have hltR : (H : ℝ) ≤ ((qH : ℝ) + 1) * (L : ℝ) := by exact_mod_cast hlt.le
    rw [sub_le_iff_le_add, div_le_iff₀ hLR]; exact hltR
  have hloR : (qH : ℝ) ^ 2 * (N_ab L : ℝ) ≤
      (((Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter
        (fun p : ℕ × ℕ => (L : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))).card : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (((Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter
        (fun p : ℕ × ℕ => (L : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))).card : ℝ) ≤
      ((qH : ℝ) + 1) ^ 2 * (N_ab L : ℝ) := by
    exact_mod_cast hhi
  have hmain_eq : (H : ℝ) ^ 2 * rho L = ((H : ℝ) / (L : ℝ)) ^ 2 * (N_ab L : ℝ) := by
    rw [hrho_eq]; ring
  rw [hmain_eq, abs_le]
  have hN_nn : (0 : ℝ) ≤ (N_ab L : ℝ) := Nat.cast_nonneg _
  have herr_factor : (2 * ((H : ℝ) / (L : ℝ)) + 1) * (N_ab L : ℝ) ≤
      (2 * (H : ℝ) + (L : ℝ)) * (4 : ℝ) ^ L.primeFactors.card := by
    have heq : (2 * ((H : ℝ) / (L : ℝ)) + 1) * (N_ab L : ℝ) =
        (2 * (H : ℝ) + (L : ℝ)) * ((N_ab L : ℝ) / (L : ℝ)) := by
      field_simp [hLR.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hN_div_L (by positivity)
  constructor
  · have hdiff : ((H : ℝ) / (L : ℝ)) ^ 2 - (qH : ℝ) ^ 2 ≤ 2 * ((H : ℝ) / (L : ℝ)) + 1 := by
      have h0 : (0 : ℝ) ≤ (H : ℝ) / (L : ℝ) := by positivity
      have h1 : (0 : ℝ) ≤ (qH : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : (((H : ℝ) / (L : ℝ)) ^ 2 - (qH : ℝ) ^ 2) * (N_ab L : ℝ) ≤
        (2 * ((H : ℝ) / (L : ℝ)) + 1) * (N_ab L : ℝ) :=
      mul_le_mul_of_nonneg_right hdiff hN_nn
    linarith
  · have hdiff : ((qH : ℝ) + 1) ^ 2 - ((H : ℝ) / (L : ℝ)) ^ 2 ≤ 2 * ((H : ℝ) / (L : ℝ)) + 1 := by
      have h0 : (0 : ℝ) ≤ (H : ℝ) / (L : ℝ) := by positivity
      have h1 : (0 : ℝ) ≤ (qH : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : (((qH : ℝ) + 1) ^ 2 - ((H : ℝ) / (L : ℝ)) ^ 2) * (N_ab L : ℝ) ≤
        (2 * ((H : ℝ) / (L : ℝ)) + 1) * (N_ab L : ℝ) :=
      mul_le_mul_of_nonneg_right hdiff hN_nn
    linarith

/-! ### Part 3: Exact 1-variable dimension-4 Selberg sieve -/


end PrimeSquareEnergy
