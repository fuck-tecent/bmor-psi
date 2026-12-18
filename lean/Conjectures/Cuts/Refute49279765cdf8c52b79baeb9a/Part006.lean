import Mathlib

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open scoped BigOperators

private noncomputable def symmetricWeight {ι : Type*} (P : Finset ι) (g : ι → ℝ) (r : ℕ) : ℝ :=
  ∑ J ∈ P.powersetCard r, ∏ p ∈ J, g p

private theorem symmetricWeight_insert_succ {ι : Type*} [DecidableEq ι]
    {P : Finset ι} {a : ι} (ha : a ∉ P) (g : ι → ℝ) (r : ℕ) :
    symmetricWeight (insert a P) g (r + 1) =
      symmetricWeight P g (r + 1) + g a * symmetricWeight P g r := by
  have havoid {J : Finset ι} {k : ℕ} (hJ : J ∈ P.powersetCard k) : a ∉ J :=
    fun h => ha ((Finset.mem_powersetCard.mp hJ).1 h)
  have hdis : Disjoint (P.powersetCard (r + 1)) ((P.powersetCard r).image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro J hJ he
    obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp he
    exact havoid hJ (Finset.mem_insert_self a K)
  have hinj : Set.InjOn (insert a) (P.powersetCard r : Set (Finset ι)) := by
    intro J hJ K hK h
    ext b
    have hb : b ∈ insert a J ↔ b ∈ insert a K := by rw [h]
    by_cases he : b = a
    · subst b
      simp only [havoid hJ, havoid hK]
    · simpa only [Finset.mem_insert, he, false_or] using hb
  unfold symmetricWeight
  rw [Finset.powersetCard_succ_insert ha r, Finset.sum_union hdis, Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro J hJ
  rw [Finset.prod_insert (havoid hJ)]

private theorem pow_add_ge_two_terms {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (r : ℕ) :
    u ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * v * u ^ r ≤ (u + v) ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp : u ^ (r + 1) ≤ (u + v) ^ (r + 1) :=
      pow_le_pow_left₀ hu (le_add_of_nonneg_right hv) _
    calc
      _ = u * (u ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * v * u ^ r) + v * u ^ (r + 1) := by
        simp only [Nat.cast_add, Nat.cast_one, pow_succ]
        ring
      _ ≤ u * (u + v) ^ (r + 1) + v * (u + v) ^ (r + 1) :=
        (add_le_add) (mul_le_mul_of_nonneg_left ih hu) (mul_le_mul_of_nonneg_left hp hv)
      _ = _ := by
        simp only [pow_succ]
        ring

private theorem factorial_mul_symmetricWeight_le {ι : Type*} (P : Finset ι) (g : ι → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p) : ∀ r : ℕ,
    (r.factorial : ℝ) * symmetricWeight P g r ≤ (∑ p ∈ P, g p) ^ r := by
  classical
  revert hg
  induction P using Finset.induction_on with
  | empty =>
    intro _ r
    cases r with
    | zero => simp [symmetricWeight]
    | succ r =>
      have hP : (∅ : Finset ι).powersetCard (r + 1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [symmetricWeight, hP]
  | @insert a P ha ih =>
    intro hg r
    cases r with
    | zero => simp [symmetricWeight]
    | succ r =>
      let u : ℝ := ∑ p ∈ P, g p
      have hgP : ∀ p ∈ P, 0 ≤ g p := fun p hp => hg p (Finset.mem_insert_of_mem hp)
      have hu : 0 ≤ u := Finset.sum_nonneg hgP
      have hva : 0 ≤ g a := hg a (Finset.mem_insert_self a P)
      have hmul : 0 ≤ ((r + 1 : ℕ) : ℝ) * g a := mul_nonneg (Nat.cast_nonneg _) hva
      rw [symmetricWeight_insert_succ ha g r, Finset.sum_insert ha]
      calc
        _ = ((r + 1).factorial : ℝ) * symmetricWeight P g (r + 1) +
            ((r + 1 : ℕ) : ℝ) * g a * ((r.factorial : ℝ) * symmetricWeight P g r) := by
          simp only [Nat.factorial_succ, Nat.cast_mul]
          ring
        _ ≤ u ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * g a * u ^ r :=
          (add_le_add) (ih hgP (r + 1)) (mul_le_mul_of_nonneg_left (ih hgP r) hmul)
        _ ≤ (u + g a) ^ (r + 1) := pow_add_ge_two_terms hu hva r
        _ = _ := by rw [add_comm u (g a)]

theorem sum_powersetCard_prod_le_pow_div_factorial {ι : Type*} (P : Finset ι) (g : ι → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p) (r : ℕ) :
    (∑ J ∈ P.powersetCard r, ∏ p ∈ J, g p) ≤
      (∑ p ∈ P, g p) ^ r / (r.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  apply (le_div_iff₀ hfac).mpr
  simpa only [symmetricWeight, mul_comm (r.factorial : ℝ)] using factorial_mul_symmetricWeight_le P g hg r

end PrimeUniformity

end

section
namespace Jsp000881

export PrimeUniformity (sum_powersetCard_prod_le_pow_div_factorial)

end Jsp000881

end

section
namespace PrimeUniformity

open scoped BigOperators

def dyadicPrimeBlock (n : ℕ) : Finset ℕ :=
  (Finset.Ioc ((2 : ℕ) ^ n) ((2 : ℕ) ^ (n + 1))).filter Nat.Prime

theorem mem_dyadicPrimeBlock {n p : ℕ} :
    p ∈ dyadicPrimeBlock n ↔ (2 : ℕ) ^ n < p ∧ p ≤ 2 * (2 : ℕ) ^ n ∧ p.Prime := by
  simp only [dyadicPrimeBlock, Finset.mem_filter, Finset.mem_Ioc, pow_succ, and_assoc]
  rw [mul_comm ((2 : ℕ) ^ n) 2]

private theorem prime_not_dvd_factorial {p m : ℕ} (hp : p.Prime) (hm : m < p) :
    ¬p ∣ m.factorial := by
  revert hm
  induction m with
  | zero =>
    intro _
    simpa using hp.not_dvd_one
  | succ m ih =>
    intro hm hd
    rw [Nat.factorial_succ, hp.dvd_mul] at hd
    rcases hd with hd | hd
    · exact hm.not_ge (Nat.le_of_dvd (Nat.succ_pos m) hd)
    · exact ih ((Nat.lt_succ_self m).trans hm) hd

private theorem prime_dvd_middle_choose {p m : ℕ} (hp : p.Prime) (hlo : m < p)
    (hhi : p ≤ m + m) : p ∣ (m + m).choose m := by
  have hfactorial : p ∣ (m + m).factorial := Nat.dvd_factorial hp.pos hhi
  rw [← Nat.add_choose_mul_factorial_mul_factorial m m] at hfactorial
  have hn := prime_not_dvd_factorial hp hlo
  exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hfactorial).resolve_right hn)).resolve_right hn

theorem dyadicPrimeBlock_card_mul (n : ℕ) :
    n * (dyadicPrimeBlock n).card ≤ 2 * (2 : ℕ) ^ n := by
  let m : ℕ := (2 : ℕ) ^ n
  let P := dyadicPrimeBlock n
  have hmem {p : ℕ} (hp : p ∈ P) : m < p ∧ p ≤ m + m ∧ p.Prime :=
    by simpa only [two_mul] using mem_dyadicPrimeBlock.mp hp
  have hdiv : (∏ p ∈ P, p) ∣ (m + m).choose m :=
    Finset.prod_primes_dvd ((m + m).choose m)
      (fun _ hp => (hmem hp).2.2.prime)
      (fun _ hp => prime_dvd_middle_choose (hmem hp).2.2 (hmem hp).1 (hmem hp).2.1)
  have hchoose_pos : 0 < (m + m).choose m := Nat.choose_pos (Nat.le_add_right _ _)
  have hchoose_top : (m + m).choose m ≤ (2 : ℕ) ^ (m + m) := by
    rw [← Nat.sum_range_choose (m + m)]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right m m)))
  have hpower : (2 : ℕ) ^ (n * P.card) ≤ (2 : ℕ) ^ (m + m) := by
    rw [pow_mul]
    calc
      _ ≤ ∏ p ∈ P, p := Finset.pow_card_le_prod P id m (fun _ hp => (hmem hp).1.le)
      _ ≤ (m + m).choose m := Nat.le_of_dvd hchoose_pos hdiv
      _ ≤ _ := hchoose_top
  have hcard : n * P.card ≤ m + m :=
    (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp hpower
  simpa only [two_mul] using hcard

theorem dyadicPrimeBlock_reciprocal_sum_le (n : ℕ) (hn : 0 < n) :
    (∑ p ∈ dyadicPrimeBlock n, (1 : ℝ) / (p : ℝ)) ≤ 2 / (n : ℝ) := by
  let m : ℕ := (2 : ℕ) ^ n
  let P := dyadicPrimeBlock n
  have hm : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (show 0 < m from pow_pos (by decide : (0 : ℕ) < 2) _)
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcard : (n : ℝ) * (P.card : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast dyadicPrimeBlock_card_mul n
  calc
    _ ≤ ∑ _p ∈ P, (1 : ℝ) / (m : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le hm (by exact_mod_cast (mem_dyadicPrimeBlock.mp hp).1.le)
    _ = (P.card : ℝ) / (m : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]
    _ ≤ _ := (div_le_div_iff₀ hm hn').mpr (by simpa only [mul_comm (P.card : ℝ) (n : ℝ)] using hcard)

end PrimeUniformity

end
