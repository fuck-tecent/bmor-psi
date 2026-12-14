import Mathlib
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionPrep1
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.Range1
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
















namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter Complex
open scoped BigOperators Topology Classical ComplexConjugate

noncomputable section



section DivisorHelpers

lemma divisors_card_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ n.divisors.card := by
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  exact Finset.card_pos.mpr ⟨1, h1⟩

lemma divisors_rpow_le_pow_ceil {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (_hB : 0 ≤ B) :
    ((n.divisors.card : ℝ) ^ B) ≤ ((n.divisors.card : ℝ) ^ ⌈B⌉₊) := by
  have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil B)

lemma sum_divisors_rpow_le {B : ℝ} (hB : 0 ≤ B) {X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ B)) ≤
      (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ ⌈B⌉₊) := by
  calc (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ B))
      ≤ ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ ⌈B⌉₊) := by
        apply Finset.sum_le_sum
        intro n hn
        exact divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp hn).1 hB
    _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ ⌈B⌉₊) :=
        sum_divisors_pow_le_log ⌈B⌉₊ hX

lemma sum_divisors_rpow_div_le {B : ℝ} (hB : 0 ≤ B) {X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ B) / (n : ℝ)) ≤
      (1 + Real.log (X : ℝ)) ^ (2 ^ ⌈B⌉₊) := by
  calc (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ B) / (n : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ ⌈B⌉₊) / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        exact div_le_div_of_nonneg_right (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp hn).1 hB)
          (Nat.cast_nonneg _)
    _ ≤ (1 + Real.log (X : ℝ)) ^ (2 ^ ⌈B⌉₊) :=
        ExceptionalModuli.sum_divisors_pow_div_le ⌈B⌉₊ X hX

lemma sum_divisors_rpow_div_totient_le {B : ℝ} (hB : 0 ≤ B) {X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ B) / (n.totient : ℝ)) ≤
      2 * (1 + Real.log (X : ℝ)) ^ (2 ^ ⌈B⌉₊ + 1) := by
  calc (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ B) / (n.totient : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ ⌈B⌉₊) / (n.totient : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        exact div_le_div_of_nonneg_right (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp hn).1 hB)
          (Nat.cast_nonneg _)
    _ ≤ 2 * (1 + Real.log (X : ℝ)) ^ (2 ^ ⌈B⌉₊ + 1) :=
        ExceptionalModuli.sum_divisors_pow_div_totient_le ⌈B⌉₊ X hX

lemma divisors_rpow_le_rpow {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℝ) ^ B) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, hbd⟩ := ExceptionalModuli.divisors_card_pow_le_rpow ⌈B⌉₊ hε
  exact ⟨C, hC, fun n hn => (divisors_rpow_le_pow_ceil hn hB).trans (hbd n hn)⟩


lemma disp_card_ap_Icc_le (X q : ℕ) (hq : 1 ≤ q) (a : ℤ) :
    ((Finset.Icc 1 X).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card ≤ X / q + 1 := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  let r : ℕ := (a % (q : ℤ)).toNat
  have hr_eq : (r : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hq0)
  have hr_lt : r < q := by
    have hlt : a % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos a (by exact_mod_cast hq)
    exact_mod_cast hr_eq ▸ hlt
  have hfilt : (Finset.Icc 1 X).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)) =
      (Finset.Icc 1 X).filter (fun n : ℕ => n % q = r) := by
    ext n; simp only [Finset.mem_filter]; refine and_congr_right fun _ => ?_
    rw [← Int.modEq_iff_dvd, Int.ModEq, eq_comm]
    constructor
    · intro h; have : ((n % q : ℕ) : ℤ) = (r : ℤ) := by rw [Int.natCast_emod, hr_eq]; exact h
      exact_mod_cast this
    · intro h; rw [← hr_eq, ← h, Int.natCast_emod]
  rw [hfilt]

  have hinj : Set.InjOn (fun n : ℕ => n / q)
      (((Finset.Icc 1 X).filter (fun n : ℕ => n % q = r) : Finset ℕ) : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := (Finset.mem_filter.mp hn₁).2
    have h2 := (Finset.mem_filter.mp hn₂).2
    have hdiv1 := Nat.div_add_mod n₁ q
    have hdiv2 := Nat.div_add_mod n₂ q
    dsimp only at heq
    rw [← hdiv1, ← hdiv2, heq, h1, h2]
  have hmaps : ((Finset.Icc 1 X).filter (fun n : ℕ => n % q = r)).image (fun n : ℕ => n / q) ⊆
      Finset.range (X / q + 1) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnX))
  calc ((Finset.Icc 1 X).filter (fun n : ℕ => n % q = r)).card
      = (((Finset.Icc 1 X).filter (fun n : ℕ => n % q = r)).image (fun n : ℕ => n / q)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (X / q + 1)).card := Finset.card_le_card hmaps
    _ = X / q + 1 := Finset.card_range _


lemma card_ap_dyadicIoc_le {N : ℝ} {q : ℕ} (hq1 : 1 ≤ q) (hqN : (q : ℝ) ≤ N) (b : ℕ) :
    (((dyadicIoc N).filter (fun n : ℕ => n % q = b)).card : ℝ) ≤ 3 * N / (q : ℝ) := by
  have hsub : (dyadicIoc N).filter (fun n : ℕ => n % q = b) ⊆
      (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - (b : ℤ))) := by
    intro n hn
    obtain ⟨hdy, hmod⟩ := Finset.mem_filter.mp hn
    obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hdy
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, ?_⟩
    rw [← Int.modEq_iff_dvd, Int.ModEq]
    have hq0 : 0 < q := by omega
    by_cases hbq : b < q
    · have : (b : ℤ) % (q : ℤ) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hbq)
      rw [this, ← Int.natCast_emod, hmod]
    · exfalso; have := Nat.mod_lt n hq0; omega
  have hcard : ((dyadicIoc N).filter (fun n : ℕ => n % q = b)).card ≤ ⌊2 * N⌋₊ / q + 1 :=
    (Finset.card_le_card hsub).trans (disp_card_ap_Icc_le ⌊2 * N⌋₊ q hq1 (b : ℤ))
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hdiv : ((⌊2 * N⌋₊ / q : ℕ) : ℝ) ≤ 2 * N / (q : ℝ) := by
    rw [le_div_iff₀ hqpos]
    calc ((⌊2 * N⌋₊ / q : ℕ) : ℝ) * (q : ℝ)
        ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊2 * N⌋₊ q
      _ ≤ 2 * N := Nat.floor_le (by linarith)
  have h1 : (1 : ℝ) ≤ N / (q : ℝ) := (one_le_div hqpos).mpr hqN
  have hcardR : (((dyadicIoc N).filter (fun n : ℕ => n % q = b)).card : ℝ) ≤
      ((⌊2 * N⌋₊ / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have hadd : 2 * N / (q : ℝ) + N / (q : ℝ) = 3 * N / (q : ℝ) := by ring
  linarith

lemma dyadicIoc_subset_Icc_nonneg (N : ℝ) : dyadicIoc N ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := by
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
  exact Finset.mem_Icc.mpr ⟨by omega, h2⟩

lemma dyadicIoc_subset_Icc {N : ℝ} (_hN : 1 ≤ N) : dyadicIoc N ⊆ Finset.Icc 1 ⌊2 * N⌋₊ :=
  dyadicIoc_subset_Icc_nonneg N

end DivisorHelpers



section RoughModuli


def IsSmoothLe (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z


def smoothPart (z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z), p ^ (n.factorization p)


def roughPart (z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ z), p ^ (n.factorization p)

lemma smoothPart_mul_roughPart (z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    smoothPart z n * roughPart z n = n := by
  unfold smoothPart roughPart
  rw [Finset.prod_filter_mul_prod_filter_not]
  have h := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at h

lemma smoothPart_pos (z : ℝ) {n : ℕ} (hn : n ≠ 0) : 1 ≤ smoothPart z n := by
  have hmul := smoothPart_mul_roughPart z hn
  exact Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hmul; exact hn hmul.symm)

lemma roughPart_pos (z : ℝ) {n : ℕ} (hn : n ≠ 0) : 1 ≤ roughPart z n := by
  have hmul := smoothPart_mul_roughPart z hn
  exact Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hmul; exact hn hmul.symm)

lemma smoothPart_isSmoothLe (z : ℝ) {n : ℕ} (hn : n ≠ 0) : IsSmoothLe z (smoothPart z n) := by
  intro p hp hdvd
  have hmem : p ∈ (smoothPart z n).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.pos_iff_ne_zero.mp (smoothPart_pos z hn)⟩

  have hpf_sub : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
      ∀ f : ℕ → ℕ, ∀ r : ℕ, r.Prime → r ∣ (∏ q ∈ S, q ^ f q) → r ∈ S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _ r hr hd
      simp at hd
      exact absurd hd hr.ne_one
    | insert a s has ih =>
      intro hS f r hr hd
      rw [Finset.prod_insert has] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have hra : r ∣ a := hr.dvd_of_dvd_pow h1
        have haPr := hS a (Finset.mem_insert_self a s)
        have hreq : r = a := (Nat.prime_dvd_prime_iff_eq hr haPr).mp hra
        exact hreq ▸ Finset.mem_insert_self a s
      · exact Finset.mem_insert_of_mem (ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)) f r hr h2)
  have hp_in := hpf_sub (n.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ z))
    (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
    n.factorization p hp hdvd
  exact (Finset.mem_filter.mp hp_in).2

lemma roughPart_isRoughGt (z : ℝ) {n : ℕ} (_hn : n ≠ 0) : IsRoughGt z (roughPart z n) := by
  intro p hp hdvd
  have hpf_sub : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
      ∀ f : ℕ → ℕ, ∀ r : ℕ, r.Prime → r ∣ (∏ q ∈ S, q ^ f q) → r ∈ S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _ r hr hd
      simp at hd
      exact absurd hd hr.ne_one
    | insert a s has ih =>
      intro hS f r hr hd
      rw [Finset.prod_insert has] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have hra : r ∣ a := hr.dvd_of_dvd_pow h1
        have haPr := hS a (Finset.mem_insert_self a s)
        have hreq : r = a := (Nat.prime_dvd_prime_iff_eq hr haPr).mp hra
        exact hreq ▸ Finset.mem_insert_self a s
      · exact Finset.mem_insert_of_mem (ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)) f r hr h2)
  have hp_in := hpf_sub (n.primeFactors.filter (fun q : ℕ => ¬ (q : ℝ) ≤ z))
    (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
    n.factorization p hp hdvd
  exact lt_of_not_ge (Finset.mem_filter.mp hp_in).2

lemma smoothPart_coprime_roughPart (z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    Nat.Coprime (smoothPart z n) (roughPart z n) := by
  refine Nat.coprime_of_dvd fun p hp hd1 hd2 => ?_
  have h1 := smoothPart_isSmoothLe z hn p hp hd1
  have h2 := roughPart_isRoughGt z hn p hp hd2
  linarith




private lemma sum_smooth_euler_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (α : ℕ → ℝ) (hα0 : ∀ p ∈ P, 0 ≤ α p) (hα1 : ∀ p ∈ P, α p < 1) :
    ∀ X : ℕ, (∑ s ∈ (Finset.Icc 1 X).filter (fun s => s.primeFactors ⊆ P),
        ∏ p ∈ P, (α p) ^ (s.factorization p)) ≤
      ∏ p ∈ P, (1 - α p)⁻¹ := by
  induction P using Finset.induction_on with
  | empty =>
    intro X
    have hsub : (Finset.Icc 1 X).filter (fun s => s.primeFactors ⊆ ∅) ⊆ {1} := by
      intro s hs
      obtain ⟨hI, hpf⟩ := Finset.mem_filter.mp hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hI).1
      have hemp : s.primeFactors = ∅ := Finset.subset_empty.mp hpf
      have hs_eq : s = 1 := by
        by_contra hne
        have hp := Nat.minFac_prime hne
        have hmem : s.minFac ∈ s.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd s, by omega⟩
        rw [hemp] at hmem; simp at hmem
      exact Finset.mem_singleton.mpr hs_eq
    calc (∑ s ∈ (Finset.Icc 1 X).filter (fun s => s.primeFactors ⊆ ∅), (1 : ℝ))
        ≤ ∑ _s ∈ ({1} : Finset ℕ), (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le_one)
      _ = 1 := by simp
  | insert q t hqt ih =>
    intro X
    have hqPr : q.Prime := hP q (Finset.mem_insert_self q t)
    have htPr : ∀ p ∈ t, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hαq0 : 0 ≤ α q := hα0 q (Finset.mem_insert_self q t)
    have hαq1 : α q < 1 := hα1 q (Finset.mem_insert_self q t)
    have hαt0 : ∀ p ∈ t, 0 ≤ α p := fun p hp => hα0 p (Finset.mem_insert_of_mem hp)
    have hαt1 : ∀ p ∈ t, α p < 1 := fun p hp => hα1 p (Finset.mem_insert_of_mem hp)

    let S := (Finset.Icc 1 X).filter (fun s => s.primeFactors ⊆ insert q t)
    have hmaps : ∀ s ∈ S, s.factorization q ∈ Finset.range (X + 1) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
      have hsX : s ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
      have hle : s.factorization q ≤ s := by
        have hpow : q ^ (s.factorization q) ≤ s :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd s q)
        have hlt : s.factorization q < q ^ (s.factorization q) :=
          Nat.lt_pow_self hqPr.one_lt
        omega
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib_le : ∀ k ∈ Finset.range (X + 1),
        (∑ s ∈ S.filter (fun s => s.factorization q = k),
            ∏ p ∈ insert q t, (α p) ^ (s.factorization p)) ≤
          (α q) ^ k * ∏ p ∈ t, (1 - α p)⁻¹ := by
      intro k _
      have hterm : ∀ s ∈ S.filter (fun s => s.factorization q = k),
          (∏ p ∈ insert q t, (α p) ^ (s.factorization p)) =
            (α q) ^ k * ∏ p ∈ t, (α p) ^ ((s / q ^ k).factorization p) := by
        intro s hs
        obtain ⟨hsS, hfk⟩ := Finset.mem_filter.mp hs
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hsS).1).1
        rw [Finset.prod_insert hqt, hfk]
        congr 1
        apply Finset.prod_congr rfl
        intro p hp
        have hpq : p ≠ q := fun h => hqt (h ▸ hp)
        have hdvd : q ^ k ∣ s := hfk ▸ Nat.ordProj_dvd s q
        have hmul : q ^ k * (s / q ^ k) = s := Nat.mul_div_cancel' hdvd
        have hne1 : q ^ k ≠ 0 := (pow_pos hqPr.pos k).ne'
        have hne2 : s / q ^ k ≠ 0 := fun h => by rw [h, mul_zero] at hmul; omega
        have hfac := Nat.factorization_mul hne1 hne2
        rw [hmul] at hfac
        have hfp := congrArg (fun f : ℕ →₀ ℕ => f p) hfac
        simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul] at hfp
        have hq0 : q.factorization p = 0 := by
          simp [hqPr.factorization, hpq.symm]
        rw [hq0, mul_zero, zero_add] at hfp
        rw [hfp]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hαq0 k)

      have hinj : Set.InjOn (fun s => s / q ^ k)
          ((S.filter (fun s => s.factorization q = k) : Finset ℕ) : Set ℕ) := by
        intro s₁ hs₁ s₂ hs₂ heq
        have h1 : q ^ k ∣ s₁ := (Finset.mem_filter.mp hs₁).2 ▸ Nat.ordProj_dvd s₁ q
        have h2 : q ^ k ∣ s₂ := (Finset.mem_filter.mp hs₂).2 ▸ Nat.ordProj_dvd s₂ q
        dsimp only at heq
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      have hmaps_t : (S.filter (fun s => s.factorization q = k)).image (fun s => s / q ^ k) ⊆
          (Finset.Icc 1 X).filter (fun m => m.primeFactors ⊆ t) := by
        intro m hm
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hsS, hfk⟩ := Finset.mem_filter.mp hs
        obtain ⟨hsI, hspf⟩ := Finset.mem_filter.mp hsS
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hsI).1
        have hsX : s ≤ X := (Finset.mem_Icc.mp hsI).2
        have hdvd : q ^ k ∣ s := hfk ▸ Nat.ordProj_dvd s q
        have hmul : q ^ k * (s / q ^ k) = s := Nat.mul_div_cancel' hdvd
        have hm0 : s / q ^ k ≠ 0 := fun h => by rw [h, mul_zero] at hmul; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, (Nat.div_le_self s _).trans hsX⟩, ?_⟩
        intro p hp
        have hpPr := Nat.prime_of_mem_primeFactors hp
        have hpDvd := Nat.dvd_of_mem_primeFactors hp
        have hpS : p ∈ s.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpPr, hpDvd.trans (Nat.div_dvd_of_dvd hdvd), by omega⟩
        rcases Finset.mem_insert.mp (hspf hpS) with hpeq | hpt
        · exfalso
          rw [hpeq] at hpDvd
          have hqDvd : q ^ (k + 1) ∣ s := by
            rw [pow_succ, ← hmul]; exact Nat.mul_dvd_mul_left (q ^ k) hpDvd
          have hle := (hqPr.pow_dvd_iff_le_factorization (by omega)).mp hqDvd
          omega
        · exact hpt
      calc (∑ s ∈ S.filter (fun s => s.factorization q = k),
              ∏ p ∈ t, (α p) ^ ((s / q ^ k).factorization p))
          = ∑ m ∈ (S.filter (fun s => s.factorization q = k)).image (fun s => s / q ^ k),
              ∏ p ∈ t, (α p) ^ (m.factorization p) :=
            (Finset.sum_image (f := fun m : ℕ => ∏ p ∈ t, (α p) ^ (m.factorization p))
              (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.primeFactors ⊆ t),
              ∏ p ∈ t, (α p) ^ (m.factorization p) :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps_t
              (fun _ _ _ => Finset.prod_nonneg (fun p hp => pow_nonneg (hαt0 p hp) _))
        _ ≤ ∏ p ∈ t, (1 - α p)⁻¹ := ih htPr hαt0 hαt1 X
    calc (∑ k ∈ Finset.range (X + 1),
            ∑ s ∈ S.filter (fun s => s.factorization q = k),
              ∏ p ∈ insert q t, (α p) ^ (s.factorization p))
        ≤ ∑ k ∈ Finset.range (X + 1), (α q) ^ k * ∏ p ∈ t, (1 - α p)⁻¹ :=
          Finset.sum_le_sum hfib_le
      _ = (∑ k ∈ Finset.range (X + 1), (α q) ^ k) * ∏ p ∈ t, (1 - α p)⁻¹ := (Finset.sum_mul ..).symm
      _ ≤ (1 - α q)⁻¹ * ∏ p ∈ t, (1 - α p)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_
            (Finset.prod_nonneg (fun p hp => inv_nonneg.mpr (by linarith [hαt1 p hp])))
          have hgeom := geom_sum_eq (ne_of_lt hαq1) (X + 1)
          have h1 : (α q) ^ (X + 1) - 1 ≤ 0 := by
            have : (α q) ^ (X + 1) ≤ 1 := pow_le_one₀ hαq0 hαq1.le
            linarith
          have h2 : 0 < 1 - α q := by linarith
          rw [hgeom, ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hαq0 (X + 1)]) h2.le
      _ = ∏ p ∈ insert q t, (1 - α p)⁻¹ := (Finset.prod_insert hqt).symm




theorem sum_smooth_inv_ge_y0 {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 16 ≤ x → ∀ (X : ℕ),
      (∑ s ∈ (Finset.Icc 1 X).filter (fun s => IsSmoothLe (z0Param x) s ∧ y0Param x ≤ (s : ℝ)),
          (1 : ℝ) / (s : ℝ)) ≤
        C / (Real.log x) ^ A := by
  obtain ⟨M_mert, _, C_mert, hCmert_pos, _, hmert⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

  have hlogz_tend : Tendsto (fun x : ℝ => Real.log (z0Param x)) atTop atTop := by
    have h1 : Tendsto (fun y : ℝ => y / (Real.log y) ^ 3) atTop atTop := by
      have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
      have h3 := h0.pow 3
      rw [zero_pow (by decide)] at h3
      have hpos : Tendsto (fun y : ℝ => (Real.log y) ^ 3 / y) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · refine h3.congr' ?_
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
          rw [div_pow, ← Real.rpow_natCast (y ^ (1 / 3 : ℝ)), ← Real.rpow_mul (by linarith)]
          norm_num
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
          exact Set.mem_Ioi.mpr (div_pos (pow_pos (Real.log_pos hy) 3) (by linarith))
      refine (Tendsto.inv_tendsto_nhdsGT_zero hpos).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y _
      simp
    refine (h1.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    unfold z0Param
    rw [Real.log_rpow (by linarith)]
    ring

  have hdec_tend : Tendsto (fun x : ℝ => (Real.log x) ^ (A + 6) *
      Real.exp (-((Real.log (Real.log x)) ^ 2))) atTop (𝓝 0) := by
    have hquad : Tendsto (fun u : ℝ => (A + 6) * u - u ^ 2) atTop atBot := by
      rw [Filter.tendsto_atBot]
      intro B
      filter_upwards [eventually_ge_atTop (max (A + 7) (|B| + 1))] with u hu
      have h1 : A + 7 ≤ u := (le_max_left _ _).trans hu
      have h2 : |B| + 1 ≤ u := (le_max_right _ _).trans hu
      have h3 : -u ≤ B := by linarith [neg_le_abs B]
      have h4 : u * (u - (A + 6)) ≥ u := by nlinarith
      nlinarith
    have hexp0 : Tendsto (fun u : ℝ => Real.exp ((A + 6) * u - u ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hquad
    have hcomp := hexp0.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.rpow_def_of_pos hlogx, ← Real.exp_add]
    congr 1; ring
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hlogz_tend.eventually (eventually_ge_atTop (2 : ℝ)))
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (hdec_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  set X₀ := max 16 (max X₁ X₂)

  let C_big : ℝ := 4 ^ 3 * Real.exp (6 * (M_mert + C_mert))

  let P₀ : Finset ℕ := (Finset.Icc 2 ⌊X₀⌋₊).filter Nat.Prime
  let C_small : ℝ := (∏ p ∈ P₀, (1 - (1 : ℝ) / (p : ℝ))⁻¹) * (Real.log X₀) ^ A
  refine ⟨max C_big (max C_small 1), by positivity, ?_⟩
  intro x hx X
  have hx1 : 1 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hllx : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
  by_cases hbig : X₀ ≤ x
  ·
    have hlogz_ge2 : 2 ≤ Real.log (z0Param x) :=
      hX₁ x ((le_max_left X₁ X₂).trans ((le_max_right 16 _).trans hbig))
    have hdec_lt1 : (Real.log x) ^ (A + 6) * Real.exp (-((Real.log (Real.log x)) ^ 2)) < 1 :=
      hX₂ x ((le_max_right X₁ X₂).trans ((le_max_right 16 _).trans hbig))
    have hz0_pos : 0 < z0Param x := Real.rpow_pos_of_pos (by linarith) _
    have hz0_ge3 : 3 ≤ ⌊z0Param x⌋₊ := by
      have he2 : (3 : ℝ) < Real.exp 2 := by
        have := Real.exp_one_gt_d9
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have hz0_gt3 : 3 < z0Param x := by
        calc (3 : ℝ) < Real.exp 2 := he2
          _ ≤ Real.exp (Real.log (z0Param x)) := Real.exp_le_exp.mpr hlogz_ge2
          _ = z0Param x := Real.exp_log hz0_pos
      exact Nat.le_floor hz0_gt3.le
    set η : ℝ := 1 / Real.log (z0Param x)
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 2 := by
      dsimp [η]; exact one_div_le_one_div_of_le (by norm_num) hlogz_ge2
    let P : Finset ℕ := (Finset.Icc 2 ⌊z0Param x⌋₊).filter Nat.Prime
    have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    let α : ℕ → ℝ := fun p => ((p : ℝ) ^ (1 - η))⁻¹
    have hα0 : ∀ p ∈ P, 0 ≤ α p := fun p _ => by dsimp [α]; positivity
    have hα1 : ∀ p ∈ P, α p < 1 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_pr p hp).two_le
      dsimp [α]
      rw [inv_lt_one_iff₀]
      right
      exact Real.one_lt_rpow (by linarith) (by linarith)

    have hrankin :
        (∑ s ∈ (Finset.Icc 1 X).filter (fun s => IsSmoothLe (z0Param x) s ∧ y0Param x ≤ (s : ℝ)),
            (1 : ℝ) / (s : ℝ)) ≤
          (y0Param x) ^ (-η) *
            ∑ s ∈ (Finset.Icc 1 X).filter (fun s => s.primeFactors ⊆ P),
              ∏ p ∈ P, (α p) ^ (s.factorization p) := by
      rw [Finset.mul_sum]
      have hsub : (Finset.Icc 1 X).filter (fun s => IsSmoothLe (z0Param x) s ∧ y0Param x ≤ (s : ℝ)) ⊆
          (Finset.Icc 1 X).filter (fun s => s.primeFactors ⊆ P) := by
        intro s hs
        obtain ⟨hI, hsm, _⟩ := Finset.mem_filter.mp hs
        refine Finset.mem_filter.mpr ⟨hI, fun p hp => ?_⟩
        have hpPr := Nat.prime_of_mem_primeFactors hp
        have hpDvd := Nat.dvd_of_mem_primeFactors hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpPr.two_le, Nat.le_floor (hsm p hpPr hpDvd)⟩, hpPr⟩
      refine (Finset.sum_le_sum fun s hs => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ =>
          mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)
            (Finset.prod_nonneg (fun p hp => pow_nonneg (hα0 p hp) _))))
      obtain ⟨hI, hsm, hge⟩ := Finset.mem_filter.mp hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hI).1
      have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
      have hy0_pos : 0 < y0Param x := Real.rpow_pos_of_pos (by linarith) _
      have hprod_eq : (∏ p ∈ P, (α p) ^ (s.factorization p)) = ((s : ℝ) ^ (1 - η))⁻¹ := by
        have hs_fac : s = ∏ p ∈ P, p ^ (s.factorization p) := by
          have h1 := Nat.prod_factorization_pow_eq_self (by omega : s ≠ 0)
          rw [Finsupp.prod, Nat.support_factorization] at h1
          conv_lhs => rw [← h1]
          apply Finset.prod_subset
          · intro p hp
            have hpPr := Nat.prime_of_mem_primeFactors hp
            have hpDvd := Nat.dvd_of_mem_primeFactors hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpPr.two_le, Nat.le_floor (hsm p hpPr hpDvd)⟩, hpPr⟩
          · intro p hpP hpnot
            have : s.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hdvd =>
              hpnot (Nat.mem_primeFactors.mpr ⟨hP_pr p hpP, hdvd, by omega⟩))
            simp [this]
        have hsR : (s : ℝ) = ∏ p ∈ P, (p : ℝ) ^ (s.factorization p) := by
          conv_lhs => rw [hs_fac]
          push_cast; rfl
        have hprod_rpow : ∀ (T : Finset ℕ) (f : ℕ → ℝ), (∀ p ∈ T, 0 ≤ f p) →
            (∏ p ∈ T, f p) ^ (1 - η) = ∏ p ∈ T, (f p) ^ (1 - η) := by
          intro T f
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | insert a t hat ih =>
            intro h
            rw [Finset.prod_insert hat, Finset.prod_insert hat,
                Real.mul_rpow (h a (Finset.mem_insert_self a t))
                  (Finset.prod_nonneg (fun p hp => h p (Finset.mem_insert_of_mem hp))),
                ih (fun p hp => h p (Finset.mem_insert_of_mem hp))]
        rw [hsR, hprod_rpow P (fun p => (p : ℝ) ^ (s.factorization p)) (fun _ _ => by positivity),
            ← Finset.prod_inv_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        dsimp [α]
        rw [inv_pow, ← Real.rpow_natCast ((p : ℝ) ^ (1 - η)), ← Real.rpow_mul (Nat.cast_nonneg p),
            ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
      rw [hprod_eq]
      have h1 : (y0Param x) ^ (-η) * ((s : ℝ) ^ (1 - η))⁻¹ ≥ (s : ℝ) ^ (-η) * ((s : ℝ) ^ (1 - η))⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Real.rpow_neg hy0_pos.le, Real.rpow_neg hspos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hy0_pos _) (Real.rpow_le_rpow hy0_pos.le hge hη_pos.le)
      have h2 : (s : ℝ) ^ (-η) * ((s : ℝ) ^ (1 - η))⁻¹ = (1 : ℝ) / (s : ℝ) := by
        rw [← Real.rpow_neg hspos.le, ← Real.rpow_add hspos, show -η + -(1 - η) = (-1 : ℝ) by ring,
            Real.rpow_neg_one, one_div]
      linarith

    have heuler := sum_smooth_euler_le P hP_pr α hα0 hα1 X

    have hprod_le : (∏ p ∈ P, (1 - α p)⁻¹) ≤ C_big * (Real.log x) ^ 6 := by
      rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p < 6)]
      have hsmall : (∏ p ∈ P.filter (· < 6), (1 - α p)⁻¹) ≤ 4 ^ 3 := by
        have hsub3 : P.filter (· < 6) ⊆ ({2, 3, 5} : Finset ℕ) := by
          intro p hp
          obtain ⟨hpP, hlt6⟩ := Finset.mem_filter.mp hp
          have hpPr := hP_pr p hpP
          have hp2 := hpPr.two_le
          have : p = 2 ∨ p = 3 ∨ p = 5 := by
            have hne4 : p ≠ 4 := fun h => by rw [h] at hpPr; norm_num at hpPr
            omega
          rcases this with rfl | rfl | rfl <;> simp
        have hterm : ∀ p ∈ P.filter (· < 6), (1 - α p)⁻¹ ≤ (4 : ℝ) := by
          intro p hp
          have hpP := (Finset.mem_filter.mp hp).1
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_pr p hpP).two_le
          have h1mη : (1 : ℝ) / 2 ≤ 1 - η := by linarith
          have hp_pow : (4 : ℝ) / 3 ≤ (p : ℝ) ^ (1 - η) := by
            have hsq : (4 / 3 : ℝ) ^ 2 ≤ 2 := by norm_num
            have h1 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.sqrt_eq_rpow]
              exact Real.le_sqrt_of_sq_le hsq
            exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h1mη).trans
              (Real.rpow_le_rpow (by norm_num) hp2 (by linarith)))
          have hα_le : α p ≤ 3 / 4 := by
            dsimp [α]
            calc ((p : ℝ) ^ (1 - η))⁻¹ ≤ ((4 : ℝ) / 3)⁻¹ := inv_anti₀ (by norm_num) hp_pow
              _ = 3 / 4 := by norm_num
          have hpos : 0 < 1 - α p := by linarith
          rw [inv_le_comm₀ hpos (by norm_num)]
          linarith
        have h1 : (∏ p ∈ P.filter (· < 6), (1 - α p)⁻¹) ≤ ∏ _p ∈ P.filter (· < 6), (4 : ℝ) := by
          have haux : ∀ T : Finset ℕ, (∀ p ∈ T, 0 ≤ (1 - α p)⁻¹ ∧ (1 - α p)⁻¹ ≤ (4 : ℝ)) →
              (∏ p ∈ T, (1 - α p)⁻¹) ≤ ∏ _p ∈ T, (4 : ℝ) := by
            intro T
            induction T using Finset.cons_induction with
            | empty => intro _; simp
            | cons a s ha ih =>
              intro h
              rw [Finset.prod_cons, Finset.prod_cons]
              have ha' := h a (Finset.mem_cons_self a s)
              have hs' := ih (fun p hp => h p (Finset.mem_cons_of_mem hp))
              exact mul_le_mul ha'.2 hs' (Finset.prod_nonneg (fun p hp => (h p (Finset.mem_cons_of_mem hp)).1))
                (by norm_num)
          exact haux _ (fun p hp => ⟨inv_nonneg.mpr (by linarith [hα1 p (Finset.mem_filter.mp hp).1]),
            hterm p hp⟩)
        calc (∏ p ∈ P.filter (· < 6), (1 - α p)⁻¹)
            ≤ 4 ^ (P.filter (· < 6)).card := by simpa using h1
          _ ≤ 4 ^ 3 := pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card hsub3).trans (by decide))
      have hlarge : (∏ p ∈ P.filter (fun p => ¬ p < 6), (1 - α p)⁻¹) ≤
          Real.exp (6 * (M_mert + C_mert)) * (Real.log x) ^ 6 := by
        have hterm : ∀ p ∈ P.filter (fun p => ¬ p < 6), (1 - α p)⁻¹ ≤ Real.exp (6 / (p : ℝ)) := by
          intro p hp
          obtain ⟨hpP, hp6⟩ := Finset.mem_filter.mp hp
          have hp_le_z0 : (p : ℝ) ≤ z0Param x :=
            (Nat.le_floor_iff hz0_pos.le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
          have hp_ge6 : (6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 6 ≤ p)
          have hp_eta : (p : ℝ) ^ η ≤ 3 := by
            calc (p : ℝ) ^ η ≤ (z0Param x) ^ η := Real.rpow_le_rpow (by linarith) hp_le_z0 hη_pos.le
              _ = Real.exp (Real.log (z0Param x) * η) := Real.rpow_def_of_pos hz0_pos η
              _ = Real.exp 1 := by congr 1; dsimp [η]; field_simp [(by linarith : Real.log (z0Param x) ≠ 0)]
              _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
          have hα_le : α p ≤ 3 / (p : ℝ) := by
            dsimp [α]
            rw [← Real.rpow_neg (by linarith), show -(1 - η) = η - 1 by ring,
                Real.rpow_sub (by linarith), Real.rpow_one]
            exact div_le_div_of_nonneg_right hp_eta (by linarith)
          have hα_half : α p ≤ 1 / 2 := hα_le.trans (by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
          have hinv_le : (1 - α p)⁻¹ ≤ 1 + 2 * α p := by
            have hpos : 0 < 1 - α p := by linarith
            rw [inv_le_iff_one_le_mul₀' hpos]
            nlinarith [hα0 p hpP]
          have h2α : 1 + 2 * α p ≤ 1 + 6 / (p : ℝ) := by
            have h23 : 2 * (3 / (p : ℝ)) = 6 / (p : ℝ) := by ring
            linarith
          have hexp : 1 + 6 / (p : ℝ) ≤ Real.exp (6 / (p : ℝ)) := by
            linarith [Real.add_one_le_exp (6 / (p : ℝ))]
          exact hinv_le.trans (h2α.trans hexp)
        have hprod_exp : (∏ p ∈ P.filter (fun p => ¬ p < 6), (1 - α p)⁻¹) ≤
            Real.exp (6 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
          have haux : ∀ T : Finset ℕ, (∀ p ∈ T, 0 ≤ (1 - α p)⁻¹ ∧ (1 - α p)⁻¹ ≤ Real.exp (6 / (p : ℝ))) →
              (∏ p ∈ T, (1 - α p)⁻¹) ≤ ∏ p ∈ T, Real.exp (6 / (p : ℝ)) := by
            intro T
            induction T using Finset.cons_induction with
            | empty => intro _; simp
            | cons a s ha ih =>
              intro h
              rw [Finset.prod_cons, Finset.prod_cons]
              have ha' := h a (Finset.mem_cons_self a s)
              have hs' := ih (fun p hp => h p (Finset.mem_cons_of_mem hp))
              exact mul_le_mul ha'.2 hs' (Finset.prod_nonneg (fun p hp => (h p (Finset.mem_cons_of_mem hp)).1))
                (Real.exp_pos _).le
          have h1 := haux (P.filter (fun p => ¬ p < 6))
            (fun p hp => ⟨inv_nonneg.mpr (by linarith [hα1 p (Finset.mem_filter.mp hp).1]), hterm p hp⟩)
          rw [← Real.exp_sum] at h1
          refine h1.trans (Real.exp_le_exp.mpr ?_)
          have hsub_sum : (∑ p ∈ P.filter (fun p => ¬ p < 6), (6 : ℝ) / (p : ℝ)) ≤
              ∑ p ∈ P, (6 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          refine hsub_sum.trans_eq ?_
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring

        have hmert_N := (hmert ⌊z0Param x⌋₊ hz0_ge3).2.1
        have hlogN_ge1 : 1 ≤ Real.log (⌊z0Param x⌋₊ : ℝ) := by
          have h3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
          have hle : (3 : ℝ) ≤ (⌊z0Param x⌋₊ : ℝ) := by exact_mod_cast hz0_ge3
          have hlt' : 1 < Real.log (⌊z0Param x⌋₊ : ℝ) := by
            simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h3 hle)
          exact hlt'.le
        have hsum_mert : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log x) + M_mert + C_mert := by
          have h1 : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤
              Real.log (Real.log (⌊z0Param x⌋₊ : ℝ)) + M_mert + C_mert / Real.log (⌊z0Param x⌋₊ : ℝ) := by
            have hbound := (abs_sub_le_iff.mp hmert_N).1
            have hle_m := sub_le_iff_le_add.mp hbound
            convert hle_m using 1
            · refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext p; simp [P]
            · ring
          have h2 : C_mert / Real.log (⌊z0Param x⌋₊ : ℝ) ≤ C_mert :=
            div_le_self hCmert_pos.le hlogN_ge1
          have hfl_le_x : (⌊z0Param x⌋₊ : ℝ) ≤ x := by
            have h1' : (⌊z0Param x⌋₊ : ℝ) ≤ z0Param x := Nat.floor_le hz0_pos.le
            have h2' : z0Param x ≤ x := by
              unfold z0Param
              conv_rhs => rw [← Real.rpow_one x]
              refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
              have hll1 : 1 ≤ Real.log (Real.log x) := by
                have h1'' : (Real.log (z0Param x)) = Real.log x / (Real.log (Real.log x)) ^ 3 := by
                  unfold z0Param; rw [Real.log_rpow (by linarith)]; ring



                have he : Real.exp 1 < Real.log 16 := by
                  have h16 : Real.exp (Real.exp 1) < 16 := by


                    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
                    have hlog16 : Real.log 16 = 4 * Real.log 2 := by
                      have : (16 : ℝ) = 2 ^ 4 := by norm_num
                      rw [this, Real.log_pow]; norm_num
                    have he1 := Real.exp_one_lt_d9
                    have hlt : Real.exp 1 < Real.log 16 := by linarith
                    exact (Real.log_lt_log_iff (Real.exp_pos _) (by norm_num)).mp (by simpa using hlt)
                  have := Real.log_lt_log (Real.exp_pos _) h16
                  simpa using this
                have hlogx_ge : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
                have hlt : Real.exp 1 < Real.log x := lt_of_lt_of_le he hlogx_ge
                have hlt' : 1 < Real.log (Real.log x) := by simpa using Real.log_lt_log (Real.exp_pos 1) hlt
                exact hlt'.le
              exact div_le_one_of_le₀ (one_le_pow₀ hll1) (by positivity)
            exact h1'.trans h2'
          have hll_le : Real.log (Real.log (⌊z0Param x⌋₊ : ℝ)) ≤ Real.log (Real.log x) :=
            Real.log_le_log (by linarith) (Real.log_le_log (by positivity) hfl_le_x)
          linarith
        calc (∏ p ∈ P.filter (fun p => ¬ p < 6), (1 - α p)⁻¹)
            ≤ Real.exp (6 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := hprod_exp
          _ ≤ Real.exp (6 * (Real.log (Real.log x) + M_mert + C_mert)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (6 * (M_mert + C_mert)) * Real.exp (6 * Real.log (Real.log x)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = Real.exp (6 * (M_mert + C_mert)) * (Real.log x) ^ 6 := by
              congr 1
              rw [mul_comm, ← Real.rpow_def_of_pos (by linarith : 0 < Real.log x)]
              norm_cast
      calc (∏ p ∈ P.filter (· < 6), (1 - α p)⁻¹) * (∏ p ∈ P.filter (fun p => ¬ p < 6), (1 - α p)⁻¹)
          ≤ (4 ^ 3) * (Real.exp (6 * (M_mert + C_mert)) * (Real.log x) ^ 6) :=
            mul_le_mul hsmall hlarge
              (Finset.prod_nonneg (fun p hp => inv_nonneg.mpr (by linarith [hα1 p (Finset.mem_filter.mp hp).1])))
              (by positivity)
        _ = C_big * (Real.log x) ^ 6 := by dsimp [C_big]; ring

    have hy0_eta : (y0Param x) ^ (-η) = Real.exp (-((Real.log (Real.log x)) ^ 2)) := by
      have hy0_pos : 0 < y0Param x := Real.rpow_pos_of_pos (by linarith) _
      rw [Real.rpow_def_of_pos hy0_pos]
      congr 1
      have hly0 : Real.log (y0Param x) = Real.log x / Real.log (Real.log x) := by
        unfold y0Param; rw [Real.log_rpow (by linarith)]; ring
      have hlz0 : Real.log (z0Param x) = Real.log x / (Real.log (Real.log x)) ^ 3 := by
        unfold z0Param; rw [Real.log_rpow (by linarith)]; ring
      dsimp [η]
      rw [hly0, hlz0]
      have hlogx_ne : Real.log x ≠ 0 := by linarith
      have hllx_ne : Real.log (Real.log x) ≠ 0 := hllx.ne'
      field_simp [hlogx_ne, hllx_ne]
    have hfinal : (y0Param x) ^ (-η) * (C_big * (Real.log x) ^ 6) ≤ C_big / (Real.log x) ^ A := by
      rw [hy0_eta, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) A)]
      have hpow_add : (Real.log x) ^ 6 * (Real.log x) ^ A = (Real.log x) ^ (A + 6) := by
        rw [← Real.rpow_natCast (Real.log x) 6, ← Real.rpow_add (by linarith : 0 < Real.log x)]
        congr 1; push_cast; ring
      calc Real.exp (-((Real.log (Real.log x)) ^ 2)) * (C_big * (Real.log x) ^ 6) * (Real.log x) ^ A
          = C_big * ((Real.log x) ^ (A + 6) * Real.exp (-((Real.log (Real.log x)) ^ 2))) := by
            rw [← hpow_add]; ring
        _ ≤ C_big * 1 := mul_le_mul_of_nonneg_left hdec_lt1.le (by dsimp [C_big]; positivity)
        _ = C_big := mul_one _
    calc (∑ s ∈ (Finset.Icc 1 X).filter (fun s => IsSmoothLe (z0Param x) s ∧ y0Param x ≤ (s : ℝ)),
            (1 : ℝ) / (s : ℝ))
        ≤ (y0Param x) ^ (-η) * (∏ p ∈ P, (1 - α p)⁻¹) :=
          hrankin.trans (mul_le_mul_of_nonneg_left heuler (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _))
      _ ≤ (y0Param x) ^ (-η) * (C_big * (Real.log x) ^ 6) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)
      _ ≤ C_big / (Real.log x) ^ A := hfinal
      _ ≤ max C_big (max C_small 1) / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) A).le
  ·
    have hxle : x ≤ X₀ := (not_le.mp hbig).le
    have hll1 : 1 ≤ Real.log (Real.log x) := by
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hlog16 : Real.log 16 = 4 * Real.log 2 := by
        have : (16 : ℝ) = 2 ^ 4 := by norm_num
        rw [this, Real.log_pow]; norm_num
      have he1 := Real.exp_one_lt_d9
      have hlogx_ge : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
      have hlt : Real.exp 1 < Real.log x := by linarith
      have hlt' : 1 < Real.log (Real.log x) := by simpa using Real.log_lt_log (Real.exp_pos 1) hlt
      exact hlt'.le
    have hz0_le_X0 : z0Param x ≤ X₀ := by
      have h1 : z0Param x ≤ x := by
        unfold z0Param
        conv_rhs => rw [← Real.rpow_one x]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith)
          (div_le_one_of_le₀ (one_le_pow₀ hll1) (by positivity))
      exact h1.trans hxle
    have hP0_pr : ∀ p ∈ P₀, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    let α₀ : ℕ → ℝ := fun p => (1 : ℝ) / (p : ℝ)
    have hα0 : ∀ p ∈ P₀, 0 ≤ α₀ p := fun _ _ => by dsimp [α₀]; positivity
    have hα1 : ∀ p ∈ P₀, α₀ p < 1 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP0_pr p hp).two_le
      dsimp [α₀]; rw [div_lt_one (by linarith)]; linarith
    have heuler0 := sum_smooth_euler_le P₀ hP0_pr α₀ hα0 hα1 X
    have hsub0 : (Finset.Icc 1 X).filter (fun s => IsSmoothLe (z0Param x) s ∧ y0Param x ≤ (s : ℝ)) ⊆
        (Finset.Icc 1 X).filter (fun s => s.primeFactors ⊆ P₀) := by
      intro s hs
      obtain ⟨hI, hsm, _⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_filter.mpr ⟨hI, fun p hp => ?_⟩
      have hpPr := Nat.prime_of_mem_primeFactors hp
      have hpDvd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hpPr.two_le, Nat.le_floor ((hsm p hpPr hpDvd).trans hz0_le_X0)⟩, hpPr⟩
    have hterm0 : ∀ s ∈ (Finset.Icc 1 X).filter (fun s => IsSmoothLe (z0Param x) s ∧ y0Param x ≤ (s : ℝ)),
        (1 : ℝ) / (s : ℝ) = ∏ p ∈ P₀, (α₀ p) ^ (s.factorization p) := by
      intro s hs
      obtain ⟨hI, hsm, _⟩ := Finset.mem_filter.mp hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hI).1
      have hs_fac : s = ∏ p ∈ P₀, p ^ (s.factorization p) := by
        have h1 := Nat.prod_factorization_pow_eq_self (by omega : s ≠ 0)
        rw [Finsupp.prod, Nat.support_factorization] at h1
        conv_lhs => rw [← h1]
        apply Finset.prod_subset
        · intro p hp
          have hpPr := Nat.prime_of_mem_primeFactors hp
          have hpDvd := Nat.dvd_of_mem_primeFactors hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨hpPr.two_le, Nat.le_floor ((hsm p hpPr hpDvd).trans hz0_le_X0)⟩, hpPr⟩
        · intro p hpP0 hpnot
          have : s.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hdvd =>
            hpnot (Nat.mem_primeFactors.mpr ⟨hP0_pr p hpP0, hdvd, by omega⟩))
          simp [this]
      have hsR : (s : ℝ) = ∏ p ∈ P₀, (p : ℝ) ^ (s.factorization p) := by
        conv_lhs => rw [hs_fac]
        push_cast; rfl
      rw [hsR, one_div, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro p _; dsimp [α₀]; rw [one_div, inv_pow]
    have hsum_le0 : (∑ s ∈ (Finset.Icc 1 X).filter (fun s => IsSmoothLe (z0Param x) s ∧ y0Param x ≤ (s : ℝ)),
        (1 : ℝ) / (s : ℝ)) ≤ ∏ p ∈ P₀, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      rw [Finset.sum_congr rfl hterm0]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub0
        (fun _ _ _ => Finset.prod_nonneg (fun p hp => pow_nonneg (hα0 p hp) _))).trans heuler0
    have hlog_le : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow (by linarith) (Real.log_le_log (by linarith) hxle) hA.le
    have hCsm_pos : 0 ≤ ∏ p ∈ P₀, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
      Finset.prod_nonneg (fun p hp => inv_nonneg.mpr (by linarith [hα1 p hp]))
    have hdiv_le : ∏ p ∈ P₀, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤ C_small / (Real.log x) ^ A := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) A)]
      exact mul_le_mul_of_nonneg_left hlog_le hCsm_pos
    exact hsum_le0.trans (hdiv_le.trans
      (div_le_div_of_nonneg_right ((le_max_left C_small 1).trans (le_max_right C_big _))
        (Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) A).le))

end RoughModuli
end
end Conjectures.Goldbach.Maynard11over21
