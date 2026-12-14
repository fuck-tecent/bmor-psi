import Mathlib
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.LandreauShiu
import Conjectures.Goldbach.FouvryRadziwill2022DivisorApLevel17over33.Defs
import Conjectures.Goldbach.FouvryRadziwill2022DivisorApLevel17over33.SelbergRoughSieveHelpers

open Finset BigOperators

namespace FouvryRadziwillDiv

/-! ### Part A: Smooth/Rough Factorization and Rough `tauK` Bound -/

def smoothPart (B n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ≤ B), p ^ (n.factorization p)

def roughPart (B n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => ¬ (p ≤ B)), p ^ (n.factorization p)

lemma smoothPart_mul_roughPart (B n : ℕ) (hn : 1 ≤ n) :
    smoothPart B n * roughPart B n = n := by
  unfold smoothPart roughPart
  rw [Finset.prod_filter_mul_prod_filter_not]
  have h := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
  simpa [Finsupp.prod, Nat.support_factorization] using h

lemma smoothPart_pos (B n : ℕ) : 1 ≤ smoothPart B n := by
  unfold smoothPart
  exact Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma roughPart_pos (B n : ℕ) : 1 ≤ roughPart B n := by
  unfold roughPart
  exact Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma coprime_smoothPart_roughPart (B n : ℕ) :
    Nat.Coprime (smoothPart B n) (roughPart B n) := by
  unfold smoothPart roughPart
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hp_le : p ≤ B := (Finset.mem_filter.mp hp).2
  have hq_gt : ¬ (q ≤ B) := (Finset.mem_filter.mp hq).2
  have hne : p ≠ q := fun h => hq_gt (h ▸ hp_le)
  have hcop : Nat.Coprime p q :=
    (hp'.coprime_iff_not_dvd).mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp' hq').mp hd)
  exact (hcop.pow_left _).pow_right _

lemma smoothPart_primeFactors_subset (B n : ℕ) :
    (smoothPart B n).primeFactors ⊆ (Finset.Icc 2 B).filter Nat.Prime := by
  intro q hq
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ smoothPart B n := Nat.dvd_of_mem_primeFactors hq
  unfold smoothPart at hq_dvd
  obtain ⟨p, hp, hq_pe⟩ := hq_prime.prime.exists_mem_finset_dvd hq_dvd
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hp_le : p ≤ B := (Finset.mem_filter.mp hp).2
  have hq_p : q ∣ p := hq_prime.prime.dvd_of_dvd_pow hq_pe
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hq_p
  subst hqp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_prime.two_le, hp_le⟩, hq_prime⟩

private lemma roughPart_no_le_prime (B n : ℕ) :
    ∀ p : ℕ, p.Prime → p ≤ B → ¬ (p ∣ roughPart B n) := by
  intro p hp hpB hdvd
  unfold roughPart at hdvd
  obtain ⟨q, hq, hp_qe⟩ := hp.prime.exists_mem_finset_dvd hdvd
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hq_gt : ¬ (q ≤ B) := (Finset.mem_filter.mp hq).2
  have hp_q : p ∣ q := hp.prime.dvd_of_dvd_pow hp_qe
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hp_q
  exact hq_gt (hpq ▸ hpB)

lemma roughPart_no_prime_le_of_not_hasPrimeInRange {lo hi : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hlo : 0 ≤ lo) (hno : ¬ hasPrimeInRange lo hi n) :
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ hi → ¬ (p ∣ roughPart ⌊lo⌋₊ n) := by
  intro p hp hphi hpdvd
  by_cases hple : (p : ℝ) ≤ lo
  · have hp_fl : p ≤ ⌊lo⌋₊ := (Nat.le_floor_iff hlo).mpr hple
    exact roughPart_no_le_prime ⌊lo⌋₊ n p hp hp_fl hpdvd
  · push Not at hple
    have hpn : p ∣ n := by
      rw [← smoothPart_mul_roughPart ⌊lo⌋₊ n hn]
      exact dvd_mul_of_dvd_right hpdvd _
    exact hno ⟨p, hp, hpn, hple, hphi⟩

private lemma tauK_list_prod_le {k : ℕ} (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) :
    tauK k l.prod ≤ (k : ℝ) ^ l.length := by
  induction l with
  | nil => simp [tauK_one]
  | cons p t ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    have hp : p.Prime := hl p (List.mem_cons_self ..)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have ht_pos : 1 ≤ t.prod := by
      have haux : ∀ (L : List ℕ), (∀ q ∈ L, q.Prime) → 1 ≤ L.prod := by
        intro L hL
        induction L with
        | nil => simp
        | cons a b ihb =>
          simp only [List.prod_cons]
          exact Nat.mul_pos (hL a (List.mem_cons_self ..)).pos
            (ihb (fun q hq => hL q (List.mem_cons_of_mem _ hq)))
      exact haux t ht
    calc
      tauK k (p * t.prod) ≤ tauK k p * tauK k t.prod := tauK_mul_le k p t.prod hp.pos ht_pos
      _ = (k : ℝ) * tauK k t.prod := by rw [tauK_prime k p hp]
      _ ≤ (k : ℝ) * (k : ℝ) ^ t.length :=
          mul_le_mul_of_nonneg_left (ih ht) (Nat.cast_nonneg k)

lemma tauK_rough_le (k : ℕ) {x δ : ℝ} (hk : 1 ≤ k) (hδ0 : 0 < δ) (hx2 : 2 ≤ x)
    {m : ℕ} (hm1 : 1 ≤ m) (hm_le : (m : ℝ) ≤ 2 * x)
    (hrough : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x ^ δ → ¬ (p ∣ m)) :
    tauK k m ≤ (k : ℝ) ^ ⌊2 / δ⌋₊ := by
  have hm0 : m ≠ 0 := by omega
  let l := m.primeFactorsList
  have hl_prod : l.prod = m := Nat.prod_primeFactorsList hm0
  have hl_prime : ∀ p ∈ l, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hl_gt : ∀ p ∈ l, x ^ δ < (p : ℝ) := by
    intro p hp
    have hpp : p.Prime := hl_prime p hp
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactorsList hp
    by_contra hle
    push Not at hle
    exact hrough p hpp hle hpm
  have hpow_le : (x ^ δ) ^ l.length ≤ (l.prod : ℝ) := by
    have haux : ∀ (L : List ℕ), (∀ p ∈ L, x ^ δ < (p : ℝ)) →
        (x ^ δ) ^ L.length ≤ (L.prod : ℝ) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, List.prod_cons, pow_succ', Nat.cast_mul]
        have ha : x ^ δ ≤ (a : ℝ) := (hL a (List.mem_cons_self ..)).le
        have ht := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        exact mul_le_mul ha ht (by positivity) (by positivity)
    exact haux l hl_gt
  have hx_pos : 0 < x := by linarith
  have hx_gt1 : 1 < x := by linarith
  have h2x_le_x2 : 2 * x ≤ x ^ (2 : ℕ) := by nlinarith
  have hrpow_le : x ^ (δ * (l.length : ℝ)) ≤ x ^ (2 : ℝ) := by
    have h1 : x ^ (δ * (l.length : ℝ)) = (x ^ δ) ^ l.length := by
      rw [← Real.rpow_natCast (x ^ δ) l.length, ← Real.rpow_mul hx_pos.le]
    have h2 : (l.prod : ℝ) ≤ x ^ (2 : ℝ) := by
      rw [hl_prod, Real.rpow_two]
      linarith
    linarith
  have hexp_le : δ * (l.length : ℝ) ≤ 2 := (Real.rpow_le_rpow_left_iff hx_gt1).mp hrpow_le
  have hlen_le : l.length ≤ ⌊2 / δ⌋₊ := by
    refine (Nat.le_floor_iff (by positivity)).mpr ?_
    rw [le_div_iff₀ hδ0]
    linarith
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc
    tauK k m = tauK k l.prod := by rw [hl_prod]
    _ ≤ (k : ℝ) ^ l.length := tauK_list_prod_le l hl_prime
    _ ≤ (k : ℝ) ^ ⌊2 / δ⌋₊ := pow_le_pow_right₀ hk1R hlen_le

/-! ### Part B: Smooth Number Sums, Rankin Trick, and Mertens Corollaries -/

lemma sum_tauK_div_smooth_le (k : ℕ) (S : Finset ℕ) (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ S), tauK k n / (n : ℝ) ≤
      (∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ S), (1 / (m : ℝ))) ^ k := by
  let T := (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ S)
  change ∑ n ∈ T, tauK k n / (n : ℝ) ≤ (∑ m ∈ T, (1 / (m : ℝ))) ^ k
  induction k with
  | zero =>
    rw [pow_zero]
    have hsub : T.filter (fun n => n = 1) ⊆ {1} := by
      intro n hn
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hn).2
    calc
      ∑ n ∈ T, tauK 0 n / (n : ℝ)
        = ∑ n ∈ T, if n = 1 then (1 : ℝ) / (n : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [tauK_zero_k]
          split_ifs <;> simp
      _ = ∑ n ∈ T.filter (fun n => n = 1), (1 / (n : ℝ)) := (Finset.sum_filter _ _).symm
      _ ≤ ∑ n ∈ ({1} : Finset ℕ), (1 / (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | succ k ih =>
    rw [pow_succ']
    let P := T.sigma (fun n => n.divisors)
    have hL : ∑ n ∈ T, tauK (k + 1) n / (n : ℝ) =
        ∑ x ∈ P, (1 / (x.2 : ℝ)) * (tauK k (x.1 / x.2) / ((x.1 / x.2 : ℕ) : ℝ)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      rw [tauK_succ_eq k n hn1, Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdn
      rw [← hmul]
      ring
    have hinj : Set.InjOn (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 / x.2)) (P : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨n₁, d₁⟩ h₁ ⟨n₂, d₂⟩ h₂ heq
      dsimp only at heq
      have hd₁ : d₁ ∣ n₁ := (Nat.mem_divisors.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp h₁)).2).1
      have hd₂ : d₂ ∣ n₂ := (Nat.mem_divisors.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp h₂)).2).1
      have hfst : d₁ = d₂ := congrArg Prod.fst heq
      have hsnd : n₁ / d₁ = n₂ / d₂ := congrArg Prod.snd heq
      have hn_eq : n₁ = n₂ := by
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hsnd, hfst]
      subst hn_eq hfst
      rfl
    have himg_sub : P.image (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 / x.2)) ⊆ T ×ˢ T := by
      intro p hp
      obtain ⟨⟨n, d⟩, hnd, rfl⟩ := Finset.mem_image.mp hp
      have hnd' := Finset.mem_sigma.mp hnd
      have hnT := Finset.mem_filter.mp hnd'.1
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnT.1).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hnT.1).2
      have hdn : d ∣ n := (Nat.mem_divisors.mp hnd'.2).1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn1
      have hnd1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd1
      have hd_pf : d.primeFactors ⊆ S := fun q hq =>
        hnT.2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          (Nat.dvd_of_mem_primeFactors hq).trans hdn, Nat.ne_of_gt hn1⟩)
      have hnd_pf : (n / d).primeFactors ⊆ S := fun q hq =>
        hnT.2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hdn), Nat.ne_of_gt hn1⟩)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hn1 hdn).trans hnN⟩, hd_pf⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnd1, (Nat.div_le_self n d).trans hnN⟩, hnd_pf⟩⟩
    calc
      ∑ n ∈ T, tauK (k + 1) n / (n : ℝ)
        = ∑ x ∈ P, (1 / (x.2 : ℝ)) * (tauK k (x.1 / x.2) / ((x.1 / x.2 : ℕ) : ℝ)) := hL
      _ = ∑ p ∈ P.image (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 / x.2)),
            (1 / (p.1 : ℝ)) * (tauK k p.2 / (p.2 : ℝ)) :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => (1 / (p.1 : ℝ)) * (tauK k p.2 / (p.2 : ℝ)))
            hinj).symm
      _ ≤ ∑ p ∈ T ×ˢ T, (1 / (p.1 : ℝ)) * (tauK k p.2 / (p.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ =>
            mul_nonneg (by positivity) (div_nonneg (tauK_nonneg _ _) (Nat.cast_nonneg _))
      _ = (∑ d ∈ T, (1 / (d : ℝ))) * (∑ m ∈ T, tauK k m / (m : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
      _ ≤ (∑ d ∈ T, (1 / (d : ℝ))) * (∑ m ∈ T, (1 / (m : ℝ))) ^ k :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity)

private lemma smooth_primeSet_cover {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (hpS : p ∉ S) (N : ℕ) :
    (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ insert p S) ⊆
      (Finset.range (N + 1) ×ˢ ((Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ S))).image
        (fun x : ℕ × ℕ => p ^ x.1 * x.2) := by
  intro m hm
  obtain ⟨hmI, hpf⟩ := Finset.mem_filter.mp hm
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmI
  have hm0 : m ≠ 0 := by omega
  set e := m.factorization p
  have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
  obtain ⟨m₀, hm_eq⟩ := hpe_dvd
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
  have hm₀1 : 1 ≤ m₀ := by
    by_contra h0; push Not at h0; have hm₀0 : m₀ = 0 := by omega
    rw [hm₀0, mul_zero] at hm_eq; omega
  have hm₀N : m₀ ≤ N := (Nat.le_mul_of_pos_left m₀ hpe_pos).trans (hm_eq ▸ hmN)
  have he_lt : e < N + 1 := by
    have h1 : e < 2 ^ e := Nat.lt_two_pow_self
    have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
    have h3 : p ^ e ≤ m := Nat.le_of_dvd hm1 ⟨m₀, hm_eq⟩
    omega
  have hm₀_pf : m₀.primeFactors ⊆ S := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqm₀ : q ∣ m₀ := Nat.dvd_of_mem_primeFactors hq
    have hqm : q ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hqm₀ _
    have hq_mem : q ∈ insert p S := hpf (Nat.mem_primeFactors.mpr ⟨hqp, hqm, hm0⟩)
    rcases Finset.mem_insert.mp hq_mem with rfl | hqS
    · exfalso
      have hfac : m.factorization q = (q ^ e).factorization q + m₀.factorization q := by
        rw [hm_eq, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
      rw [Nat.Prime.factorization_pow hqp, Finsupp.single_eq_same] at hfac
      have hpos : 1 ≤ m₀.factorization q := hqp.factorization_pos_of_dvd (by omega) hqm₀
      omega
    · exact hqS
  exact Finset.mem_image.mpr ⟨(e, m₀),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr he_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm₀1, hm₀N⟩, hm₀_pf⟩⟩,
    hm_eq.symm⟩

lemma sum_inv_smooth_primeSet_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ S), (1 / (m : ℝ)) ≤
      (∏ p ∈ S, ((1 : ℝ) - 1 / (p : ℝ)))⁻¹ := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, inv_one]
    have hsub : (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ ∅) ⊆ {1} := by
      intro m hm
      obtain ⟨hmI, hpf⟩ := Finset.mem_filter.mp hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
      have hpf_e : m.primeFactors = ∅ := Finset.subset_empty.mp hpf
      have hprod := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization, hpf_e, Finset.prod_empty] at hprod
      exact Finset.mem_singleton.mpr hprod.symm
    calc
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ ∅), (1 / (m : ℝ))
        ≤ ∑ m ∈ ({1} : Finset ℕ), (1 / (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    let T := (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ S)
    have hcov := smooth_primeSet_cover hp S hpS N
    have hgeom : ∑ e ∈ Finset.range (N + 1), (1 / ((p ^ e : ℕ) : ℝ)) ≤
        ((1 : ℝ) - 1 / (p : ℝ))⁻¹ := by
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hr_lt1 : (1 / (p : ℝ)) < 1 := by rw [div_lt_one hp_pos]; linarith
      have h1mr_pos : 0 < 1 - 1 / (p : ℝ) := by linarith
      have hpow : ∑ e ∈ Finset.range (N + 1), (1 / ((p ^ e : ℕ) : ℝ)) =
          ∑ e ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        push_cast
        rw [one_div_pow]
      rw [hpow, geom_sum_eq hr_lt1.ne]
      have heq : ((1 / (p : ℝ)) ^ (N + 1) - 1) / (1 / (p : ℝ) - 1) =
          (1 - (1 / (p : ℝ)) ^ (N + 1)) / (1 - 1 / (p : ℝ)) := by
        have h1 : 1 / (p : ℝ) - 1 ≠ 0 := by linarith
        have h2 : 1 - 1 / (p : ℝ) ≠ 0 := by linarith
        rw [div_eq_div_iff h1 h2]
        ring
      rw [heq, ← one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : 0 ≤ 1 / (p : ℝ)) (N + 1)])
        h1mr_pos.le
    rw [Finset.prod_insert hpS, mul_inv]
    calc
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ insert p S), (1 / (m : ℝ))
        ≤ ∑ m ∈ (Finset.range (N + 1) ×ˢ T).image (fun x : ℕ × ℕ => p ^ x.1 * x.2), (1 / (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
      _ ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ T, (1 / ((p ^ x.1 * x.2 : ℕ) : ℝ)) :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ = (∑ e ∈ Finset.range (N + 1), (1 / ((p ^ e : ℕ) : ℝ))) * (∑ m₀ ∈ T, (1 / (m₀ : ℝ))) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₀ _ => ?_
          push_cast
          ring
      _ ≤ ((1 : ℝ) - 1 / (p : ℝ))⁻¹ * (∏ q ∈ S, ((1 : ℝ) - 1 / (q : ℝ)))⁻¹ := by
          have h1mr_nn : 0 ≤ ((1 : ℝ) - 1 / (p : ℝ))⁻¹ := by
            have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
            have h1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
            exact inv_nonneg.mpr (by linarith)
          exact mul_le_mul hgeom (ih hS') (Finset.sum_nonneg fun _ _ => by positivity) h1mr_nn

private lemma sum_poly_div_sqrt_two_pow (r : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N : ℕ,
      ∑ j ∈ Finset.range (N + 1), ((j + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ j ≤ K := by
  set δ : ℝ := Real.log 2 / 4
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < δ := by positivity
  set α : ℝ := Real.exp δ
  have hα_gt1 : 1 < α := Real.one_lt_exp_iff.mpr hδ
  have hα_pos : 0 < α := by linarith
  have hα_sq : α ^ 2 = Real.sqrt 2 := by
    have h4 : (α ^ 2) ^ 2 = 2 := by
      dsimp [α, δ]
      rw [← pow_mul, ← Real.exp_nat_mul]
      have h1 : ((2 * 2 : ℕ) : ℝ) * (Real.log 2 / 4) = Real.log 2 := by push_cast; ring
      rw [h1, Real.exp_log (by norm_num)]
    rw [← h4, Real.sqrt_sq (by positivity)]
  set C₁ : ℝ := (r.factorial : ℝ) * α / δ ^ r
  have hC₁ : 0 < C₁ := by positivity
  have hinv_lt1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα_gt1
  have h1sub_pos : 0 < 1 - α⁻¹ := by linarith
  refine ⟨max 1 (C₁ / (1 - α⁻¹)), le_max_left _ _, fun N => ?_⟩
  have hterm : ∀ j ∈ Finset.range (N + 1),
      ((j + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ j ≤ C₁ * (α⁻¹) ^ j := by
    intro j _
    have hexp_le : (((j + 1 : ℕ) : ℝ) * δ) ^ r / (r.factorial : ℝ) ≤
        Real.exp (((j + 1 : ℕ) : ℝ) * δ) :=
      Real.pow_div_factorial_le_exp _ (by positivity) r
    have hexp_eq : Real.exp (((j + 1 : ℕ) : ℝ) * δ) = α ^ j * α := by
      push_cast
      rw [add_mul, one_mul, Real.exp_add, Real.exp_nat_mul]
    have hnum : ((j + 1 : ℕ) : ℝ) ^ r ≤ C₁ * α ^ j := by
      rw [mul_pow, div_le_iff₀ (by positivity), hexp_eq] at hexp_le
      dsimp [C₁]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hden : (Real.sqrt 2) ^ j = α ^ j * α ^ j := by
      rw [← hα_sq, sq, mul_pow]
    rw [hden]
    calc
      ((j + 1 : ℕ) : ℝ) ^ r / (α ^ j * α ^ j)
        ≤ (C₁ * α ^ j) / (α ^ j * α ^ j) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = C₁ * (α⁻¹) ^ j := by rw [inv_pow]; field_simp
  have hgeom : ∑ j ∈ Finset.range (N + 1), (α⁻¹) ^ j ≤ 1 / (1 - α⁻¹) := by
    rw [geom_sum_eq hinv_lt1.ne]
    have heq : ((α⁻¹) ^ (N + 1) - 1) / (α⁻¹ - 1) = (1 - (α⁻¹) ^ (N + 1)) / (1 - α⁻¹) := by
      have h1 : α⁻¹ - 1 ≠ 0 := by linarith
      have h2 : 1 - α⁻¹ ≠ 0 := by linarith
      rw [div_eq_div_iff h1 h2]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr hα_pos.le) (N + 1)])
      h1sub_pos.le
  calc
    ∑ j ∈ Finset.range (N + 1), ((j + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ j
      ≤ ∑ j ∈ Finset.range (N + 1), C₁ * (α⁻¹) ^ j := Finset.sum_le_sum hterm
    _ = C₁ * ∑ j ∈ Finset.range (N + 1), (α⁻¹) ^ j := by rw [← Finset.mul_sum]
    _ ≤ C₁ * (1 / (1 - α⁻¹)) := mul_le_mul_of_nonneg_left hgeom hC₁.le
    _ = C₁ / (1 - α⁻¹) := by ring
    _ ≤ max 1 (C₁ / (1 - α⁻¹)) := le_max_right _ _

lemma sum_tau_pow_div_rpow_smooth_le (r : ℕ) :
    ∃ C_r : ℝ, 0 < C_r ∧
    ∀ (S : Finset ℕ) (N : ℕ) (α : ℝ),
      (∀ p ∈ S, p.Prime) → 0 ≤ α → α ≤ 1 / 4 → (∀ p ∈ S, (p : ℝ) ^ α ≤ 2) →
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ S),
        ((m.divisors.card : ℝ) ^ r) / (m : ℝ) ^ (1 - α) ≤
        Real.exp (C_r * ∑ p ∈ S, (1 / (p : ℝ))) := by
  obtain ⟨K_r, hK_ge1, hK⟩ := sum_poly_div_sqrt_two_pow r
  let C_r : ℝ := (2 : ℝ) ^ (r + 1) + (3 : ℝ) ^ r * K_r
  refine ⟨C_r, by positivity, ?_⟩
  intro S N α hS hα0 hα4 hpα
  have hexp_prod : Real.exp (C_r * ∑ p ∈ S, (1 / (p : ℝ))) =
      ∏ p ∈ S, Real.exp (C_r / (p : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => by ring_nf
  rw [hexp_prod]
  clear hexp_prod
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ ∅) ⊆ {1} := by
      intro m hm
      obtain ⟨hmI, hpf⟩ := Finset.mem_filter.mp hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
      have hpf_e : m.primeFactors = ∅ := Finset.subset_empty.mp hpf
      have hprod := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization, hpf_e, Finset.prod_empty] at hprod
      exact Finset.mem_singleton.mpr hprod.symm
    calc
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ ∅),
          ((m.divisors.card : ℝ) ^ r) / (m : ℝ) ^ (1 - α)
        ≤ ∑ m ∈ ({1} : Finset ℕ), ((m.divisors.card : ℝ) ^ r) / (m : ℝ) ^ (1 - α) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hpα_p : (p : ℝ) ^ α ≤ 2 := hpα p (Finset.mem_insert_self p S)
    have hpα' : ∀ q ∈ S, (q : ℝ) ^ α ≤ 2 := fun q hq => hpα q (Finset.mem_insert_of_mem hq)
    let T := (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ S)
    have hcov := smooth_primeSet_cover hp S hpS N
    have hpR2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp_pow_sum : ∑ e ∈ Finset.range (N + 1),
        ((e + 1 : ℕ) : ℝ) ^ r / ((p : ℝ) ^ (1 - α)) ^ e ≤ Real.exp (C_r / (p : ℝ)) := by
      let f : ℕ → ℝ := fun e => ((e + 1 : ℕ) : ℝ) ^ r / ((p : ℝ) ^ (1 - α)) ^ e
      have hsub_e : Finset.range (N + 1) ⊆
          insert 0 (insert 1 ((Finset.range (N + 1)).image (fun j => j + 2))) := by
        intro e he
        have he' : e < N + 1 := Finset.mem_range.mp he
        by_cases h0 : e = 0
        · subst h0; exact Finset.mem_insert_self 0 _
        · by_cases h1 : e = 1
          · subst h1; exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨e - 2, Finset.mem_range.mpr (by omega), by omega⟩))
      have hnot0 : 0 ∉ insert 1 ((Finset.range (N + 1)).image (fun j => j + 2)) := by
        simp
      have hnot1 : 1 ∉ (Finset.range (N + 1)).image (fun j => j + 2) := by
        simp
      have hsplit : ∑ e ∈ Finset.range (N + 1), f e ≤
          f 0 + f 1 + ∑ j ∈ Finset.range (N + 1), f (j + 2) := by
        calc
          ∑ e ∈ Finset.range (N + 1), f e
            ≤ ∑ e ∈ insert 0 (insert 1 ((Finset.range (N + 1)).image (fun j => j + 2))), f e :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun _ _ _ => by dsimp [f]; positivity
          _ = f 0 + (f 1 + ∑ e ∈ (Finset.range (N + 1)).image (fun j => j + 2), f e) := by
              rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1]
          _ = f 0 + f 1 + ∑ j ∈ Finset.range (N + 1), f (j + 2) := by
              rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
              ring
      have hf0 : f 0 = 1 := by simp [f]
      have hf1 : f 1 ≤ (2 : ℝ) ^ (r + 1) / (p : ℝ) := by
        dsimp [f]
        simp only [pow_one]
        have hsub_rpow : (p : ℝ) ^ (1 - α) = (p : ℝ) / (p : ℝ) ^ α := by
          rw [Real.rpow_sub hp_pos, Real.rpow_one]
        rw [hsub_rpow, div_div_eq_mul_div, pow_succ]
        have h1 : (2 : ℝ) ^ r * (p : ℝ) ^ α ≤ (2 : ℝ) ^ r * 2 :=
          mul_le_mul_of_nonneg_left hpα_p (by positivity)
        exact div_le_div_of_nonneg_right h1 hp_pos.le
      have hf2 : ∑ j ∈ Finset.range (N + 1), f (j + 2) ≤ ((3 : ℝ) ^ r * K_r) / (p : ℝ) := by
        have hterm : ∀ j ∈ Finset.range (N + 1),
            f (j + 2) ≤ ((3 : ℝ) ^ r / (p : ℝ)) * (((j + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ j) := by
          intro j _
          dsimp [f]
          have hnum : ((j + 2 + 1 : ℕ) : ℝ) ^ r ≤ (3 : ℝ) ^ r * ((j + 1 : ℕ) : ℝ) ^ r := by
            rw [← mul_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ r
            push_cast
            linarith
          have hden2 : (p : ℝ) ≤ ((p : ℝ) ^ (1 - α)) ^ 2 := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ (1 - α)) 2, ← Real.rpow_mul hp_pos.le]
            calc
              (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (p : ℝ) ^ ((1 - α) * (2 : ℕ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
          have hbase : Real.sqrt 2 ≤ (p : ℝ) ^ (1 - α) := by
            rw [Real.sqrt_eq_rpow]
            calc
              (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 - α) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ ≤ (p : ℝ) ^ (1 - α) :=
                Real.rpow_le_rpow (by norm_num) hpR2 (by linarith)
          have hdenj : (Real.sqrt 2) ^ j ≤ ((p : ℝ) ^ (1 - α)) ^ j :=
            pow_le_pow_left₀ (Real.sqrt_nonneg 2) hbase j
          have hden_all : (p : ℝ) * (Real.sqrt 2) ^ j ≤ ((p : ℝ) ^ (1 - α)) ^ (j + 2) := by
            rw [pow_add, mul_comm (((p : ℝ) ^ (1 - α)) ^ j)]
            exact mul_le_mul hden2 hdenj (by positivity) (by positivity)
          calc
            ((j + 2 + 1 : ℕ) : ℝ) ^ r / ((p : ℝ) ^ (1 - α)) ^ (j + 2)
              ≤ ((3 : ℝ) ^ r * ((j + 1 : ℕ) : ℝ) ^ r) / ((p : ℝ) * (Real.sqrt 2) ^ j) :=
                div_le_div₀ (by positivity) hnum (by positivity) hden_all
            _ = ((3 : ℝ) ^ r / (p : ℝ)) * (((j + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ j) := by ring
        calc
          ∑ j ∈ Finset.range (N + 1), f (j + 2)
            ≤ ∑ j ∈ Finset.range (N + 1),
                ((3 : ℝ) ^ r / (p : ℝ)) * (((j + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ j) :=
              Finset.sum_le_sum hterm
          _ = ((3 : ℝ) ^ r / (p : ℝ)) *
                ∑ j ∈ Finset.range (N + 1), ((j + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ j := by
              rw [← Finset.mul_sum]
          _ ≤ ((3 : ℝ) ^ r / (p : ℝ)) * K_r :=
              mul_le_mul_of_nonneg_left (hK N) (by positivity)
          _ = ((3 : ℝ) ^ r * K_r) / (p : ℝ) := by ring
      have hle_add : ∑ e ∈ Finset.range (N + 1), f e ≤ 1 + C_r / (p : ℝ) := by
        dsimp [C_r]
        rw [add_div]
        linarith
      exact hle_add.trans (by linarith [Real.add_one_le_exp (C_r / (p : ℝ))])
    have hterm_prod : ∀ x ∈ Finset.range (N + 1) ×ˢ T,
        (((p ^ x.1 * x.2).divisors.card : ℝ) ^ r) / ((p ^ x.1 * x.2 : ℕ) : ℝ) ^ (1 - α) ≤
          (((x.1 + 1 : ℕ) : ℝ) ^ r / ((p : ℝ) ^ (1 - α)) ^ x.1) *
            (((x.2.divisors.card : ℝ) ^ r) / (x.2 : ℝ) ^ (1 - α)) := by
      intro x hx
      have hx2_pos : 1 ≤ x.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp
        (Finset.mem_product.mp hx).2).1).1
      have hpe_pos : 1 ≤ p ^ x.1 := Nat.one_le_pow x.1 p hp.pos
      have htau_pe : ((p ^ x.1).divisors.card : ℝ) = ((x.1 + 1 : ℕ) : ℝ) := by
        rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      have htau_mul : ((p ^ x.1 * x.2).divisors.card : ℝ) ≤
          ((x.1 + 1 : ℕ) : ℝ) * (x.2.divisors.card : ℝ) := by
        have h := FouvryRadziwill.tau_mul_le (p ^ x.1) x.2 hpe_pos hx2_pos
        unfold FouvryRadziwill.tau at h
        rwa [htau_pe] at h
      have hpow_le : ((p ^ x.1 * x.2).divisors.card : ℝ) ^ r ≤
          ((x.1 + 1 : ℕ) : ℝ) ^ r * (x.2.divisors.card : ℝ) ^ r := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) htau_mul r
      have hden_eq : ((p ^ x.1 * x.2 : ℕ) : ℝ) ^ (1 - α) =
          ((p : ℝ) ^ (1 - α)) ^ x.1 * (x.2 : ℝ) ^ (1 - α) := by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.cast_pow,
          ← Real.rpow_natCast (p : ℝ) x.1, ← Real.rpow_mul hp_pos.le,
          mul_comm (x.1 : ℝ) (1 - α), Real.rpow_mul hp_pos.le, Real.rpow_natCast]
      rw [hden_eq]
      calc
        ((p ^ x.1 * x.2).divisors.card : ℝ) ^ r /
            (((p : ℝ) ^ (1 - α)) ^ x.1 * (x.2 : ℝ) ^ (1 - α))
          ≤ (((x.1 + 1 : ℕ) : ℝ) ^ r * (x.2.divisors.card : ℝ) ^ r) /
              (((p : ℝ) ^ (1 - α)) ^ x.1 * (x.2 : ℝ) ^ (1 - α)) :=
            div_le_div_of_nonneg_right hpow_le (by positivity)
        _ = (((x.1 + 1 : ℕ) : ℝ) ^ r / ((p : ℝ) ^ (1 - α)) ^ x.1) *
              (((x.2.divisors.card : ℝ) ^ r) / (x.2 : ℝ) ^ (1 - α)) := by ring
    rw [Finset.prod_insert hpS]
    calc
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ insert p S),
          ((m.divisors.card : ℝ) ^ r) / (m : ℝ) ^ (1 - α)
        ≤ ∑ m ∈ (Finset.range (N + 1) ×ˢ T).image (fun x : ℕ × ℕ => p ^ x.1 * x.2),
            ((m.divisors.card : ℝ) ^ r) / (m : ℝ) ^ (1 - α) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
      _ ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ T,
            (((p ^ x.1 * x.2).divisors.card : ℝ) ^ r) / ((p ^ x.1 * x.2 : ℕ) : ℝ) ^ (1 - α) :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ T,
            (((x.1 + 1 : ℕ) : ℝ) ^ r / ((p : ℝ) ^ (1 - α)) ^ x.1) *
              (((x.2.divisors.card : ℝ) ^ r) / (x.2 : ℝ) ^ (1 - α)) :=
          Finset.sum_le_sum hterm_prod
      _ = (∑ e ∈ Finset.range (N + 1), ((e + 1 : ℕ) : ℝ) ^ r / ((p : ℝ) ^ (1 - α)) ^ e) *
            (∑ m₀ ∈ T, ((m₀.divisors.card : ℝ) ^ r) / (m₀ : ℝ) ^ (1 - α)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
      _ ≤ Real.exp (C_r / (p : ℝ)) * ∏ q ∈ S, Real.exp (C_r / (q : ℝ)) :=
          mul_le_mul hp_pow_sum (ih hS' hpα')
            (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le

lemma mertens_bounds :
    ∃ (C_m2 C_m3 N₀ : ℝ), 0 < C_m2 ∧ 0 < C_m3 ∧ 3 ≤ N₀ ∧
    (∀ N : ℕ, 3 ≤ N →
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 / (p : ℝ)) ≤
        Real.log (Real.log (N : ℝ)) + C_m2) ∧
    (∀ N : ℕ, N₀ ≤ (N : ℝ) →
      (∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ((1 : ℝ) - 1 / (p : ℝ)))⁻¹ ≤
        C_m3 * Real.log (N : ℝ)) := by
  obtain ⟨M, γ, C_m, hCm_pos, _, hmain⟩ :=
    Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.main _
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let C_m2 : ℝ := max 1 (|M| + C_m / Real.log 3)
  let C_m3 : ℝ := 2 / Real.exp (-γ)
  let L₀ : ℝ := max 2 (2 * C_m / Real.exp (-γ))
  let N₀ : ℝ := max 3 (Real.exp L₀)
  refine ⟨C_m2, C_m3, N₀, by positivity, by positivity, le_max_left _ _, ?_, ?_⟩
  · intro N hN
    have h2 := (hmain N hN).2.1
    have hlogN : Real.log 3 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have hdiv : C_m / Real.log (N : ℝ) ≤ C_m / Real.log 3 :=
      div_le_div_of_nonneg_left hCm_pos.le hlog3_pos hlogN
    have hle := sub_le_iff_le_add.mp (abs_le.mp h2).2
    have hM_le : M ≤ |M| := le_abs_self M
    have hCm2 : |M| + C_m / Real.log 3 ≤ C_m2 := le_max_right _ _
    calc
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 / (p : ℝ))
        ≤ C_m / Real.log (N : ℝ) + (Real.log (Real.log (N : ℝ)) + M) := hle
      _ = Real.log (Real.log (N : ℝ)) + (M + C_m / Real.log (N : ℝ)) := by ring
      _ ≤ Real.log (Real.log (N : ℝ)) + (|M| + C_m / Real.log 3) := by
          exact add_le_add le_rfl (add_le_add hM_le hdiv)
      _ ≤ Real.log (Real.log (N : ℝ)) + C_m2 := add_le_add le_rfl hCm2
  · intro N hN
    have hN3 : 3 ≤ N := by
      have h1 : (3 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN
      exact_mod_cast h1
    have h3 := (hmain N hN3).2.2
    have hL₀_le : L₀ ≤ Real.log (N : ℝ) := by
      have h1 : Real.exp L₀ ≤ (N : ℝ) := (le_max_right _ _).trans hN
      have h2 := Real.log_le_log (Real.exp_pos L₀) h1
      rwa [Real.log_exp] at h2
    have hlogN_pos : 0 < Real.log (N : ℝ) := by
      have h2 : (2 : ℝ) ≤ L₀ := le_max_left _ _
      linarith
    have hCm_le : C_m / (Real.log (N : ℝ)) ^ 2 ≤ (Real.exp (-γ) / 2) / Real.log (N : ℝ) := by
      have h1 : 2 * C_m / Real.exp (-γ) ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hL₀_le
      have h2 : 2 * C_m ≤ Real.log (N : ℝ) * Real.exp (-γ) :=
        (div_le_iff₀ (Real.exp_pos (-γ))).mp h1
      rw [sq, ← div_div]
      refine div_le_div_of_nonneg_right ?_ hlogN_pos.le
      rw [div_le_iff₀ hlogN_pos, div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      rw [mul_comm C_m 2, mul_comm (Real.exp (-γ)) (Real.log (N : ℝ))]
      exact h2
    have hprod_lo : (Real.exp (-γ) / 2) / Real.log (N : ℝ) ≤
        ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ((1 : ℝ) - 1 / (p : ℝ)) := by
      have hlo := (abs_le.mp h3).1
      have h1 : (Real.exp (-γ) / 2) / Real.log (N : ℝ) ≤
          -(C_m / (Real.log (N : ℝ)) ^ 2) + Real.exp (-γ) / Real.log (N : ℝ) := by
        have hhalf : (Real.exp (-γ) / 2) / Real.log (N : ℝ) +
            (Real.exp (-γ) / 2) / Real.log (N : ℝ) = Real.exp (-γ) / Real.log (N : ℝ) := by ring
        rw [← hhalf]
        have hneg := neg_le_neg hCm_le
        have hadd := add_le_add_right hneg
          ((Real.exp (-γ) / 2) / Real.log (N : ℝ) + (Real.exp (-γ) / 2) / Real.log (N : ℝ))
        simpa [neg_add_cancel_left] using hadd
      exact h1.trans (le_sub_iff_add_le.mp hlo)
    have hinv := inv_anti₀ (by positivity) hprod_lo
    have hrhs : ((Real.exp (-γ) / 2) / Real.log (N : ℝ))⁻¹ = C_m3 * Real.log (N : ℝ) := by
      dsimp [C_m3]
      field_simp [(Real.exp_pos (-γ)).ne', hlogN_pos.ne']
    exact hinv.trans_eq hrhs

/-! ### Part C: Congruence Helper and Endpoint/Interval Bounds -/

lemma coprime_and_mod_eq_of_dvd_sub {q c m m₀ : ℕ} {a : ℤ}
    (hcop_qa : Nat.Coprime q a.natAbs)
    (hm : (q : ℤ) ∣ (((c * m : ℕ) : ℤ) - a))
    (hm₀ : (q : ℤ) ∣ (((c * m₀ : ℕ) : ℤ) - a)) :
    Nat.Coprime c q ∧ Nat.Coprime m₀ q ∧ m % q = m₀ % q := by
  have hcop_prod : ∀ u : ℕ, (q : ℤ) ∣ ((u : ℤ) - a) → Nat.Coprime u q := by
    intro u hu
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpu : p ∣ u := hpg.trans (Nat.gcd_dvd_left u q)
    have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_right u q)
    have hpaZ : (p : ℤ) ∣ a := by
      have h1 : (p : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr hpu
      have h2 : (p : ℤ) ∣ ((u : ℤ) - a) := (Int.natCast_dvd_natCast.mpr hpq).trans hu
      have heq : a = (u : ℤ) - ((u : ℤ) - a) := by ring
      rw [heq]
      exact dvd_sub h1 h2
    have hpa : p ∣ a.natAbs := Int.natCast_dvd.mp hpaZ
    have hpg2 : p ∣ Nat.gcd q a.natAbs := Nat.dvd_gcd hpq hpa
    rw [hcop_qa.gcd_eq_one] at hpg2
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg2)
  have hcop_cm₀ : Nat.Coprime (c * m₀) q := hcop_prod (c * m₀) hm₀
  have hcop_cq : Nat.Coprime c q := hcop_cm₀.coprime_dvd_left (dvd_mul_right c m₀)
  have hcop_m₀q : Nat.Coprime m₀ q := hcop_cm₀.coprime_dvd_left (dvd_mul_left m₀ c)
  have hmod : m % q = m₀ % q := by
    have hsub_mod : ∀ x y : ℕ, x ≤ y →
        (q : ℤ) ∣ (((c * x : ℕ) : ℤ) - a) →
        (q : ℤ) ∣ (((c * y : ℕ) : ℤ) - a) →
        x % q = y % q := by
      intro x y hxy hx hy
      have hdiffZ : (q : ℤ) ∣ ((c * (y - x) : ℕ) : ℤ) := by
        have heq : ((c * (y - x) : ℕ) : ℤ) =
            ((((c * y : ℕ) : ℤ) - a) - (((c * x : ℕ) : ℤ) - a)) := by
          rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left c hxy)]
          ring
        rw [heq]
        exact dvd_sub hy hx
      have hdiffN : q ∣ c * (y - x) := Int.natCast_dvd_natCast.mp hdiffZ
      have hq_sub : q ∣ (y - x) := hcop_cq.symm.dvd_of_dvd_mul_left hdiffN
      obtain ⟨t, ht⟩ := hq_sub
      have hy_eq : y = x + q * t := by omega
      rw [hy_eq, Nat.add_mul_mod_self_left]
    rcases le_total m m₀ with hle | hle
    · exact hsub_mod m m₀ hle hm hm₀
    · exact (hsub_mod m₀ m hle hm₀ hm).symm
  exact ⟨hcop_cq, hcop_m₀q, hmod⟩

lemma endpt_bounds {δ A : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hA : 2 ≤ A) :
    ∃ X₁ : ℝ, 4200000 ≤ X₁ ∧
    ∀ x : ℝ, X₁ ≤ x →
      4 ≤ Real.log x ∧
      2 ≤ jHi δ x ∧
      3 ≤ ⌊jLo δ x⌋₊ ∧
      (4 : ℝ) ≤ (Real.log x) ^ δ ∧
      0 < stepDelta A x ∧
      stepDelta A x ≤ 1 / 4 ∧
      1 / jLo δ x ≤ stepDelta A x ∧
      jHi δ x ≤ endpt δ A x (numIntervals δ A x) ∧
      endpt δ A x (numIntervals δ A x) ≤ 2 * jHi δ x ∧
      ((numIntervals δ A x : ℕ) : ℝ) ≤ 3 * Real.log x / stepDelta A x := by
  obtain ⟨C_dec, hC_dec_pos, hC_dec⟩ :=
    FouvryRadziwill.log_pow_le_const_mul_exp_log_rpow hδ0 (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : 0 ≤ A)
  have h1mδ : 0 < 1 - δ := by linarith
  let T_lo : ℝ := max 4 (max (Real.log 2 / δ)
    (max ((max 4 (2 * Real.log (max 1 C_dec))) ^ (1 / δ))
      ((2 / δ) ^ (1 / (1 - δ)))))
  let X₁ : ℝ := max 4200000 (Real.exp T_lo)
  refine ⟨X₁, le_max_left _ _, fun x hx => ?_⟩
  have hx_big : 4200000 ≤ x := (le_max_left _ _).trans hx
  have hx_exp : Real.exp T_lo ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hT_le : T_lo ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos T_lo) hx_exp
    rwa [Real.log_exp] at h
  have hlog4 : 4 ≤ Real.log x := (le_max_left _ _).trans hT_le
  have hlog_pos : 0 < Real.log x := by linarith
  have hlog2_δ : Real.log 2 / δ ≤ Real.log x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hT_le
  have hjHi2 : 2 ≤ jHi δ x := by
    unfold jHi
    rw [Real.rpow_def_of_pos hx_pos]
    have h1 : Real.log 2 ≤ Real.log x * δ := by
      have h := (div_le_iff₀ hδ0).mp hlog2_δ
      linarith
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log x * δ) := Real.exp_le_exp.mpr h1
  let M_rpow : ℝ := max 4 (2 * Real.log (max 1 C_dec))
  have hM_ge4 : 4 ≤ M_rpow := le_max_left _ _
  have hM_le_rpow : M_rpow ≤ (Real.log x) ^ δ := by
    have h1 : M_rpow ^ (1 / δ) ≤ Real.log x :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_le
    have h2 := Real.rpow_le_rpow (by positivity) h1 hδ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ0.ne', Real.rpow_one] at h2
    exact h2
  have hlogδ4 : (4 : ℝ) ≤ (Real.log x) ^ δ := hM_ge4.trans hM_le_rpow
  have hjLo_ge4 : (4 : ℝ) ≤ jLo δ x := by
    unfold jLo
    have h1 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact h1.trans (Real.exp_le_exp.mpr hlogδ4)
  have hjLo_fl3 : 3 ≤ ⌊jLo δ x⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have hΔ_pos : 0 < stepDelta A x := Real.rpow_pos_of_pos hlog_pos (-A)
  have hΔ_le : stepDelta A x ≤ 1 / 4 := by
    unfold stepDelta
    calc
      (Real.log x) ^ (-A) ≤ (Real.log x) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (Real.log x)⁻¹ := Real.rpow_neg_one _
      _ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlog4
      _ = 1 / 4 := by norm_num
  have hinv_jLo : 1 / jLo δ x ≤ stepDelta A x := by
    have hC_le : C_dec ≤ Real.exp ((1 / 2) * (Real.log x) ^ δ) := by
      have h1 : 2 * Real.log (max 1 C_dec) ≤ (Real.log x) ^ δ :=
        (le_max_right _ _).trans hM_le_rpow
      have h2 : Real.log (max 1 C_dec) ≤ (1 / 2) * (Real.log x) ^ δ := by linarith
      calc
        C_dec ≤ max 1 C_dec := le_max_right _ _
        _ = Real.exp (Real.log (max 1 C_dec)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((1 / 2) * (Real.log x) ^ δ) := Real.exp_le_exp.mpr h2
    have hpow_le : (Real.log x) ^ A ≤ jLo δ x := by
      have h1 := hC_dec x (by linarith)
      have hexp_eq : Real.exp ((1 / 2) * (Real.log x) ^ δ) *
          Real.exp ((1 / 2) * (Real.log x) ^ δ) = jLo δ x := by
        rw [← Real.exp_add]
        unfold jLo
        congr 1
        ring
      calc
        (Real.log x) ^ A ≤ C_dec * Real.exp ((1 / 2) * (Real.log x) ^ δ) := h1
        _ ≤ Real.exp ((1 / 2) * (Real.log x) ^ δ) * Real.exp ((1 / 2) * (Real.log x) ^ δ) :=
            mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
        _ = jLo δ x := hexp_eq
    unfold stepDelta
    rw [Real.rpow_neg hlog_pos.le, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos A) hpow_le
  have hδt_ge : 2 * (Real.log x) ^ δ ≤ δ * Real.log x := by
    have h1 : (2 / δ) ^ (1 / (1 - δ)) ≤ Real.log x :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_le
    have h2 := Real.rpow_le_rpow (by positivity) h1 h1mδ.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1mδ.ne', Real.rpow_one] at h2
    have h3 : (2 / δ) * (δ * (Real.log x) ^ δ) ≤ (Real.log x) ^ (1 - δ) * (δ * (Real.log x) ^ δ) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have hlhs : (2 / δ) * (δ * (Real.log x) ^ δ) = 2 * (Real.log x) ^ δ := by
      field_simp [hδ0.ne']
    have hrhs : (Real.log x) ^ (1 - δ) * (δ * (Real.log x) ^ δ) = δ * Real.log x := by
      calc
        (Real.log x) ^ (1 - δ) * (δ * (Real.log x) ^ δ)
          = δ * ((Real.log x) ^ (1 - δ) * (Real.log x) ^ δ) := by ring
        _ = δ * Real.log x := by rw [← Real.rpow_add hlog_pos, sub_add_cancel, Real.rpow_one]
    linarith
  let Δ := stepDelta A x
  have h1pΔ_pos : 0 < 1 + Δ := by linarith
  have hlog1pΔ_pos : 0 < Real.log (1 + Δ) := Real.log_pos (by linarith)
  have hlog1pΔ_lo : Δ / 2 ≤ Real.log (1 + Δ) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1pΔ_pos)
    rw [Real.log_inv] at h1
    have h2 : Δ / (1 + Δ) ≤ Real.log (1 + Δ) := by
      have heq : 1 - (1 + Δ)⁻¹ = Δ / (1 + Δ) := by
        field_simp [h1pΔ_pos.ne']
        ring
      linarith
    have h3 : Δ / 2 ≤ Δ / (1 + Δ) :=
      div_le_div_of_nonneg_left hΔ_pos.le h1pΔ_pos (by linarith)
    linarith
  let y : ℝ := (δ * Real.log x - (Real.log x) ^ δ) / Real.log (1 + Δ)
  have hy_pos : 0 < y := div_pos (by linarith [Real.rpow_pos_of_pos hlog_pos δ]) hlog1pΔ_pos
  have hL_eq : ((numIntervals δ A x : ℕ) : ℝ) = ((Nat.ceil y : ℕ) : ℝ) + 1 := by
    unfold numIntervals
    push_cast
    rfl
  have hendpt_exp : endpt δ A x (numIntervals δ A x) =
      Real.exp ((Real.log x) ^ δ + ((numIntervals δ A x : ℕ) : ℝ) * Real.log (1 + Δ)) := by
    unfold endpt jLo
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log h1pΔ_pos]
  have hend_lo : jHi δ x ≤ endpt δ A x (numIntervals δ A x) := by
    rw [hendpt_exp]
    unfold jHi
    rw [Real.rpow_def_of_pos hx_pos]
    refine Real.exp_le_exp.mpr ?_
    have hy_le : y ≤ ((numIntervals δ A x : ℕ) : ℝ) := by
      have h1 : y ≤ (Nat.ceil y : ℝ) := Nat.le_ceil y
      linarith
    have hmul : y * Real.log (1 + Δ) ≤ ((numIntervals δ A x : ℕ) : ℝ) * Real.log (1 + Δ) :=
      mul_le_mul_of_nonneg_right hy_le hlog1pΔ_pos.le
    have hy_cancel : y * Real.log (1 + Δ) = δ * Real.log x - (Real.log x) ^ δ :=
      div_mul_cancel₀ _ hlog1pΔ_pos.ne'
    linarith
  have hend_hi : endpt δ A x (numIntervals δ A x) ≤ 2 * jHi δ x := by
    rw [hendpt_exp]
    have hceil_lt : (Nat.ceil y : ℝ) < y + 1 := Nat.ceil_lt_add_one hy_pos.le
    have hL_lt : ((numIntervals δ A x : ℕ) : ℝ) < y + 2 := by linarith
    have hmul : ((numIntervals δ A x : ℕ) : ℝ) * Real.log (1 + Δ) ≤
        y * Real.log (1 + Δ) + 2 * Real.log (1 + Δ) := by
      nlinarith
    have hy_cancel : y * Real.log (1 + Δ) = δ * Real.log x - (Real.log x) ^ δ :=
      div_mul_cancel₀ _ hlog1pΔ_pos.ne'
    have hexp_le : Real.exp ((Real.log x) ^ δ + ((numIntervals δ A x : ℕ) : ℝ) * Real.log (1 + Δ)) ≤
        Real.exp (δ * Real.log x + 2 * Real.log (1 + Δ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsplit_exp : Real.exp (δ * Real.log x + 2 * Real.log (1 + Δ)) =
        jHi δ x * (1 + Δ) ^ 2 := by
      unfold jHi
      rw [Real.exp_add, Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) δ]
      congr 1
      have h2 : (2 : ℝ) * Real.log (1 + Δ) = ((2 : ℕ) : ℝ) * Real.log (1 + Δ) := by norm_num
      rw [h2, Real.exp_nat_mul, Real.exp_log h1pΔ_pos]
    have hsq_le : (1 + Δ) ^ 2 ≤ 2 := by nlinarith
    calc
      Real.exp ((Real.log x) ^ δ + ((numIntervals δ A x : ℕ) : ℝ) * Real.log (1 + Δ))
        ≤ jHi δ x * (1 + Δ) ^ 2 := by linarith
      _ ≤ jHi δ x * 2 := mul_le_mul_of_nonneg_left hsq_le (by linarith)
      _ = 2 * jHi δ x := by ring
  have hL_hi : ((numIntervals δ A x : ℕ) : ℝ) ≤ 3 * Real.log x / Δ := by
    have hceil_lt : (Nat.ceil y : ℝ) < y + 1 := Nat.ceil_lt_add_one hy_pos.le
    have hy_le : y ≤ 2 * δ * Real.log x / Δ := by
      dsimp [y]
      have hnum : δ * Real.log x - (Real.log x) ^ δ ≤ δ * Real.log x := by
        linarith [Real.rpow_pos_of_pos hlog_pos δ]
      calc
        (δ * Real.log x - (Real.log x) ^ δ) / Real.log (1 + Δ)
          ≤ (δ * Real.log x) / (Δ / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hlog1pΔ_lo
        _ = 2 * δ * Real.log x / Δ := by ring
    have h2_le : (2 : ℝ) ≤ Real.log x / Δ := by
      rw [le_div_iff₀ hΔ_pos]
      nlinarith
    have h2δ_le : 2 * δ * Real.log x / Δ ≤ 2 * Real.log x / Δ := by
      refine div_le_div_of_nonneg_right ?_ hΔ_pos.le
      nlinarith
    have hsum3 : 2 * Real.log x / Δ + Real.log x / Δ = 3 * Real.log x / Δ := by ring
    linarith
  exact ⟨hlog4, hjHi2, hjLo_fl3, hlogδ4, hΔ_pos, hΔ_le, hinv_jLo, hend_lo, hend_hi, hL_hi⟩

lemma sum_inv_primes_in_step_le {δ A x : ℝ} (hΔ_pos : 0 < stepDelta A x)
    (hjLo_pos : 0 < jLo δ x) (hinv : 1 / jLo δ x ≤ stepDelta A x) (ℓ : ℕ) :
    ∑ p ∈ (Finset.Ioc ⌊endpt δ A x ℓ⌋₊ ⌊endpt δ A x (ℓ + 1)⌋₊).filter Nat.Prime,
      (1 / (p : ℝ)) ≤ 2 * stepDelta A x := by
  let E := endpt δ A x ℓ
  let Δ := stepDelta A x
  have h1pΔ : 1 ≤ 1 + Δ := by linarith
  have hE_ge_jLo : jLo δ x ≤ E := by
    dsimp [E]
    unfold endpt
    have hpow : 1 ≤ (1 + Δ) ^ ℓ := one_le_pow₀ h1pΔ
    nlinarith
  have hE_pos : 0 < E := by linarith
  have hE_succ : endpt δ A x (ℓ + 1) = (1 + Δ) * E := by
    dsimp [E, Δ]
    unfold endpt
    rw [pow_succ]
    ring
  have hfl_le : ⌊E⌋₊ ≤ ⌊(1 + Δ) * E⌋₊ := Nat.floor_mono (by nlinarith)
  have hcard_le : (((Finset.Ioc ⌊E⌋₊ ⌊(1 + Δ) * E⌋₊).filter Nat.Prime).card : ℝ) ≤
      Δ * E + 1 := by
    have h1 : ((Finset.Ioc ⌊E⌋₊ ⌊(1 + Δ) * E⌋₊).filter Nat.Prime).card ≤
        (Finset.Ioc ⌊E⌋₊ ⌊(1 + Δ) * E⌋₊).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Finset.Ioc ⌊E⌋₊ ⌊(1 + Δ) * E⌋₊).card = ⌊(1 + Δ) * E⌋₊ - ⌊E⌋₊ := Nat.card_Ioc _ _
    have h3 : (((Finset.Ioc ⌊E⌋₊ ⌊(1 + Δ) * E⌋₊).filter Nat.Prime).card : ℝ) ≤
        ((⌊(1 + Δ) * E⌋₊ - ⌊E⌋₊ : ℕ) : ℝ) := by exact_mod_cast (h2 ▸ h1)
    rw [Nat.cast_sub hfl_le] at h3
    have hfl1 : (⌊(1 + Δ) * E⌋₊ : ℝ) ≤ (1 + Δ) * E := Nat.floor_le (by positivity)
    have hfl2 : E - 1 < (⌊E⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one E]
    linarith
  rw [hE_succ]
  calc
    ∑ p ∈ (Finset.Ioc ⌊E⌋₊ ⌊(1 + Δ) * E⌋₊).filter Nat.Prime, (1 / (p : ℝ))
      ≤ ∑ _p ∈ (Finset.Ioc ⌊E⌋₊ ⌊(1 + Δ) * E⌋₊).filter Nat.Prime, (1 / E) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_gt : ⌊E⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hp_gt_E : E < (p : ℝ) := by
          have h1 : (⌊E⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt
          linarith [Nat.lt_floor_add_one E]
        exact one_div_le_one_div_of_le hE_pos hp_gt_E.le
    _ = (((Finset.Ioc ⌊E⌋₊ ⌊(1 + Δ) * E⌋₊).filter Nat.Prime).card : ℝ) * (1 / E) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Δ * E + 1) * (1 / E) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = Δ + 1 / E := by field_simp [hE_pos.ne']
    _ ≤ Δ + 1 / jLo δ x := by
        have h1 := one_div_le_one_div_of_le hjLo_pos hE_ge_jLo
        linarith
    _ ≤ 2 * Δ := by linarith

end FouvryRadziwillDiv
