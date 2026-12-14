import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.WeightedInequalities
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRough
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedSieveCore
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsBase

open scoped BigOperators Classical
open Finset Filter

namespace Chen1978

/-!
# Unified Master Prefix-Switching Bridge (`switched_prefix_sum_upper`)

Splits any switched-term sum over leading-factor products `b ∈ B d` and outer primes `p ∈ innerBand d b`
into clean candidates (`≤ switchedCount N P_max W`) and non-clean candidates (`O(N^{1-η} (log N)^6)`),
then invokes `SwitchedSieveCore.master_switched_sieve_upper`.
-/

private noncomputable def prefixWeight (N : ℕ) (η : ℝ) (Vs : List ℝ)
    (B : ℕ → Finset ℕ) (loCut : ℕ → ℕ → ℕ) (a m : ℕ) : ℝ :=
  if 1 ≤ a ∧ (a : ℝ) ≤ (N : ℝ) ^ (1 - η) then
    ∑ d ∈ Finset.Icc 1 N, sigmaWeight N Vs d *
      ∑ b ∈ B d,
        if d * b ∣ a ∧ loCut d b = m ∧
           (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))
        then (1 : ℝ) else 0
  else 0

private lemma prefixWeight_nonneg (N : ℕ) (η : ℝ) (Vs : List ℝ)
    (B : ℕ → Finset ℕ) (loCut : ℕ → ℕ → ℕ) (a m : ℕ) :
    0 ≤ prefixWeight N η Vs B loCut a m := by
  unfold prefixWeight
  split_ifs
  · exact Finset.sum_nonneg fun d _ => mul_nonneg (sigmaWeight_nonneg N Vs d)
      (Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num)
  · exact le_rfl

private lemma siftCount_split_clean_nonclean {N d b p y : ℕ}
    (hN : 4 ≤ N) (hEven : Even N)
    (hd1 : 1 ≤ d) (hb1 : 1 ≤ b) (hpP : p.Prime) (hyp : y < p) :
    siftCount N (d * b * p) (y : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun n : ℕ =>
          (∀ ℓ ∈ n.primeFactors, (y : ℝ) ≤ (ℓ : ℝ)) ∧
          d * b * n * p < N ∧ (N - d * b * n * p).Prime)).card : ℝ) +
      ∑ ℓ ∈ (d * b).primeFactors, (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (ℓ : ℝ)) := by
  unfold siftCount BuchstabSwitching.sieveCount
  set S := ((candSet N).filter (fun c => d * b * p ∣ c)).filter
    (fun c => ∀ q ∈ ChenCore.siftPrimes N (d * b * p) (y : ℝ), ¬ q ∣ c)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  set S_clean := S.filter (fun c => ∀ ℓ ∈ (c / (d * b * p)).primeFactors, (y : ℝ) ≤ (ℓ : ℝ))
  set S_bad := S.filter (fun c => ¬ ∀ ℓ ∈ (c / (d * b * p)).primeFactors, (y : ℝ) ≤ (ℓ : ℝ))
  have hsplit : S ⊆ S_clean ∪ S_bad := by
    intro c hc
    by_cases h : ∀ ℓ ∈ (c / (d * b * p)).primeFactors, (y : ℝ) ≤ (ℓ : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, h⟩)
  have hdbp_pos : 0 < d * b * p := Nat.mul_pos (Nat.mul_pos hd1 hb1) hpP.pos
  have hclean_card : S_clean.card ≤
      ((Finset.Icc 1 N).filter (fun n : ℕ =>
        (∀ ℓ ∈ n.primeFactors, (y : ℝ) ≤ (ℓ : ℝ)) ∧
        d * b * n * p < N ∧ (N - d * b * n * p).Prime)).card := by
    refine Finset.card_le_card_of_injOn (fun c => c / (d * b * p)) ?_ ?_
    · intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcS, hcl⟩
      rcases Finset.mem_filter.mp hcS with ⟨hcF, _⟩
      rcases Finset.mem_filter.mp hcF with ⟨hcCand, hdvd⟩
      obtain ⟨hc2, hcN, _, _, hqP⟩ := candSet_mem_props hN hEven hcCand
      have he_eq : d * b * p * (c / (d * b * p)) = c := Nat.mul_div_cancel' hdvd
      have hcomm : d * b * (c / (d * b * p)) * p = c := by linarith [he_eq]
      have hn1 : 1 ≤ c / (d * b * p) := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdbp_pos
      have hnN : c / (d * b * p) ≤ N := (Nat.div_le_self c _).trans hcN.le
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnN⟩, hcl, ?_, ?_⟩
      · rwa [hcomm]
      · rwa [hcomm]
    · intro c₁ hc₁ c₂ hc₂ heq
      dsimp only at heq
      have h1 : d * b * p ∣ c₁ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).1).2
      have h2 : d * b * p ∣ c₂ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).1).2
      calc c₁ = d * b * p * (c₁ / (d * b * p)) := (Nat.mul_div_cancel' h1).symm
        _ = d * b * p * (c₂ / (d * b * p)) := by rw [heq]
        _ = c₂ := Nat.mul_div_cancel' h2
  have hbad_card : (S_bad.card : ℝ) ≤
      ∑ ℓ ∈ (d * b).primeFactors, (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (ℓ : ℝ)) := by
    have hcov : S_bad ⊆ (d * b).primeFactors.biUnion (fun ℓ =>
        (Finset.Icc 1 N).filter (fun c => d * b * p * ℓ ∣ c)) := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcS, hnot⟩
      rcases Finset.mem_filter.mp hcS with ⟨hcF, hsift⟩
      rcases Finset.mem_filter.mp hcF with ⟨hcCand, hdvd⟩
      obtain ⟨hc2, hcN, hcOdd, hcop, _⟩ := candSet_mem_props hN hEven hcCand
      push Not at hnot
      obtain ⟨ℓ, hℓpf, hℓlt⟩ := hnot
      have hℓP : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓpf
      have hℓdvd_n : ℓ ∣ c / (d * b * p) := Nat.dvd_of_mem_primeFactors hℓpf
      have he_eq : d * b * p * (c / (d * b * p)) = c := Nat.mul_div_cancel' hdvd
      have hℓdvd_c : ℓ ∣ c := by rw [← he_eq]; exact dvd_mul_of_dvd_right hℓdvd_n _
      have hℓ2 : 2 < ℓ := by
        have hne2 : ℓ ≠ 2 := by
          intro h2; subst h2
          rcases hcOdd with ⟨k, hk⟩; rcases hℓdvd_c with ⟨m, hm⟩; omega
        have := hℓP.two_le; omega
      have hℓndvdN : ¬ ℓ ∣ N := fun h => by
        have h1 : ℓ ∣ Nat.gcd c N := Nat.dvd_gcd hℓdvd_c h
        rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at h1
        exact hℓP.not_dvd_one h1
      have hℓdvd_all : ℓ ∣ N * (d * b * p) := by
        by_contra hnd
        have hmem : ℓ ∈ ChenCore.siftPrimes N (d * b * p) (y : ℝ) :=
          mem_siftPrimes.mpr ⟨hℓP, hℓ2, hnd, hℓlt⟩
        exact hsift ℓ hmem hℓdvd_c
      have hℓdvd_dbp : ℓ ∣ d * b * p := (hℓP.dvd_mul.mp hℓdvd_all).resolve_left hℓndvdN
      have hℓne_p : ℓ ≠ p := by
        have hℓlt_nat : ℓ < y := by exact_mod_cast hℓlt
        omega
      have hℓdvd_db : ℓ ∣ d * b :=
        (hℓP.dvd_mul.mp hℓdvd_dbp).resolve_right fun h =>
          hℓne_p ((Nat.prime_dvd_prime_iff_eq hℓP hpP).mp h)
      have hℓmem : ℓ ∈ (d * b).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hℓP, hℓdvd_db, Nat.mul_ne_zero (by omega) (by omega)⟩
      refine Finset.mem_biUnion.mpr ⟨ℓ, hℓmem, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hcN.le⟩, ?_⟩⟩
      rcases hℓdvd_n with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [← he_eq, ht]; ring
    have h1 : S_bad.card ≤ ∑ ℓ ∈ (d * b).primeFactors,
        ((Finset.Icc 1 N).filter (fun c => d * b * p * ℓ ∣ c)).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have h2 : (S_bad.card : ℝ) ≤ ∑ ℓ ∈ (d * b).primeFactors,
        (((Finset.Icc 1 N).filter (fun c => d * b * p * ℓ ∣ c)).card : ℝ) := by
      exact_mod_cast h1
    refine h2.trans (Finset.sum_le_sum fun ℓ hℓ => ?_)
    have hℓpos : 0 < ℓ := (Nat.prime_of_mem_primeFactors hℓ).pos
    have hMpos : 0 < d * b * p * ℓ := Nat.mul_pos hdbp_pos hℓpos
    have hcard_mul : ((Finset.Icc 1 N).filter (fun c => d * b * p * ℓ ∣ c)).card ≤
        N / (d * b * p * ℓ) := by
      refine (Finset.card_le_card_of_injOn (fun c => c / (d * b * p * ℓ))
        (fun c hc => by
          rcases Finset.mem_filter.mp hc with ⟨hcI, hcdvd⟩
          rcases Finset.mem_Icc.mp hcI with ⟨hc1, hcN⟩
          exact Finset.mem_Icc.mpr
            ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hcdvd) hMpos, Nat.div_le_div_right hcN⟩)
        (fun c₁ hc₁ c₂ hc₂ heq => by
          dsimp only at heq
          have h1 := (Finset.mem_filter.mp hc₁).2
          have h2 := (Finset.mem_filter.mp hc₂).2
          calc c₁ = d * b * p * ℓ * (c₁ / (d * b * p * ℓ)) := (Nat.mul_div_cancel' h1).symm
            _ = d * b * p * ℓ * (c₂ / (d * b * p * ℓ)) := by rw [heq]
            _ = c₂ := Nat.mul_div_cancel' h2)).trans ?_
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    calc (((Finset.Icc 1 N).filter (fun c => d * b * p * ℓ ∣ c)).card : ℝ)
        ≤ ((N / (d * b * p * ℓ) : ℕ) : ℝ) := by exact_mod_cast hcard_mul
      _ ≤ (N : ℝ) / ((d * b * p * ℓ : ℕ) : ℝ) := Nat.cast_div_le
      _ = (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (ℓ : ℝ)) := by push_cast; rfl
  have hS_le : (S.card : ℝ) ≤ (S_clean.card : ℝ) + (S_bad.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  have hclR : (S_clean.card : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun n : ℕ =>
        (∀ ℓ ∈ n.primeFactors, (y : ℝ) ≤ (ℓ : ℝ)) ∧
        d * b * n * p < N ∧ (N - d * b * n * p).Prime)).card : ℝ) := by
    exact_mod_cast hclean_card
  linarith

private lemma prefixWeight_sum_collapse {N : ℕ} {η : ℝ}
    {Vs : List ℝ} {B : ℕ → Finset ℕ} {loCut : ℕ → ℕ → ℕ} (g : ℕ → ℕ → ℝ) :
    ∑ a ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, prefixWeight N η Vs B loCut a m * g a m =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N Vs d *
        ∑ b ∈ B d,
          ∑ a ∈ Finset.Icc 1 N,
            if (a : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧ d * b ∣ a ∧
               (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ)) ∧
               loCut d b ∈ Finset.Icc 1 N
            then g a (loCut d b)
            else 0 := by
  have hinner : ∀ a ∈ Finset.Icc 1 N,
      ∑ m ∈ Finset.Icc 1 N, prefixWeight N η Vs B loCut a m * g a m =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N Vs d *
        ∑ b ∈ B d,
          if (a : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧ d * b ∣ a ∧
             (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ)) ∧
             loCut d b ∈ Finset.Icc 1 N
          then g a (loCut d b)
          else 0 := by
    intro a haI
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haI).1
    unfold prefixWeight
    by_cases ha_cap : (a : ℝ) ≤ (N : ℝ) ^ (1 - η)
    · simp only [ha1, ha_cap, and_self, ↓reduceIte, true_and]
      have hstep1 : (∑ m ∈ Finset.Icc 1 N,
          (∑ d ∈ Finset.Icc 1 N, sigmaWeight N Vs d *
            ∑ b ∈ B d,
              if d * b ∣ a ∧ loCut d b = m ∧
                 (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))
              then (1 : ℝ) else 0) * g a m) =
          ∑ d ∈ Finset.Icc 1 N, sigmaWeight N Vs d *
            ∑ b ∈ B d, ∑ m ∈ Finset.Icc 1 N,
              (if d * b ∣ a ∧ loCut d b = m ∧
                  (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))
               then (1 : ℝ) else 0) * g a m := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        have h2 : (∑ m ∈ Finset.Icc 1 N,
            sigmaWeight N Vs d *
              (∑ b ∈ B d,
                if d * b ∣ a ∧ loCut d b = m ∧
                   (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))
                then (1 : ℝ) else 0) * g a m) =
            sigmaWeight N Vs d *
              ∑ m ∈ Finset.Icc 1 N, ∑ b ∈ B d,
                (if d * b ∣ a ∧ loCut d b = m ∧
                    (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))
                 then (1 : ℝ) else 0) * g a m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_assoc, Finset.sum_mul]
        rw [h2, Finset.sum_comm]
      rw [hstep1]
      refine Finset.sum_congr rfl fun d _ => congrArg (sigmaWeight N Vs d * ·)
        (Finset.sum_congr rfl fun b _ => ?_)
      by_cases hcond : d * b ∣ a ∧
          (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))
      · have hcon : (∑ m ∈ Finset.Icc 1 N,
            (if d * b ∣ a ∧ loCut d b = m ∧
                (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))
             then (1 : ℝ) else 0) * g a m) =
            ∑ m ∈ Finset.Icc 1 N, if m = loCut d b then g a m else 0 :=
          Finset.sum_congr rfl fun m _ => by
            by_cases hm : m = loCut d b
            · subst hm
              rw [ite_eq_left_iff.mpr fun hnot => absurd ⟨hcond.1, rfl, hcond.2⟩ hnot,
                ite_eq_left_iff.mpr fun hnot => absurd rfl hnot, one_mul]
            · have hm' : loCut d b ≠ m := Ne.symm hm
              simp only [hm, hm', false_and, and_false, ↓reduceIte, zero_mul]
        rw [hcon, Finset.sum_ite_eq']
        by_cases hloI : loCut d b ∈ Finset.Icc 1 N
        · rw [ite_eq_left_iff.mpr fun hnot => absurd hloI hnot,
            ite_eq_left_iff.mpr fun hnot => absurd ⟨hcond.1, hcond.2, hloI⟩ hnot]
        · simp only [hloI, and_false, ↓reduceIte]
      · have hzero : (∑ m ∈ Finset.Icc 1 N,
            (if d * b ∣ a ∧ loCut d b = m ∧
                (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))
             then (1 : ℝ) else 0) * g a m) = 0 :=
          Finset.sum_eq_zero fun m _ => by
            have hnot : ¬ (d * b ∣ a ∧ loCut d b = m ∧
                (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))) :=
              fun h => hcond ⟨h.1, h.2.2⟩
            simp only [hnot, ↓reduceIte, zero_mul]
        rw [hzero]
        have hnot2 : ¬ (d * b ∣ a ∧
            (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ)) ∧
            loCut d b ∈ Finset.Icc 1 N) := fun h => hcond ⟨h.1, h.2.1⟩
        rw [if_neg hnot2]
    · simp [ha_cap]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm

private lemma prefixWeight_supp_and_sum {k N : ℕ} {η P_max : ℝ}
    (hN2 : 2 ≤ N) (hη : 0 < η)
    (spec : FactorSpec k N) (B : ℕ → Finset ℕ) (loCut : ℕ → ℕ → ℕ)
    (hVpos : ∀ V ∈ spec.Vs, 0 < V)
    (hd_pf_ge : ∀ d, sigmaWeight N spec.Vs d ≠ 0 →
      ∀ ℓ ∈ d.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ))
    (hB_supp : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
      ∀ b ∈ B d,
        1 ≤ b ∧ b.primeFactors.Nonempty ∧
        (∀ ℓ ∈ b.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ)) ∧
        (N : ℝ) ^ η ≤ (loCut d b : ℝ) ∧ (loCut d b : ℝ) ≤ P_max) :
    (∀ a m, prefixWeight N η spec.Vs B loCut a m ≠ 0 →
      (N : ℝ) ^ η ≤ (a : ℝ) ∧ (a : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧
      (∀ ℓ ∈ a.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ)) ∧
      (N : ℝ) ^ η ≤ (m : ℝ) ∧ (m : ℝ) ≤ P_max) ∧
    (∀ a ∈ Finset.Icc 1 N,
      ∑ m ∈ Finset.Icc 1 N, prefixWeight N η spec.Vs B loCut a m ≤
        (k.factorial : ℝ) * ((2 : ℝ) ^ ⌊1 / η⌋₊) ^ 2) := by
  have hsupp : ∀ a m, prefixWeight N η spec.Vs B loCut a m ≠ 0 →
      (N : ℝ) ^ η ≤ (a : ℝ) ∧ (a : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧
      (∀ ℓ ∈ a.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ)) ∧
      (N : ℝ) ^ η ≤ (m : ℝ) ∧ (m : ℝ) ≤ P_max := by
    intro a m hW0
    unfold prefixWeight at hW0
    have hcond : 1 ≤ a ∧ (a : ℝ) ≤ (N : ℝ) ^ (1 - η) := by
      split_ifs at hW0 with hc
      · exact hc
      · exact absurd rfl hW0
    rw [if_pos hcond] at hW0
    obtain ⟨d, hdI, hdne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW0
    have hsig_ne : sigmaWeight N spec.Vs d ≠ 0 := fun h0 => hdne (by rw [h0, zero_mul])
    have hb_sum_ne : (∑ b ∈ B d,
        if d * b ∣ a ∧ loCut d b = m ∧
           (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))
        then (1 : ℝ) else 0) ≠ 0 := fun h0 => hdne (by rw [h0, mul_zero])
    obtain ⟨b, hbB, hbne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb_sum_ne
    have hbp : d * b ∣ a ∧ loCut d b = m ∧
        (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ)) := by
      split_ifs at hbne with h
      · exact h
      · exact absurd rfl hbne
    obtain ⟨hb1, hbNE, hb_pf, hlo_ge, hlo_le⟩ := hB_supp d hdI hsig_ne b hbB
    obtain ⟨hd1, _, _, _, _, _⟩ := sigmaWeight_support hN2 spec.Vs hVpos hsig_ne
    have hsup_ge : (N : ℝ) ^ η ≤ (maxPrimeFac b : ℝ) := by
      obtain ⟨r, hr⟩ := hbNE
      exact (hb_pf r hr).trans (by exact_mod_cast Finset.le_sup (f := id) hr)
    have ha_ge : (N : ℝ) ^ η ≤ (a : ℝ) := by
      obtain ⟨r, hr⟩ := hbNE
      have hr_le_b : r ≤ b := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hr)
      have hb_le_a : b ≤ a := Nat.le_of_dvd (by omega) (dvd_trans (dvd_mul_left b d) hbp.1)
      exact (hb_pf r hr).trans (by exact_mod_cast hr_le_b.trans hb_le_a)
    have ha_pf : ∀ ℓ ∈ a.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ) := by
      intro ℓ hℓ
      have ha_eq : d * b * (a / (d * b)) = a := Nat.mul_div_cancel' hbp.1
      have hq_ne : a / (d * b) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at ha_eq; omega
      rw [← ha_eq, Nat.primeFactors_mul (Nat.mul_ne_zero (by omega) (by omega)) hq_ne,
        Nat.primeFactors_mul (by omega) (by omega), Finset.mem_union, Finset.mem_union] at hℓ
      rcases hℓ with (hℓd | hℓb) | hℓn
      · exact hd_pf_ge d hsig_ne ℓ hℓd
      · exact hb_pf ℓ hℓb
      · exact hsup_ge.trans (hbp.2.2 ℓ hℓn)
    exact ⟨ha_ge, hcond.2, ha_pf, hbp.2.1 ▸ hlo_ge, hbp.2.1 ▸ hlo_le⟩
  refine ⟨hsupp, fun a haI => ?_⟩
  by_cases hall0 : ∀ m ∈ Finset.Icc 1 N, prefixWeight N η spec.Vs B loCut a m = 0
  · rw [Finset.sum_eq_zero hall0]; positivity
  · push Not at hall0
    obtain ⟨m₀, _, hm₀ne⟩ := hall0
    obtain ⟨_, _, ha_pf, _, _⟩ := hsupp a m₀ hm₀ne
    rcases Finset.mem_Icc.mp haI with ⟨ha1, haN⟩
    have hdiv_card : a.divisors.card ≤ 2 ^ ⌊1 / η⌋₊ :=
      (card_divisors_le_two_pow_primeFactorsList a ha1).trans
        (Nat.pow_le_pow_right (by decide)
          (primeFactorsList_length_le_of_min_prime hN2 hη ha1 haN ha_pf))
    have hsum_le1 : ∑ m ∈ Finset.Icc 1 N, prefixWeight N η spec.Vs B loCut a m ≤
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ b ∈ B d, if d * b ∣ a then (1 : ℝ) else 0 := by
      have hpt : ∀ m ∈ Finset.Icc 1 N, prefixWeight N η spec.Vs B loCut a m ≤
          ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
            ∑ b ∈ B d, if d * b ∣ a ∧ loCut d b = m then (1 : ℝ) else 0 := by
        intro m _
        unfold prefixWeight
        split_ifs
        · refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun b _ => by
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd ⟨h1.1, h1.2.1⟩ h2
              · exact zero_le_one
              · exact le_rfl)
            (sigmaWeight_nonneg N spec.Vs d)
        · exact Finset.sum_nonneg fun d _ => mul_nonneg (sigmaWeight_nonneg N spec.Vs d)
            (Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num)
      calc ∑ m ∈ Finset.Icc 1 N, prefixWeight N η spec.Vs B loCut a m
          ≤ ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
              ∑ b ∈ B d, if d * b ∣ a ∧ loCut d b = m then (1 : ℝ) else 0 :=
            Finset.sum_le_sum hpt
        _ = ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
              ∑ b ∈ B d, ∑ m ∈ Finset.Icc 1 N,
                if d * b ∣ a ∧ loCut d b = m then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
        _ ≤ ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
              ∑ b ∈ B d, if d * b ∣ a then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun b _ => ?_) (sigmaWeight_nonneg N spec.Vs d)
            by_cases hdvd : d * b ∣ a
            · simp only [hdvd, true_and, ↓reduceIte]
              have hcon : (∑ m ∈ Finset.Icc 1 N, if loCut d b = m then (1 : ℝ) else 0) =
                  ∑ m ∈ Finset.Icc 1 N, if m = loCut d b then (1 : ℝ) else 0 :=
                Finset.sum_congr rfl fun m _ => by simp [eq_comm]
              rw [hcon, Finset.sum_ite_eq']
              split_ifs <;> norm_num
            · simp [hdvd]
    have hfac_le : ∀ d, sigmaWeight N spec.Vs d ≤ (k.factorial : ℝ) := fun d =>
      (sw_sigmaWeight_le_factorial hN2 spec.Vs hVpos d).trans
        (by exact_mod_cast Nat.factorial_le spec.len_le)
    have hinner : ∀ d ∈ Finset.Icc 1 N,
        sigmaWeight N spec.Vs d * (∑ b ∈ B d, if d * b ∣ a then (1 : ℝ) else 0) ≤
        if d ∈ a.divisors then (k.factorial : ℝ) * (a.divisors.card : ℝ) else 0 := by
      intro d _
      by_cases hd_div : d ∈ a.divisors
      · rw [if_pos hd_div]
        have hb_sub : (B d).filter (fun b => d * b ∣ a) ⊆ a.divisors := fun b hb =>
          Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left b d) (Finset.mem_filter.mp hb).2, by omega⟩
        have hb_sum : (∑ b ∈ B d, if d * b ∣ a then (1 : ℝ) else 0) ≤ (a.divisors.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_card hb_sub
        exact mul_le_mul (hfac_le d) hb_sum
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
      · rw [if_neg hd_div]
        have hzero : (∑ b ∈ B d, if d * b ∣ a then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun b _ => by
            split_ifs with h
            · exfalso; exact hd_div (Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right d b) h, by omega⟩)
            · rfl
        rw [hzero, mul_zero]
    have hsum_le2 : (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ b ∈ B d, if d * b ∣ a then (1 : ℝ) else 0) ≤
        (k.factorial : ℝ) * (a.divisors.card : ℝ) ^ 2 := by
      have h1 : (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
            ∑ b ∈ B d, if d * b ∣ a then (1 : ℝ) else 0) ≤
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∈ a.divisors),
            (k.factorial : ℝ) * (a.divisors.card : ℝ) := by
        rw [Finset.sum_filter]
        exact Finset.sum_le_sum hinner
      have h2 : ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∈ a.divisors),
            (k.factorial : ℝ) * (a.divisors.card : ℝ) ≤
          ∑ _d ∈ a.divisors, (k.factorial : ℝ) * (a.divisors.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => (Finset.mem_filter.mp hd).2)
          fun _ _ _ => by positivity
      calc _ ≤ ∑ _d ∈ a.divisors, (k.factorial : ℝ) * (a.divisors.card : ℝ) := h1.trans h2
        _ = (a.divisors.card : ℝ) * ((k.factorial : ℝ) * (a.divisors.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (k.factorial : ℝ) * (a.divisors.card : ℝ) ^ 2 := by ring
    have hdivR : (a.divisors.card : ℝ) ≤ (2 : ℝ) ^ ⌊1 / η⌋₊ := by exact_mod_cast hdiv_card
    calc ∑ m ∈ Finset.Icc 1 N, prefixWeight N η spec.Vs B loCut a m
        ≤ (k.factorial : ℝ) * (a.divisors.card : ℝ) ^ 2 := hsum_le1.trans hsum_le2
      _ ≤ (k.factorial : ℝ) * ((2 : ℝ) ^ ⌊1 / η⌋₊) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hdivR 2) (by positivity)

private lemma clean_sum_le_switchedCount {k N : ℕ} {η P_max : ℝ}
    (hN2 : 2 ≤ N) (hη : 0 < η) (hP_leN : P_max ≤ (N : ℝ))
    (spec : FactorSpec k N) (B : ℕ → Finset ℕ) (loCut : ℕ → ℕ → ℕ)
    (innerBand : ℕ → ℕ → Finset ℕ) (hVpos : ∀ V ∈ spec.Vs, 0 < V)
    (hlo_props : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 → ∀ b ∈ B d,
      1 ≤ b ∧ (N : ℝ) ^ η ≤ (loCut d b : ℝ) ∧ loCut d b ∈ Finset.Icc 1 N ∧
      (∀ p ∈ innerBand d b, p.Prime ∧ loCut d b < p ∧ (p : ℝ) < P_max)) :
    (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
      ∑ b ∈ B d, ∑ p ∈ innerBand d b,
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
          (∀ ℓ ∈ n.primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ)) ∧
          d * b * n * p < N ∧ (N - d * b * n * p).Prime)).card : ℝ)) ≤
    switchedCount N P_max (prefixWeight N η spec.Vs B loCut) := by
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsw_rew := prefixWeight_sum_collapse (N := N) (η := η) (Vs := spec.Vs)
    (B := B) (loCut := loCut)
    (fun a m => (((Finset.Icc 1 N).filter (fun p : ℕ =>
      p.Prime ∧ (m : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p < N ∧ (N - a * p).Prime)).card : ℝ))
  unfold switchedCount
  rw [hsw_rew]
  refine Finset.sum_le_sum fun d hdI => ?_
  by_cases hsig : sigmaWeight N spec.Vs d = 0
  · simp [hsig]
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hbB => ?_)
      (sigmaWeight_nonneg N spec.Vs d)
    obtain ⟨hb1, hlo_ge, hloI, hinnerP⟩ := hlo_props d hdI hsig b hbB
    obtain ⟨hd1, _, _, _, _, _⟩ := sigmaWeight_support hN2 spec.Vs hVpos hsig
    set CleanN := (Finset.Icc 1 N).filter (fun n : ℕ =>
      ∀ ℓ ∈ n.primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))
    have hswap : (∑ p ∈ innerBand d b,
          (((Finset.Icc 1 N).filter (fun n : ℕ =>
            (∀ ℓ ∈ n.primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ)) ∧
            d * b * n * p < N ∧ (N - d * b * n * p).Prime)).card : ℝ)) =
        ∑ n ∈ CleanN,
          (((innerBand d b).filter (fun p : ℕ =>
            d * b * n * p < N ∧ (N - d * b * n * p).Prime)).card : ℝ) := by
      have h1 : ∀ p ∈ innerBand d b,
          (((Finset.Icc 1 N).filter (fun n : ℕ =>
            (∀ ℓ ∈ n.primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ)) ∧
            d * b * n * p < N ∧ (N - d * b * n * p).Prime)).card : ℝ) =
          ∑ n ∈ CleanN, if d * b * n * p < N ∧ (N - d * b * n * p).Prime then (1 : ℝ) else 0 := by
        intro p _
        rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hswap]
    set Nset := CleanN.filter (fun n : ℕ => ((d * b * n : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - η))
    have hle_img :
        (∑ n ∈ CleanN,
          (((innerBand d b).filter (fun p : ℕ =>
            d * b * n * p < N ∧ (N - d * b * n * p).Prime)).card : ℝ)) ≤
        ∑ n ∈ Nset,
          (((Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧
            (d * b * n) * p < N ∧ (N - (d * b * n) * p).Prime)).card : ℝ) := by
      have hNset_eq : ∑ n ∈ Nset,
            (((Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧
              (d * b * n) * p < N ∧ (N - (d * b * n) * p).Prime)).card : ℝ) =
          ∑ n ∈ CleanN,
            if ((d * b * n : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - η)
            then (((Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧
              (d * b * n) * p < N ∧ (N - (d * b * n) * p).Prime)).card : ℝ)
            else 0 := by dsimp only [Nset]; exact Finset.sum_filter _ _
      rw [hNset_eq]
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases hcap : ((d * b * n : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - η)
      · simp only [hcap, ↓reduceIte]
        have hsub : (innerBand d b).filter (fun p : ℕ => d * b * n * p < N ∧ (N - d * b * n * p).Prime) ⊆
            (Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧
              (d * b * n) * p < N ∧ (N - (d * b * n) * p).Prime) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpB, hlt, hqP⟩
          obtain ⟨hpP, hlo_lt, hp_ltP⟩ := hinnerP p hpB
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, ?_⟩,
            hpP, by exact_mod_cast hlo_lt, hp_ltP, hlt, hqP⟩
          exact_mod_cast (hp_ltP.le.trans hP_leN)
        exact_mod_cast Finset.card_le_card hsub
      · simp only [hcap, ↓reduceIte]
        have hempty : (innerBand d b).filter (fun p : ℕ => d * b * n * p < N ∧ (N - d * b * n * p).Prime) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hp ⟨hlt, _⟩
          obtain ⟨_, hlo_lt, _⟩ := hinnerP p hp
          have hp_ge : (N : ℝ) ^ η < (p : ℝ) := lt_of_le_of_lt hlo_ge (by exact_mod_cast hlo_lt)
          have hltR : ((d * b * n : ℕ) : ℝ) * (p : ℝ) < (N : ℝ) := by
            have : ((d * b * n * p : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hlt
            rwa [Nat.cast_mul] at this
          have h1 : (N : ℝ) ^ (1 - η) < ((d * b * n : ℕ) : ℝ) := lt_of_not_ge hcap
          have h2 : (N : ℝ) ^ (1 - η) * (N : ℝ) ^ η = (N : ℝ) := by
            rw [← Real.rpow_add hNpos]; norm_num
          have h3 := mul_lt_mul h1 hp_ge.le (Real.rpow_pos_of_pos hNpos η) (by positivity)
          linarith
        rw [hempty, Finset.card_empty, Nat.cast_zero]
    refine hle_img.trans ?_
    have hinj : Set.InjOn (fun n => d * b * n) (Nset : Set ℕ) :=
      fun n₁ _ n₂ _ heq => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd1 hb1) heq
    have himg_sub : Nset.image (fun n => d * b * n) ⊆ Finset.Icc 1 N := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hnC, hcap⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnC).1).1
      have hleN : ((d * b * n : ℕ) : ℝ) ≤ (N : ℝ) :=
        hcap.trans (by simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hNgt1.le (by linarith : 1 - η ≤ 1))
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hd1 hb1) hn1, by exact_mod_cast hleN⟩
    have hrew_img : ∑ n ∈ Nset,
          (((Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧
            (d * b * n) * p < N ∧ (N - (d * b * n) * p).Prime)).card : ℝ) =
        ∑ a ∈ Nset.image (fun n => d * b * n),
          if (a : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧ d * b ∣ a ∧
             (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ)) ∧
             loCut d b ∈ Finset.Icc 1 N
          then (((Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧
            a * p < N ∧ (N - a * p).Prime)).card : ℝ)
          else 0 := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun n hn => ?_
      rcases Finset.mem_filter.mp hn with ⟨hnC, hcap⟩
      have hcl := (Finset.mem_filter.mp hnC).2
      have hdiv : d * b * n / (d * b) = n := Nat.mul_div_cancel_left n (Nat.mul_pos hd1 hb1)
      split_ifs with h
      · rfl
      · exfalso; exact h ⟨hcap, dvd_mul_right (d * b) n, by rwa [hdiv], hloI⟩
    rw [hrew_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by split_ifs <;> positivity

private lemma switchedMass_le_per_d {k N : ℕ} {η P_max M_const : ℝ}
    (hN2 : 2 ≤ N) (spec : FactorSpec k N) (B : ℕ → Finset ℕ) (loCut : ℕ → ℕ → ℕ)
    (hVpos : ∀ V ∈ spec.Vs, 0 < V)
    (hb1_all : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 → ∀ b ∈ B d, 1 ≤ b)
    (hMass : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
      ∑ b ∈ B d,
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
          p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
          roughCount ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))) (maxPrimeFac b : ℝ) ≤
        M_const * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d)))) :
    switchedMass N P_max (prefixWeight N η spec.Vs B loCut) ≤
      M_const * (N : ℝ) *
        (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d / ((d : ℝ) * Real.log (dBar N d))) := by
  have hswM_rew := prefixWeight_sum_collapse (N := N) (η := η) (Vs := spec.Vs)
    (B := B) (loCut := loCut)
    (fun a m => (((Finset.Icc 1 N).filter (fun p : ℕ =>
      p.Prime ∧ (m : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p ≤ N)).card : ℝ))
  unfold switchedMass
  rw [hswM_rew, Finset.mul_sum]
  refine Finset.sum_le_sum fun d hdI => ?_
  by_cases hsig : sigmaWeight N spec.Vs d = 0
  · simp [hsig]
  · obtain ⟨hd1, _, _, _, _, _⟩ := sigmaWeight_support hN2 spec.Vs hVpos hsig
    have hd_mass : (∑ b ∈ B d,
          ∑ a ∈ Finset.Icc 1 N,
            if (a : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧ d * b ∣ a ∧
               (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ)) ∧
               loCut d b ∈ Finset.Icc 1 N
            then (((Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p ≤ N)).card : ℝ)
            else 0) ≤
        M_const * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by
      refine (Finset.sum_le_sum fun b hbB => ?_).trans (hMass d hdI hsig)
      have hb1 : 1 ≤ b := hb1_all d hdI hsig b hbB
      set Pset := (Finset.Icc 1 N).filter (fun p : ℕ =>
        p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max)
      have hswap_m : (∑ a ∈ Finset.Icc 1 N,
            if (a : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧ d * b ∣ a ∧
               (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ)) ∧
               loCut d b ∈ Finset.Icc 1 N
            then (((Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p ≤ N)).card : ℝ)
            else 0) ≤
          ∑ p ∈ Pset,
            (((Finset.Icc 1 N).filter (fun a : ℕ =>
              d * b ∣ a ∧ a * p ≤ N ∧
              (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ)))).card : ℝ) := by
        have h1 : ∀ a ∈ Finset.Icc 1 N,
            (if (a : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧ d * b ∣ a ∧
                (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ)) ∧
                loCut d b ∈ Finset.Icc 1 N
             then (((Finset.Icc 1 N).filter (fun p : ℕ =>
               p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p ≤ N)).card : ℝ)
             else 0) ≤
            ∑ p ∈ Pset, if d * b ∣ a ∧ a * p ≤ N ∧
              (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))
            then (1 : ℝ) else 0 := by
          intro a _
          split_ifs with hc
          · have heq : (Finset.Icc 1 N).filter (fun p : ℕ =>
                p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p ≤ N) =
                Pset.filter (fun p : ℕ => a * p ≤ N) := by
              ext p; simp only [Pset, Finset.mem_filter]; tauto
            rw [heq]
            have hcard_eq : ((Pset.filter (fun p : ℕ => a * p ≤ N)).card : ℝ) =
                ∑ _p ∈ Pset.filter (fun p : ℕ => a * p ≤ N), (1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [hcard_eq]
            have hsub1 : ∑ _p ∈ Pset.filter (fun p : ℕ => a * p ≤ N), (1 : ℝ) ≤
                ∑ p ∈ Pset.filter (fun p : ℕ => a * p ≤ N),
                  if d * b ∣ a ∧ a * p ≤ N ∧
                    (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))
                  then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun p hp => by
                split_ifs with h
                · exact le_rfl
                · exfalso; exact h ⟨hc.2.1, (Finset.mem_filter.mp hp).2, hc.2.2.1⟩
            exact hsub1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by split_ifs <;> norm_num)
          · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        calc _ ≤ ∑ a ∈ Finset.Icc 1 N, ∑ p ∈ Pset,
              if d * b ∣ a ∧ a * p ≤ N ∧
                (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))
              then (1 : ℝ) else 0 := Finset.sum_le_sum h1
          _ = ∑ p ∈ Pset, ∑ a ∈ Finset.Icc 1 N,
              if d * b ∣ a ∧ a * p ≤ N ∧
                (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))
              then (1 : ℝ) else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun p _ => by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      refine hswap_m.trans (Finset.sum_le_sum fun p hp => ?_)
      have hpP : p.Prime := (Finset.mem_filter.mp hp).2.1
      unfold roughCount
      have hcard : ((Finset.Icc 1 N).filter (fun a : ℕ =>
          d * b ∣ a ∧ a * p ≤ N ∧
          (∀ ℓ ∈ (a / (d * b)).primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ)))).card ≤
        ((Finset.Icc 1 ⌊(N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))⌋₊).filter
          (fun n : ℕ => ∀ ℓ ∈ n.primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ))).card := by
        refine Finset.card_le_card_of_injOn (fun a => a / (d * b)) ?_ ?_
        · intro a ha
          rcases Finset.mem_filter.mp ha with ⟨haI, hdvd, hap, hcl⟩
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haI).1
          have ha_eq : d * b * (a / (d * b)) = a := Nat.mul_div_cancel' hdvd
          have hn1 : 1 ≤ a / (d * b) := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.mul_pos hd1 hb1)
          have hn_le : a / (d * b) ≤ ⌊(N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))⌋₊ := by
            refine Nat.le_floor ?_
            have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
            have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
            have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
            rw [le_div_iff₀ (by positivity)]
            have hmul : (a / (d * b)) * (d * b * p) ≤ N := by
              have : (a / (d * b)) * (d * b * p) = a * p := by
                rw [← mul_assoc, mul_comm (a / (d * b)), ha_eq]
              linarith
            have hmulR : (((a / (d * b)) * (d * b * p) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmul
            push_cast at hmulR; linarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn_le⟩, hcl⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          dsimp only at heq
          have h1 := (Finset.mem_filter.mp ha₁).2.1
          have h2 := (Finset.mem_filter.mp ha₂).2.1
          calc a₁ = d * b * (a₁ / (d * b)) := (Nat.mul_div_cancel' h1).symm
            _ = d * b * (a₂ / (d * b)) := by rw [heq]
            _ = a₂ := Nat.mul_div_cancel' h2
      exact Nat.cast_le.mpr hcard
    calc sigmaWeight N spec.Vs d * _
        ≤ sigmaWeight N spec.Vs d * (M_const * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d)))) :=
          mul_le_mul_of_nonneg_left hd_mass (sigmaWeight_nonneg N spec.Vs d)
      _ = M_const * (N : ℝ) * (sigmaWeight N spec.Vs d / ((d : ℝ) * Real.log (dBar N d))) := by ring

private lemma bad_sum_le_raw {k N : ℕ} {η P_max : ℝ}
    (hN2 : 2 ≤ N) (hP_leN : P_max ≤ (N : ℝ))
    (spec : FactorSpec k N) (B : ℕ → Finset ℕ) (innerBand : ℕ → ℕ → Finset ℕ)
    (hVpos : ∀ V ∈ spec.Vs, 0 < V)
    (hd_pf_ge : ∀ d, sigmaWeight N spec.Vs d ≠ 0 → ∀ ℓ ∈ d.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ))
    (hB_bad : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
      (∀ b ∈ B d, 1 ≤ b ∧ b.primeFactors.card ≤ 5 ∧
        (∀ ℓ ∈ b.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ)) ∧
        (∀ p ∈ innerBand d b, p.Prime ∧ (p : ℝ) < P_max)) ∧
      ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 5) :
    (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
      ∑ b ∈ B d, ∑ p ∈ innerBand d b,
        ∑ ℓ ∈ (d * b).primeFactors, (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (ℓ : ℝ))) ≤
    (((k + 5 : ℕ) : ℝ) * (N : ℝ) / (N : ℝ) ^ η) * (1 + Real.log (N : ℝ)) ^ 6 *
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d / (d : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hdI => ?_
  by_cases hsig : sigmaWeight N spec.Vs d = 0
  · simp [hsig]
  · obtain ⟨hd1, _, _, _, _, _⟩ := sigmaWeight_support hN2 spec.Vs hVpos hsig
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hd_pf_card : d.primeFactors.card ≤ k :=
      (sw_sigmaWeight_primeFactors_card_le hN2 hVpos hsig).trans spec.len_le
    obtain ⟨hB_pt, hBrecip⟩ := hB_bad d hdI hsig
    have hb_step : ∀ b ∈ B d,
        (∑ p ∈ innerBand d b,
          ∑ ℓ ∈ (d * b).primeFactors, (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (ℓ : ℝ))) ≤
        (((k + 5 : ℕ) : ℝ) * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η)) *
          (1 + Real.log (N : ℝ)) * ((1 : ℝ) / (b : ℝ)) := by
      intro b hbB
      obtain ⟨hb1, hb_card, hb_pf, hinnerP⟩ := hB_pt b hbB
      have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
      have hdb_card : (d * b).primeFactors.card ≤ k + 5 := by
        rw [Nat.primeFactors_mul (by omega) (by omega)]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add hd_pf_card hb_card)
      have hp_step : ∀ p ∈ innerBand d b,
          (∑ ℓ ∈ (d * b).primeFactors, (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (ℓ : ℝ))) ≤
          (((k + 5 : ℕ) : ℝ) * (N : ℝ) / ((d : ℝ) * (b : ℝ) * (N : ℝ) ^ η)) * ((1 : ℝ) / (p : ℝ)) := by
        intro p hp
        have hpP : p.Prime := (hinnerP p hp).1
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
        have hℓ_le : ∀ ℓ ∈ (d * b).primeFactors,
            (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (ℓ : ℝ)) ≤
            (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (N : ℝ) ^ η) := by
          intro ℓ hℓ
          rw [Nat.primeFactors_mul (by omega) (by omega), Finset.mem_union] at hℓ
          have hℓge : (N : ℝ) ^ η ≤ (ℓ : ℝ) := hℓ.elim (hd_pf_ge d hsig ℓ) (hb_pf ℓ)
          refine div_le_div_of_nonneg_left hNpos.le (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hℓge (by positivity)
        calc ∑ ℓ ∈ (d * b).primeFactors, (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (ℓ : ℝ))
            ≤ ∑ _ℓ ∈ (d * b).primeFactors, (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (N : ℝ) ^ η) :=
              Finset.sum_le_sum hℓ_le
          _ = ((d * b).primeFactors.card : ℝ) * ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (N : ℝ) ^ η)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((k + 5 : ℕ) : ℝ) * ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (N : ℝ) ^ η)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hdb_card) (by positivity)
          _ = (((k + 5 : ℕ) : ℝ) * (N : ℝ) / ((d : ℝ) * (b : ℝ) * (N : ℝ) ^ η)) * ((1 : ℝ) / (p : ℝ)) := by
              ring
      have hsub_p : innerBand d b ⊆ Finset.Icc 1 N := by
        intro p hp
        obtain ⟨hpP, hpPmax⟩ := hinnerP p hp
        exact Finset.mem_Icc.mpr ⟨hpP.one_le, by exact_mod_cast (hpPmax.le.trans hP_leN)⟩
      have hharm : ∑ p ∈ innerBand d b, (1 : ℝ) / (p : ℝ) ≤ 1 + Real.log (N : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_p fun _ _ _ => by positivity).trans
          (ExceptionalModuli.sum_inv_nat_le_one_add_log N hN1)
      calc ∑ p ∈ innerBand d b, ∑ ℓ ∈ (d * b).primeFactors,
              (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (ℓ : ℝ))
          ≤ ∑ p ∈ innerBand d b,
              (((k + 5 : ℕ) : ℝ) * (N : ℝ) / ((d : ℝ) * (b : ℝ) * (N : ℝ) ^ η)) * ((1 : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum hp_step
        _ = (((k + 5 : ℕ) : ℝ) * (N : ℝ) / ((d : ℝ) * (b : ℝ) * (N : ℝ) ^ η)) *
              ∑ p ∈ innerBand d b, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (((k + 5 : ℕ) : ℝ) * (N : ℝ) / ((d : ℝ) * (b : ℝ) * (N : ℝ) ^ η)) *
              (1 + Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = (((k + 5 : ℕ) : ℝ) * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η)) *
              (1 + Real.log (N : ℝ)) * ((1 : ℝ) / (b : ℝ)) := by ring
    have hinner_d : (∑ b ∈ B d, ∑ p ∈ innerBand d b,
          ∑ ℓ ∈ (d * b).primeFactors, (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (ℓ : ℝ))) ≤
        (((k + 5 : ℕ) : ℝ) * (N : ℝ) / (N : ℝ) ^ η) * (1 + Real.log (N : ℝ)) ^ 6 / (d : ℝ) := by
      calc _ ≤ ∑ b ∈ B d, (((k + 5 : ℕ) : ℝ) * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η)) *
              (1 + Real.log (N : ℝ)) * ((1 : ℝ) / (b : ℝ)) := Finset.sum_le_sum hb_step
        _ = (((k + 5 : ℕ) : ℝ) * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η)) *
              (1 + Real.log (N : ℝ)) * ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (((k + 5 : ℕ) : ℝ) * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η)) *
              (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 5 :=
            mul_le_mul_of_nonneg_left hBrecip (by positivity)
        _ = (((k + 5 : ℕ) : ℝ) * (N : ℝ) / (N : ℝ) ^ η) * (1 + Real.log (N : ℝ)) ^ 6 / (d : ℝ) := by
            ring
    calc sigmaWeight N spec.Vs d * _
        ≤ sigmaWeight N spec.Vs d *
            ((((k + 5 : ℕ) : ℝ) * (N : ℝ) / (N : ℝ) ^ η) * (1 + Real.log (N : ℝ)) ^ 6 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hinner_d (sigmaWeight_nonneg N spec.Vs d)
      _ = (((k + 5 : ℕ) : ℝ) * (N : ℝ) / (N : ℝ) ^ η) * (1 + Real.log (N : ℝ)) ^ 6 *
            (sigmaWeight N spec.Vs d / (d : ℝ)) := by ring

/-- Unified master leading-factor switching bridge lemma reducing any switched term (`Ω₃` or `Γ₉..Γ₂₁`)
to a per-`d` `roughCount` mass bound. -/
theorem switched_prefix_sum_upper (k : ℕ) {b_hi M_const ε : ℝ}
    (hb_lo : (1 / 5 : ℝ) ≤ b_hi) (hb_hi : b_hi ≤ 10 / 21)
    (hM_nn : 0 ≤ M_const) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → ∀ spec : FactorSpec k N,
      let P_max := Pmax N spec.Vs b_hi
      ∀ (B : ℕ → Finset ℕ) (loCut : ℕ → ℕ → ℕ) (innerBand : ℕ → ℕ → Finset ℕ),
        (∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
          ∀ b ∈ B d,
            1 ≤ b ∧
            b.primeFactors.Nonempty ∧
            b.primeFactors.card ≤ 5 ∧
            (∀ ℓ ∈ b.primeFactors, (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) ≤ (ℓ : ℝ)) ∧
            maxPrimeFac b ≤ loCut d b ∧
            (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) ≤ (loCut d b : ℝ) ∧
            (loCut d b : ℝ) ≤ P_max ∧
            (∀ p ∈ innerBand d b, p.Prime ∧ loCut d b < p ∧ (p : ℝ) < P_max)) →
        (∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
          ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 5) →
        (∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
          ∑ b ∈ B d,
            ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
              roughCount ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))) (maxPrimeFac b : ℝ) ≤
            M_const * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d)))) →
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ b ∈ B d, ∑ p ∈ innerBand d b,
            siftCount N (d * b * p) (maxPrimeFac b : ℝ) ≤
        (2 * M_const + ε) * Theta N spec.Vs := by
  set η : ℝ := δ₀ ^ (1 + k) / 10
  have hη : 0 < η := div_pos (pow_pos δ₀_pos _) (by norm_num)
  have hη_small : η ≤ 1 / 8 := by
    dsimp [η]
    have hδ : δ₀ ^ (1 + k) ≤ 1 := pow_le_one₀ δ₀_pos.le (by unfold δ₀; norm_num)
    linarith
  set M_k : ℕ := ⌊1 / η⌋₊
  set C_b : ℝ := (k.factorial : ℝ) * ((2 : ℝ) ^ M_k) ^ 2
  have hCb : 0 < C_b := by
    have hkfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    dsimp [C_b]; positivity
  set δ_sw : ℝ := min 1 (ε / (6 * (M_const + 1)))
  have hδ_sw : 0 < δ_sw := lt_min zero_lt_one (by positivity)
  set A_err : ℝ := (5 * k + 3 : ℝ)
  have hA_err : 0 < A_err := by dsimp [A_err]; positivity
  obtain ⟨N_sw, hNsw4, hSw⟩ := master_switched_sieve_upper hη hη_small hCb hA_err hδ_sw
  obtain ⟨N_P, hNP4, hPrange⟩ := Pmax_range_asymp k
  obtain ⟨N_base, hNbase4, hBase⟩ := baseSum_le_Theta k (δ := δ_sw) hδ_sw
  obtain ⟨c_lo, hc_lo, N_th, hNth4, hTheta⟩ := Theta_ge_lower k
  obtain ⟨_, c_hi, _, hc_hi, N_sig, hNsig4, hSig⟩ := sigma_recip_bounds k
  set N_eta : ℕ := max 4 (Nat.ceil ((2 : ℝ) ^ (η⁻¹)))
  set N_err : ℕ := max 4 (Nat.ceil (Real.exp (3 / (c_lo * ε))))
  obtain ⟨N_bad, hNbad4, hBad_pow⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := c_lo * ε / (3 * (c_hi * ((k + 5 : ℕ) : ℝ) * (2 : ℝ) ^ 6 + 1)))
    (α := η) (by positivity) hη (5 * k + 8)
  set N₀ : ℕ := max (max (max N_sw N_P) (max N_base N_th))
    (max (max N_sig N_eta) (max N_err N_bad))
  have hN₀4 : 4 ≤ N₀ :=
    hNsw4.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨N₀, hN₀4, fun N hN hEven spec B loCut innerBand hProps hBrecip hMass => ?_⟩
  have hN_sw : N_sw ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_P : N_P ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_base : N_base ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_th : N_th ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_sig : N_sig ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_eta : N_eta ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_err : N_err ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_bad : N_bad ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have he : Real.exp 1 ≤ (N : ℝ) :=
      (le_trans (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4) (by exact_mod_cast hN4))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hNη_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ η := by
    have h1 : (2 : ℝ) ^ (η⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_eta)
    calc (2 : ℝ) = ((2 : ℝ) ^ (η⁻¹)) ^ η := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hη.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ η := Real.rpow_le_rpow (by positivity) h1 hη.le
  have hΔle2 : Δgrid N ≤ 2 := by
    unfold Δgrid
    have h1 : 1 / (Real.log (N : ℝ)) ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hlogN_ge1
    linarith
  set P_max := Pmax N spec.Vs b_hi
  obtain ⟨hP_lo2, hP_hi⟩ := hPrange N hN_P spec b_hi hb_lo hb_hi
  have hP_lo : (N : ℝ) ^ η ≤ P_max :=
    (Real.rpow_le_rpow_of_exponent_le hNgt1.le (by linarith : η ≤ 2 * η)).trans hP_lo2
  have hP_leN : P_max ≤ (N : ℝ) :=
    hP_hi.trans (by simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hNgt1.le (by norm_num : (1 / 4 : ℝ) ≤ 1))
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  have hd_pf_ge : ∀ d, sigmaWeight N spec.Vs d ≠ 0 →
      ∀ ℓ ∈ d.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ) := by
    intro d hd ℓ hℓ
    obtain ⟨_, _, _, _, _, hpf⟩ := sigmaWeight_support hN2 spec.Vs hVpos hd
    obtain ⟨V, hV, hVlo, _⟩ := hpf ℓ hℓ
    have hW_ge : (N : ℝ) ^ (10 * η) ≤ V := by
      have : (N : ℝ) ^ (10 * η) = Wlevel k N := by
        unfold Wlevel; dsimp only [η]; congr 1; ring
      rw [this]; exact spec.ge_W V hV
    have h2_le : 2 ≤ (N : ℝ) ^ (9 * η) := by
      have h1 : (N : ℝ) ^ η ≤ (N : ℝ) ^ (9 * η) :=
        Real.rpow_le_rpow_of_exponent_le hNgt1.le (by linarith)
      linarith
    have hdiv_ge : (N : ℝ) ^ η ≤ (N : ℝ) ^ (10 * η) / Δgrid N := by
      rw [le_div_iff₀ (Δgrid_pos hN2)]
      calc (N : ℝ) ^ η * Δgrid N ≤ (N : ℝ) ^ η * 2 :=
            mul_le_mul_of_nonneg_left hΔle2 (Real.rpow_nonneg hNpos.le _)
        _ ≤ (N : ℝ) ^ η * (N : ℝ) ^ (9 * η) :=
            mul_le_mul_of_nonneg_left h2_le (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) ^ (10 * η) := by rw [← Real.rpow_add hNpos]; congr 1; ring
    exact hdiv_ge.trans ((div_le_div_of_nonneg_right hW_ge (Δgrid_pos hN2).le).trans hVlo)
  obtain ⟨hW_supp, hW_sum⟩ := prefixWeight_supp_and_sum (P_max := P_max) hN2 hη spec B loCut
    hVpos hd_pf_ge fun d hdI hsig b hbB => by
      obtain ⟨hb1, hbNE, _, hb_pf, _, hlo_ge, hlo_le, _⟩ := hProps d hdI hsig b hbB
      exact ⟨hb1, hbNE, hb_pf, hlo_ge, hlo_le⟩
  have hclean_le_sw := clean_sum_le_switchedCount (η := η) (P_max := P_max) hN2 hη hP_leN
    spec B loCut innerBand hVpos fun d hdI hsig b hbB => by
      obtain ⟨hb1, _, _, _, _, hlo_ge, hlo_le, hinnerP⟩ := hProps d hdI hsig b hbB
      have hloI : loCut d b ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
        ⟨by exact_mod_cast (by linarith : (1 : ℝ) ≤ (loCut d b : ℝ)),
         by exact_mod_cast (hlo_le.trans hP_leN)⟩
      exact ⟨hb1, hlo_ge, hloI, hinnerP⟩
  have hmass_le := switchedMass_le_per_d (η := η) (P_max := P_max) (M_const := M_const) hN2 spec B loCut
    hVpos (fun d hdI hsig b hbB => (hProps d hdI hsig b hbB).1) hMass
  have hbad_raw := bad_sum_le_raw (η := η) (P_max := P_max) hN2 hP_leN spec B innerBand hVpos hd_pf_ge
    fun d hdI hsig => ⟨fun b hbB => by
      obtain ⟨hb1, _, hb_card, hb_pf, _, _, _, hinnerP⟩ := hProps d hdI hsig b hbB
      exact ⟨hb1, hb_card, hb_pf, fun p hp => ⟨(hinnerP p hp).1, (hinnerP p hp).2.2⟩⟩,
      hBrecip d hdI hsig⟩
  have hbad_le :
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ b ∈ B d, ∑ p ∈ innerBand d b,
          ∑ ℓ ∈ (d * b).primeFactors, (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (ℓ : ℝ))) ≤
      (ε / 3) * Theta N spec.Vs := by
    have hsig_hi := (hSig N hN_sig spec).2
    have h1log : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
    have hpow6 : (1 + Real.log (N : ℝ)) ^ 6 ≤ (2 : ℝ) ^ 6 * (Real.log (N : ℝ)) ^ 6 :=
      (pow_le_pow_left₀ (by linarith) h1log 6).trans_eq (mul_pow 2 _ 6)
    have hbd := hBad_pow N hN_bad
    have hth := hTheta N hN_th spec
    set Cbad := c_hi * ((k + 5 : ℕ) : ℝ) * (2 : ℝ) ^ 6
    have hCbad_nn : 0 ≤ Cbad := by dsimp [Cbad]; positivity
    have hdiv_le : Cbad * (Real.log (N : ℝ)) ^ 6 / (N : ℝ) ^ η ≤
        (ε / 3) * (c_lo / (Real.log (N : ℝ)) ^ (5 * k + 2)) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hNpos η)]
      have hmul : Cbad * (Real.log (N : ℝ)) ^ (5 * k + 8) ≤ (ε / 3) * c_lo * (N : ℝ) ^ η := by
        have h2' := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ 3 * (Cbad + 1))
        have hcan : 3 * (Cbad + 1) * (c_lo * ε / (3 * (Cbad + 1)) * (N : ℝ) ^ η) =
            c_lo * ε * (N : ℝ) ^ η := by
          field_simp [show Cbad + 1 ≠ 0 by linarith]
        rw [hcan] at h2'
        have h3' : 3 * Cbad * (Real.log (N : ℝ)) ^ (5 * k + 8) ≤ 3 * (Cbad + 1) * (Real.log (N : ℝ)) ^ (5 * k + 8) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hpow_eq : (Real.log (N : ℝ)) ^ (5 * k + 8) =
          (Real.log (N : ℝ)) ^ 6 * (Real.log (N : ℝ)) ^ (5 * k + 2) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_eq] at hmul
      have hpos2 : 0 < (Real.log (N : ℝ)) ^ (5 * k + 2) := by positivity
      have hdiv := div_le_div_of_nonneg_right hmul hpos2.le
      refine le_trans ?_ (hdiv.trans_eq (by ring))
      rw [mul_div_assoc, mul_div_cancel_right₀ _ hpos2.ne']
    calc _ ≤ (((k + 5 : ℕ) : ℝ) * (N : ℝ) / (N : ℝ) ^ η) * (1 + Real.log (N : ℝ)) ^ 6 * c_hi :=
          hbad_raw.trans (mul_le_mul_of_nonneg_left hsig_hi (by positivity))
      _ ≤ (((k + 5 : ℕ) : ℝ) * (N : ℝ) / (N : ℝ) ^ η) * ((2 : ℝ) ^ 6 * (Real.log (N : ℝ)) ^ 6) * c_hi :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow6 (by positivity)) hc_hi.le
      _ = (Cbad * (Real.log (N : ℝ)) ^ 6 / (N : ℝ) ^ η) * (N : ℝ) := by dsimp [Cbad]; ring
      _ ≤ ((ε / 3) * (c_lo / (Real.log (N : ℝ)) ^ (5 * k + 2))) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv_le hNpos.le
      _ = (ε / 3) * (c_lo * (N : ℝ) / (Real.log (N : ℝ)) ^ (5 * k + 2)) := by ring
      _ ≤ (ε / 3) * Theta N spec.Vs := mul_le_mul_of_nonneg_left hth (by positivity)
  have hpt_sum :
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ b ∈ B d, ∑ p ∈ innerBand d b,
          siftCount N (d * b * p) (maxPrimeFac b : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ b ∈ B d, ∑ p ∈ innerBand d b,
          (((Finset.Icc 1 N).filter (fun n : ℕ =>
            (∀ ℓ ∈ n.primeFactors, (maxPrimeFac b : ℝ) ≤ (ℓ : ℝ)) ∧
            d * b * n * p < N ∧ (N - d * b * n * p).Prime)).card : ℝ)) +
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ b ∈ B d, ∑ p ∈ innerBand d b,
          ∑ ℓ ∈ (d * b).primeFactors, (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ) * (ℓ : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d hdI => ?_
    by_cases hsig : sigmaWeight N spec.Vs d = 0
    · simp [hsig]
    · rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hbB => ?_)
        (sigmaWeight_nonneg N spec.Vs d)
      rw [← Finset.sum_add_distrib]
      obtain ⟨hb1, _, _, _, hsup_le, _, _, hinnerP⟩ := hProps d hdI hsig b hbB
      obtain ⟨hd1, _, _, _, _, _⟩ := sigmaWeight_support hN2 spec.Vs hVpos hsig
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hpP, hlo_lt, _⟩ := hinnerP p hp
      exact siftCount_split_clean_nonclean hN4 hEven hd1 hb1 hpP (lt_of_le_of_lt hsup_le hlo_lt)
  have hsw_ub := hSw N hN_sw hEven P_max (prefixWeight N η spec.Vs B loCut) hP_lo hP_hi
    (prefixWeight_nonneg N η spec.Vs B loCut) hW_supp hW_sum
  have hbase_ub := hBase N hN_base spec
  have hmain_ub :
      (8 + δ_sw) * ChenCore.singularFactor N 1 *
        switchedMass N P_max (prefixWeight N η spec.Vs B loCut) / Real.log (N : ℝ) ≤
      (2 * M_const + ε / 3) * Theta N spec.Vs := by
    have h1 : (8 + δ_sw) * ChenCore.singularFactor N 1 *
          switchedMass N P_max (prefixWeight N η spec.Vs B loCut) / Real.log (N : ℝ) ≤
        ((8 + δ_sw) / 8) * M_const *
          (8 * ChenCore.singularFactor N 1 * ((N : ℝ) / Real.log (N : ℝ)) *
            ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d / ((d : ℝ) * Real.log (dBar N d))) := by
      have hfac := mul_le_mul_of_nonneg_left hmass_le
        (mul_nonneg (by linarith : 0 ≤ 8 + δ_sw) (ChenCore.singularFactor_pos N 1).le)
      have hdiv := div_le_div_of_nonneg_right hfac hlogN_pos.le
      refine hdiv.trans_eq ?_; ring
    have h2 : ((8 + δ_sw) / 8) * M_const * ((2 + δ_sw) * Theta N spec.Vs) ≤
        (2 * M_const + ε / 3) * Theta N spec.Vs := by
      have hTh_nn : 0 ≤ Theta N spec.Vs := le_trans (by positivity) (hTheta N hN_th spec)
      have hcoef : ((8 + δ_sw) / 8) * M_const * (2 + δ_sw) ≤ 2 * M_const + ε / 3 := by
        have hδ1 : δ_sw ≤ 1 := min_le_left _ _
        have hδ2 : δ_sw ≤ ε / (6 * (M_const + 1)) := min_le_right _ _
        have hmul : δ_sw * (6 * (M_const + 1)) ≤ ε := by
          have := mul_le_mul_of_nonneg_right hδ2 (by positivity : 0 ≤ 6 * (M_const + 1))
          rwa [div_mul_cancel₀ _ (by positivity)] at this
        have hexp : ((8 + δ_sw) / 8) * M_const * (2 + δ_sw) - 2 * M_const =
            δ_sw * M_const * (10 + δ_sw) / 8 := by ring
        nlinarith [hδ_sw, hδ1, hM_nn]
      calc ((8 + δ_sw) / 8) * M_const * ((2 + δ_sw) * Theta N spec.Vs)
          = (((8 + δ_sw) / 8) * M_const * (2 + δ_sw)) * Theta N spec.Vs := by ring
        _ ≤ (2 * M_const + ε / 3) * Theta N spec.Vs := mul_le_mul_of_nonneg_right hcoef hTh_nn
    exact h1.trans ((mul_le_mul_of_nonneg_left hbase_ub (by positivity)).trans h2)
  have herr_ub : (N : ℝ) / (Real.log (N : ℝ)) ^ A_err ≤ (ε / 3) * Theta N spec.Vs := by
    have hlogN_ge : 3 / (c_lo * ε) ≤ Real.log (N : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_err)))
    have hth := hTheta N hN_th spec
    have hpow : (Real.log (N : ℝ)) ^ A_err =
        (Real.log (N : ℝ)) ^ (5 * k + 2) * Real.log (N : ℝ) := by
      dsimp only [A_err]
      rw [show (5 * k + 3 : ℝ) = (((5 * k + 2) + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_succ]
    rw [hpow]
    have hinv : 1 / Real.log (N : ℝ) ≤ (ε / 3) * c_lo := by
      rw [div_le_iff₀ hlogN_pos]
      have h1 := mul_le_mul_of_nonneg_left hlogN_ge (by positivity : 0 ≤ c_lo * ε)
      rw [mul_div_cancel₀ _ (by positivity)] at h1
      linarith
    calc (N : ℝ) / ((Real.log (N : ℝ)) ^ (5 * k + 2) * Real.log (N : ℝ))
        = (1 / Real.log (N : ℝ)) * ((N : ℝ) / (Real.log (N : ℝ)) ^ (5 * k + 2)) := by ring
      _ ≤ ((ε / 3) * c_lo) * ((N : ℝ) / (Real.log (N : ℝ)) ^ (5 * k + 2)) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (ε / 3) * (c_lo * (N : ℝ) / (Real.log (N : ℝ)) ^ (5 * k + 2)) := by ring
      _ ≤ (ε / 3) * Theta N spec.Vs := mul_le_mul_of_nonneg_left hth (by positivity)
  linarith

end Chen1978
