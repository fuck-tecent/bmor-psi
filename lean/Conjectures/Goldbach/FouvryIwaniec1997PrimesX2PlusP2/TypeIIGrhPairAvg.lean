import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhPairMap
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhSingle
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianSiegelWalfisz

open scoped BigOperators Classical
open Finset Filter Topology GaussianChen ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-! ### Part 1: Divisor Expansion of `pairSingSeries Δ * pairV2 z_sieve Δ` and Elementary Lattice Bound -/

/-- Local positive weight `g_p` at an odd prime `p` for the exact divisor expansion of `C(Δ) * V_2(Δ)`. -/
def pairLocalG (z_sieve p : ℕ) : ℝ :=
  if p < z_sieve ∧ p % 4 = 1 then 1 / ((p : ℝ) - 3) else 1 / ((p : ℝ) - 1)

/-- Multiplicative positive weight `g(d) = ∏_{p ∣ d} g_p` for odd squarefree `d`. -/
def pairDivG (z_sieve d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, pairLocalG z_sieve p

/-- The `V_2(Δ)` sieve product over split primes `p < z_sieve, p ≡ 1 (mod 4)`. -/
def pairV2 (z_sieve Δ : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range z_sieve).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
    if p ∣ Δ then 1 - 2 / (p : ℝ) else 1 - 2 / ((p : ℝ) - 1)

lemma pairLocalG_nonneg (z_sieve p : ℕ) (hp : Nat.Prime p) (hp_odd : p % 2 = 1) :
    0 ≤ pairLocalG z_sieve p := by
  unfold pairLocalG
  split_ifs with h
  · have h5 : 5 ≤ p := by have := hp.two_le; omega
    have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h5
    exact div_nonneg (by norm_num) (by linarith)
  · have h3 : 3 ≤ p := by have := hp.two_le; omega
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
    exact div_nonneg (by norm_num) (by linarith)

lemma pairDivG_nonneg (z_sieve d : ℕ) (hd_odd : d % 2 = 1) : 0 ≤ pairDivG z_sieve d := by
  unfold pairDivG
  refine Finset.prod_nonneg fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp_odd : p % 2 = 1 := by
    rcases hpr.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  exact pairLocalG_nonneg z_sieve p hpr hp_odd

/-- Exact divisor identity: `pairSingSeries Δ * pairV2 z_sieve Δ = pairV2 z_sieve 1 * ∑_{d ∣ Δ, odd sf} g(d)`. -/
lemma pairSingSeries_mul_pairV2_eq_sum (z_sieve Δ : ℕ) (hΔ : 1 ≤ Δ) :
    pairSingSeries Δ * pairV2 z_sieve Δ =
      pairV2 z_sieve 1 *
        ∑ d ∈ Δ.divisors.filter (fun d => Squarefree d ∧ d % 2 = 1), pairDivG z_sieve d := by
  set P_Δ := Δ.primeFactors.filter (fun p => p % 2 = 1)
  set P_z := (Finset.range z_sieve).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  -- Step 1: ∑_{d ∣ Δ, odd sf} pairDivG z_sieve d = ∏_{p ∈ P_Δ} (1 + pairLocalG z_sieve p)
  have hsum_eq_prod : ∑ d ∈ Δ.divisors.filter (fun d => Squarefree d ∧ d % 2 = 1), pairDivG z_sieve d =
      ∏ p ∈ P_Δ, (1 + pairLocalG z_sieve p) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
    · intro d hd
      rcases Finset.mem_filter.1 hd with ⟨hdDiv, _, hdOdd⟩
      rcases Nat.mem_divisors.1 hdDiv with ⟨hdΔ, _⟩
      rw [Finset.mem_powerset]; intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hpr, hpd.trans hdΔ, by omega⟩, ?_⟩
      rcases hpr.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    · intro d1 hd1 d2 hd2 heq
      have hsf1 := (Finset.mem_filter.1 hd1).2.1
      have hsf2 := (Finset.mem_filter.1 hd2).2.1
      rw [← Nat.prod_primeFactors_of_squarefree hsf1, ← Nat.prod_primeFactors_of_squarefree hsf2, heq]
    · intro s hs
      have hsub := Finset.mem_powerset.1 hs
      set d := ∏ p ∈ s, p
      have hpr_s : ∀ p ∈ s, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 (hsub hp)).1
      have hodd_s : ∀ p ∈ s, p % 2 = 1 := fun p hp => (Finset.mem_filter.1 (hsub hp)).2
      have hprime_dvd_prod : ∀ (t : Finset ℕ) (q : ℕ), Nat.Prime q → q ∣ ∏ r ∈ t, r → ∃ r ∈ t, q ∣ r := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro q hq h; simp at h; exact absurd h hq.ne_one
        | @insert a t ha ih =>
          intro q hq h
          rw [Finset.prod_insert ha] at h
          rcases hq.dvd_mul.1 h with hqa | hqt
          · exact ⟨a, Finset.mem_insert_self a t, hqa⟩
          · obtain ⟨r, hrt, hqr⟩ := ih q hq hqt
            exact ⟨r, Finset.mem_insert_of_mem hrt, hqr⟩
      have hsf : Squarefree d := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        have hpd : p ∣ d := dvd_trans (dvd_mul_right p p) hp2
        have hp_mem : p ∈ s := by
          obtain ⟨q, hqs, hpq⟩ := hprime_dvd_prod s p hp hpd
          have hq := hpr_s q hqs
          have : p = q := ((Nat.dvd_prime hq).1 hpq).resolve_left hp.ne_one
          rwa [this]
        have hsplit : d = p * ∏ q ∈ s.erase p, q := (Finset.mul_prod_erase s id hp_mem).symm
        rw [hsplit] at hp2
        have hp_rest : p ∣ ∏ q ∈ s.erase p, q := (mul_dvd_mul_iff_left hp.ne_zero).1 hp2
        obtain ⟨q, hqe, hpq⟩ := hprime_dvd_prod (s.erase p) p hp hp_rest
        have hq := hpr_s q (Finset.mem_of_mem_erase hqe)
        have hne := (Finset.mem_erase.1 hqe).1
        have : p = q := ((Nat.dvd_prime hq).1 hpq).resolve_left hp.ne_one
        exact hne this.symm
      have hd_odd : d % 2 = 1 := by
        dsimp only [d]
        have hcop : Nat.Coprime 2 (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_two_right.2 (Nat.odd_iff.2 (hodd_s p hp))).symm
        exact Nat.odd_iff.1 (Nat.coprime_two_right.1 hcop.symm)
      have hd_dvd : d ∣ Δ := by
        have h1 : ∀ t : Finset ℕ, t ⊆ P_Δ → (∏ p ∈ t, p) ∣ Δ := by
          intro t; induction t using Finset.induction_on with
          | empty => intro _; simp
          | @insert a t ha ih =>
            intro ht
            rw [Finset.prod_insert ha]
            have ha_mem := ht (Finset.mem_insert_self a t)
            have ha_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 ha_mem).1
            have ha_dvd := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.1 ha_mem).1
            have ht_dvd := ih (fun x hx => ht (Finset.mem_insert_of_mem hx))
            have hcop : Nat.Coprime a (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp => by
              have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 (ht (Finset.mem_insert_of_mem hp))).1
              exact (Nat.coprime_primes ha_pr hp_pr).2 (fun h => ha (h ▸ hp))
            exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd
        exact h1 s hsub
      have hd_pf : d.primeFactors = s := by
        ext p; simp only [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hpd, _⟩
          obtain ⟨q, hqs, hpq⟩ := hprime_dvd_prod s p hp hpd
          have : p = q := ((Nat.dvd_prime (hpr_s q hqs)).1 hpq).resolve_left hp.ne_one
          rwa [this]
        · intro hp; exact ⟨hpr_s p hp, Finset.dvd_prod_of_mem id hp, by omega⟩
      exact ⟨d, Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hd_dvd, by omega⟩, hsf, hd_odd⟩, hd_pf⟩
    · intro d _; rfl
  -- Step 2: Match products over P_z and P_Δ!
  rw [hsum_eq_prod]
  have hP1 : pairV2 z_sieve 1 = ∏ p ∈ P_z, (1 - 2 / ((p : ℝ) - 1)) := by
    unfold pairV2
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.1 hp).2.1
    rw [if_neg (fun h => hpr.not_dvd_one h)]
  rw [hP1]
  -- Split P_Δ into (P_Δ ∩ P_z) and (P_Δ \ P_z), and P_z into (P_z ∩ P_Δ) and (P_z \ P_Δ)!
  have h1 : ∏ p ∈ P_Δ, (1 + pairLocalG z_sieve p) =
      (∏ p ∈ P_Δ ∩ P_z, (1 + 1 / ((p : ℝ) - 3))) * (∏ p ∈ P_Δ \ P_z, ((p : ℝ) / ((p : ℝ) - 1))) := by
    rw [← Finset.prod_inter_mul_prod_diff P_Δ P_z]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      rcases Finset.mem_inter.1 hp with ⟨_, hpz⟩
      rcases Finset.mem_filter.1 hpz with ⟨hplt, _, hp4⟩
      simp [pairLocalG, Finset.mem_range.1 hplt, hp4]
    · refine Finset.prod_congr rfl fun p hp => ?_
      rcases Finset.mem_sdiff.1 hp with ⟨hpΔ, hnpz⟩
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hpΔ).1
      have hp_odd := (Finset.mem_filter.1 hpΔ).2
      have hnot : ¬ (p < z_sieve ∧ p % 4 = 1) := fun ⟨hlt, h4⟩ =>
        hnpz (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hpr, h4⟩)
      simp only [pairLocalG, if_neg hnot]
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
      field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
  have h2 : (∏ p ∈ P_z, (1 - 2 / ((p : ℝ) - 1))) =
      (∏ p ∈ P_Δ ∩ P_z, (1 - 2 / ((p : ℝ) - 1))) * (∏ p ∈ P_z \ P_Δ, (1 - 2 / ((p : ℝ) - 1))) := by
    rw [Finset.inter_comm, Finset.prod_inter_mul_prod_diff P_z P_Δ]
  have h3 : pairSingSeries Δ =
      (∏ p ∈ P_Δ ∩ P_z, ((p : ℝ) / ((p : ℝ) - 1))) * (∏ p ∈ P_Δ \ P_z, ((p : ℝ) / ((p : ℝ) - 1))) := by
    unfold pairSingSeries; exact (Finset.prod_inter_mul_prod_diff P_Δ P_z _).symm
  have h4 : pairV2 z_sieve Δ =
      (∏ p ∈ P_Δ ∩ P_z, (1 - 2 / (p : ℝ))) * (∏ p ∈ P_z \ P_Δ, (1 - 2 / ((p : ℝ) - 1))) := by
    unfold pairV2
    rw [← Finset.prod_inter_mul_prod_diff P_z P_Δ, Finset.inter_comm]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hdvd := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.1 (Finset.mem_inter.1 hp).1).1
      rw [if_pos hdvd]
    · refine Finset.prod_congr rfl fun p hp => ?_
      rcases Finset.mem_sdiff.1 hp with ⟨hpz, hnpΔ⟩
      rcases Finset.mem_filter.1 hpz with ⟨_, hpr, hp4⟩
      have hndvd : ¬ p ∣ Δ := fun h => hnpΔ (Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hpr, h, by omega⟩, by omega⟩)
      rw [if_neg hndvd]
  rw [h1, h2, h3, h4]
  have hmatch : (∏ p ∈ P_Δ ∩ P_z, ((p : ℝ) / ((p : ℝ) - 1))) * (∏ p ∈ P_Δ ∩ P_z, (1 - 2 / (p : ℝ))) =
      (∏ p ∈ P_Δ ∩ P_z, (1 - 2 / ((p : ℝ) - 1))) * (∏ p ∈ P_Δ ∩ P_z, (1 + 1 / ((p : ℝ) - 3))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpz := (Finset.mem_inter.1 hp).2
    rcases Finset.mem_filter.1 hpz with ⟨_, hpr, hp4⟩
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 5 ≤ p by have := hpr.two_le; omega)
    field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith), (show (p : ℝ) - 3 ≠ 0 by linarith)]
    ring
  calc ((∏ p ∈ P_Δ ∩ P_z, (p : ℝ) / ((p : ℝ) - 1)) * ∏ p ∈ P_Δ \ P_z, (p : ℝ) / ((p : ℝ) - 1)) *
        ((∏ p ∈ P_Δ ∩ P_z, (1 - 2 / (p : ℝ))) * ∏ p ∈ P_z \ P_Δ, (1 - 2 / ((p : ℝ) - 1)))
      = ((∏ p ∈ P_Δ ∩ P_z, (p : ℝ) / ((p : ℝ) - 1)) * ∏ p ∈ P_Δ ∩ P_z, (1 - 2 / (p : ℝ))) *
        ((∏ p ∈ P_Δ \ P_z, (p : ℝ) / ((p : ℝ) - 1)) * ∏ p ∈ P_z \ P_Δ, (1 - 2 / ((p : ℝ) - 1))) := by ring
    _ = ((∏ p ∈ P_Δ ∩ P_z, (1 - 2 / ((p : ℝ) - 1))) * ∏ p ∈ P_Δ ∩ P_z, (1 + 1 / ((p : ℝ) - 3))) *
        ((∏ p ∈ P_Δ \ P_z, (p : ℝ) / ((p : ℝ) - 1)) * ∏ p ∈ P_z \ P_Δ, (1 - 2 / ((p : ℝ) - 1))) := by rw [hmatch]
    _ = _ := by ring

/-- Uniform divisor bound `pairDivG z_sieve d ≤ 2 * τ(d) / d` for every odd squarefree `d ≥ 1`. -/
lemma pairDivG_le_two_divisors (z_sieve d : ℕ) (hd : 1 ≤ d) (hsf : Squarefree d) (hd_odd : d % 2 = 1) :
    pairDivG z_sieve d ≤ 2 * ((Nat.divisors d).card : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [le_div_iff₀ hd_pos]
  have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast (Nat.prod_primeFactors_of_squarefree hsf).symm
  have hdiv_ge : (2 : ℝ) ^ d.primeFactors.card ≤ ((Nat.divisors d).card : ℝ) := by
    rw [Nat.card_divisors (by omega)]
    have h2 : (2 : ℕ) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by simp
    have hle : ∏ _p ∈ d.primeFactors, 2 ≤ ∏ p ∈ d.primeFactors, (d.factorization p + 1) :=
      Finset.prod_le_prod' fun p hp => by
        have h1 := ((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by omega)).1
          (Nat.dvd_of_mem_primeFactors hp)
        omega
    exact_mod_cast (h2 ▸ hle)
  rw [pairDivG, hd_prod, ← Finset.prod_mul_distrib]
  have hfactor : ∀ p ∈ d.primeFactors, p ≠ 5 → pairLocalG z_sieve p * (p : ℝ) ≤ 2 := by
    intro p hp hp5
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp_odd : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with rfl | h
      · exact absurd (Nat.dvd_iff_mod_eq_zero.1 hpd) (by omega)
      · exact h
    unfold pairLocalG
    split_ifs with h
    · have hp7 : 7 ≤ p := by have := hpr.two_le; omega
      have : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
      rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
    · have hp3 : 3 ≤ p := by have := hpr.two_le; omega
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
  have hterm_nn : ∀ p ∈ d.primeFactors, 0 ≤ pairLocalG z_sieve p * (p : ℝ) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp_odd : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with rfl | h
      · exact absurd (Nat.dvd_iff_mod_eq_zero.1 hpd) (by omega)
      · exact h
    exact mul_nonneg (pairLocalG_nonneg z_sieve p hpr hp_odd) (by positivity)
  have hprod_le_real : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))
  by_cases h5 : 5 ∈ d.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h5]
    have h5_bd : pairLocalG z_sieve 5 * ((5 : ℕ) : ℝ) ≤ 4 := by
      unfold pairLocalG; split_ifs <;> norm_num
    have hrest : ∏ p ∈ d.primeFactors.erase 5, pairLocalG z_sieve p * (p : ℝ) ≤
        ∏ _p ∈ d.primeFactors.erase 5, (2 : ℝ) :=
      hprod_le_real _ _ _ (fun p hp => hterm_nn p (Finset.mem_of_mem_erase hp))
        (fun p hp => hfactor p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.1 hp).1)
    have hprod2 : 4 * (∏ _p ∈ d.primeFactors.erase 5, (2 : ℝ)) = 2 * (2 : ℝ) ^ d.primeFactors.card := by
      rw [Finset.prod_const, Finset.card_erase_of_mem h5]
      have hpos : 1 ≤ d.primeFactors.card := Finset.card_pos.2 ⟨5, h5⟩
      have hpow : (2 : ℝ) ^ d.primeFactors.card = 2 * (2 : ℝ) ^ (d.primeFactors.card - 1) := by
        conv_lhs => rw [show d.primeFactors.card = (d.primeFactors.card - 1) + 1 by omega, pow_succ]
        ring
      linarith
    calc pairLocalG z_sieve 5 * ((5 : ℕ) : ℝ) * ∏ p ∈ d.primeFactors.erase 5, pairLocalG z_sieve p * (p : ℝ)
        ≤ 4 * ∏ _p ∈ d.primeFactors.erase 5, (2 : ℝ) :=
          mul_le_mul h5_bd hrest (Finset.prod_nonneg fun p hp => hterm_nn p (Finset.mem_of_mem_erase hp)) (by norm_num)
      _ = 2 * (2 : ℝ) ^ d.primeFactors.card := hprod2
      _ ≤ 2 * ((Nat.divisors d).card : ℝ) := by linarith
  · have hrest : ∏ p ∈ d.primeFactors, pairLocalG z_sieve p * (p : ℝ) ≤
        ∏ _p ∈ d.primeFactors, (2 : ℝ) :=
      hprod_le_real _ _ _ hterm_nn (fun p hp => hfactor p hp (fun h => h5 (h ▸ hp)))
    rw [Finset.prod_const] at hrest
    linarith [hrest, hdiv_ge, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d.primeFactors.card]

/-- Elementary lattice bound for `#{z2 ∈ gBall R : d ∣ z1.re * z2.im - z1.im * z2.re}`:
at most `4 * R / d + 12 * √R + 9` whenever `Nat.Prime (gnorm z1)` and `d ≥ 1`. -/
lemma card_gBall_dvd_det_le (z1 : GaussianInt) (hz1 : Nat.Prime (gnorm z1))
    (R d : ℕ) (hd : 1 ≤ d) :
    (((gBall R).filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) ≤
      4 * (R : ℝ) / (d : ℝ) + 12 * Real.sqrt (R : ℝ) + 9 := by
  have hcop_uv : Nat.Coprime z1.re.natAbs z1.im.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g0 := Nat.gcd z1.re.natAbs z1.im.natAbs
    have hg1 : g0 ∣ z1.re.natAbs := Nat.gcd_dvd_left _ _
    have hg2 : g0 ∣ z1.im.natAbs := Nat.gcd_dvd_right _ _
    have hgn : z1.re.natAbs ^ 2 + z1.im.natAbs ^ 2 = gnorm z1 := by
      have : (z1.re.natAbs : ℤ) ^ 2 + (z1.im.natAbs : ℤ) ^ 2 = (gnorm z1 : ℤ) := by
        rw [Int.natAbs_sq, Int.natAbs_sq, gnorm_eq_int]
      exact_mod_cast this
    have hgsq : g0 ^ 2 ∣ gnorm z1 := by
      rw [← hgn]; exact dvd_add (pow_dvd_pow_of_dvd hg1 2) (pow_dvd_pow_of_dvd hg2 2)
    by_contra hne
    have hg0_pos : 0 < g0 := Nat.pos_of_ne_zero fun h => by
      rw [h, zero_pow (by norm_num), zero_dvd_iff] at hgsq; exact hz1.ne_zero hgsq
    rcases (Nat.dvd_prime hz1).1 (dvd_trans (dvd_pow_self g0 (by norm_num)) hgsq) with h1 | h2
    · exact hne h1
    · have hle := Nat.le_of_dvd hz1.pos hgsq; rw [h2] at hle; nlinarith [hz1.two_le]
  set g := Nat.gcd z1.re.natAbs d
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right _ _
  have hg_dvd_u : g ∣ z1.re.natAbs := Nat.gcd_dvd_left _ _
  set d' := d / g
  have hgd' : g * d' = d := Nat.mul_div_cancel' hg_dvd_d
  have hd'_pos : 1 ≤ d' := by nlinarith
  have hcop_u'_d' : Nat.Coprime (z1.re.natAbs / g) d' := by
    have h := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right z1.re.natAbs (by omega : 0 < d))
    exact h
  have hcop_g_v : Nat.Coprime g z1.im.natAbs := Nat.Coprime.coprime_dvd_left hg_dvd_u hcop_uv
  set u1' : ℤ := z1.re / (g : ℤ)
  have hu1_eq : (g : ℤ) * u1' = z1.re := Int.mul_ediv_cancel' (Int.natCast_dvd.2 hg_dvd_u)
  have hu1'_cop : Nat.Coprime u1'.natAbs d' := by
    have hnat : u1'.natAbs = z1.re.natAbs / g := by
      have h1 : g * u1'.natAbs = z1.re.natAbs := by
        have := congrArg Int.natAbs hu1_eq
        simpa [Int.natAbs_mul] using this
      exact (Nat.eq_div_of_mul_eq_right (by omega) h1)
    rwa [hnat]
  have : NeZero d' := ⟨by omega⟩
  have hu1'_unit : IsUnit (u1' : ZMod d') := by
    have h1 : IsUnit (u1'.natAbs : ZMod d') := (ZMod.isUnit_iff_coprime u1'.natAbs d').2 hu1'_cop
    rcases Int.natAbs_eq u1' with h | h
    · rw [h, Int.cast_natCast]; exact h1
    · rw [h, Int.cast_neg, Int.cast_natCast]; exact h1.neg
  have hu1'_inv : (↑(hu1'_unit.unit⁻¹) : ZMod d') * (u1' : ZMod d') = 1 := by
    have h := congrArg (Units.val (α := ZMod d')) (inv_mul_cancel hu1'_unit.unit)
    simp only [Units.val_mul, Units.val_one, hu1'_unit.unit_spec] at h; exact h
  set sR : ℝ := Real.sqrt (R : ℝ)
  set I := Finset.Icc (-⌊sR⌋) ⌊sR⌋
  set S_u := I.filter (fun u2 : ℤ => u2 % (g : ℤ) = 0)
  let r_of : ℤ → ℤ := fun u2 => ((((z1.im : ZMod d') * ((u2 / (g : ℤ)) : ZMod d') * (↑(hu1'_unit.unit⁻¹) : ZMod d')).val) : ℤ)
  have hcard_le : ((gBall R).filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card ≤
      ∑ u2 ∈ S_u, (I.filter (fun v2 : ℤ => v2 % (d' : ℤ) = r_of u2 % (d' : ℤ))).card := by
    have hsub : ((gBall R).filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).image (fun z2 => (z2.re, z2.im)) ⊆
        S_u.biUnion (fun u2 => (I.filter (fun v2 : ℤ => v2 % (d' : ℤ) = r_of u2 % (d' : ℤ))).image (fun v2 => (u2, v2))) := by
      intro p hp
      rcases Finset.mem_image.1 hp with ⟨z2, hz2, rfl⟩
      rcases Finset.mem_filter.1 hz2 with ⟨hz2B, hdvd⟩
      have hgn : z2.re ^ 2 + z2.im ^ 2 ≤ (R : ℤ) := by
        rw [← gnorm_eq_int]; exact_mod_cast mem_gBall.1 hz2B
      have hmemI : ∀ k : ℤ, k ^ 2 ≤ (R : ℤ) → k ∈ I := fun k hk => by
        have hkR : |(k : ℝ)| ≤ sR := by
          rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt (by positivity)]
          exact_mod_cast hk
        have hab := abs_le.1 hkR
        exact Finset.mem_Icc.2 ⟨by have : -k ≤ ⌊sR⌋ := Int.le_floor.2 (by rw [Int.cast_neg]; linarith); omega,
          Int.le_floor.2 hab.2⟩
      have hu2I : z2.re ∈ I := hmemI z2.re (by nlinarith [sq_nonneg z2.im])
      have hv2I : z2.im ∈ I := hmemI z2.im (by nlinarith [sq_nonneg z2.re])
      have hg_u2 : (g : ℤ) ∣ z2.re := by
        have h1 : (g : ℤ) ∣ z1.re * z2.im - z1.im * z2.re := dvd_trans (by exact_mod_cast hg_dvd_d) hdvd
        have h2 : (g : ℤ) ∣ z1.re * z2.im := dvd_mul_of_dvd_left (Int.natCast_dvd.2 hg_dvd_u) _
        have h3 : (g : ℤ) ∣ z1.im * z2.re := by
          have := dvd_sub h2 h1; rwa [sub_sub_cancel] at this
        have h3n : g ∣ z1.im.natAbs * z2.re.natAbs := by
          have := Int.natCast_dvd.1 h3; rwa [Int.natAbs_mul] at this
        exact Int.natCast_dvd.2 (hcop_g_v.dvd_of_dvd_mul_left h3n)
      have hu2_S : z2.re ∈ S_u := Finset.mem_filter.2 ⟨hu2I, Int.emod_eq_zero_of_dvd hg_u2⟩
      have hd'_dvd : (d' : ℤ) ∣ u1' * z2.im - z1.im * (z2.re / (g : ℤ)) := by
        have h1 : (g : ℤ) * (d' : ℤ) ∣ (g : ℤ) * (u1' * z2.im - z1.im * (z2.re / (g : ℤ))) := by
          have hl : (g : ℤ) * (d' : ℤ) = (d : ℤ) := by exact_mod_cast hgd'
          have hr : (g : ℤ) * (u1' * z2.im - z1.im * (z2.re / (g : ℤ))) = z1.re * z2.im - z1.im * z2.re := by
            have hu2eq : (g : ℤ) * (z2.re / (g : ℤ)) = z2.re := Int.mul_ediv_cancel' hg_u2
            calc (g : ℤ) * (u1' * z2.im - z1.im * (z2.re / (g : ℤ)))
                = ((g : ℤ) * u1') * z2.im - z1.im * ((g : ℤ) * (z2.re / (g : ℤ))) := by ring
              _ = z1.re * z2.im - z1.im * z2.re := by rw [hu1_eq, hu2eq]
          rw [hl, hr]; exact hdvd
        exact (mul_dvd_mul_iff_left (by omega : (g : ℤ) ≠ 0)).1 h1
      have hv2_mod : z2.im % (d' : ℤ) = r_of z2.re % (d' : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; dsimp only [r_of]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd'_dvd
        push_cast at h0
        have heq : (u1' : ZMod d') * (z2.im : ZMod d') = (z1.im : ZMod d') * ((z2.re / (g : ℤ)) : ZMod d') :=
          sub_eq_zero.1 h0
        have hres : (z2.im : ZMod d') = (z1.im : ZMod d') * ((z2.re / (g : ℤ)) : ZMod d') * (↑(hu1'_unit.unit⁻¹) : ZMod d') := by
          calc (z2.im : ZMod d') = (↑(hu1'_unit.unit⁻¹) : ZMod d') * ((u1' : ZMod d') * (z2.im : ZMod d')) := by
                rw [← mul_assoc, hu1'_inv, one_mul]
            _ = (↑(hu1'_unit.unit⁻¹) : ZMod d') * ((z1.im : ZMod d') * ((z2.re / (g : ℤ)) : ZMod d')) := by rw [heq]
            _ = _ := by ring
        rw [hres, sub_self]
      exact Finset.mem_biUnion.2 ⟨z2.re, hu2_S, Finset.mem_image.2 ⟨z2.im, Finset.mem_filter.2 ⟨hv2I, hv2_mod⟩, rfl⟩⟩
    have hinj : Function.Injective (fun z2 : GaussianInt => (z2.re, z2.im)) :=
      fun a b h => by simp only [Prod.mk.injEq] at h; exact Zsqrtd.ext h.1 h.2
    rw [← Finset.card_image_of_injective _ hinj]
    calc _ ≤ (S_u.biUnion (fun u2 => (I.filter (fun v2 : ℤ => v2 % (d' : ℤ) = r_of u2 % (d' : ℤ))).image (fun v2 => (u2, v2)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u2 ∈ S_u, ((I.filter (fun v2 : ℤ => v2 % (d' : ℤ) = r_of u2 % (d' : ℤ))).image (fun v2 => (u2, v2))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ u2 ∈ S_u, (I.filter (fun v2 : ℤ => v2 % (d' : ℤ) = r_of u2 % (d' : ℤ))).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have hSu_bd : (S_u.card : ℝ) ≤ 2 * sR / (g : ℝ) + 3 := by
    have h := card_Icc_int_mod_approx sR (Real.sqrt_nonneg _) g hg_pos 0
    have hrew : S_u = I.filter (fun k : ℤ => k % (g : ℤ) = (0 : ℤ) % (g : ℤ)) := by simp [S_u]
    rw [hrew]; linarith [(abs_le.1 h).2]
  have hv_bd : ∀ u2 ∈ S_u, ((I.filter (fun v2 : ℤ => v2 % (d' : ℤ) = r_of u2 % (d' : ℤ))).card : ℝ) ≤
      2 * sR / (d' : ℝ) + 3 := fun u2 _ => by
    have h := card_Icc_int_mod_approx sR (Real.sqrt_nonneg _) d' hd'_pos (r_of u2)
    linarith [(abs_le.1 h).2]
  have hcardR : (((gBall R).filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) ≤
      (2 * sR / (g : ℝ) + 3) * (2 * sR / (d' : ℝ) + 3) := by
    calc (((gBall R).filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ)
        ≤ ∑ u2 ∈ S_u, ((I.filter (fun v2 : ℤ => v2 % (d' : ℤ) = r_of u2 % (d' : ℤ))).card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ ∑ _u2 ∈ S_u, (2 * sR / (d' : ℝ) + 3) := Finset.sum_le_sum hv_bd
      _ = (S_u.card : ℝ) * (2 * sR / (d' : ℝ) + 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * sR / (g : ℝ) + 3) * (2 * sR / (d' : ℝ) + 3) :=
          mul_le_mul_of_nonneg_right hSu_bd (by positivity)
  have hgd'R : (g : ℝ) * (d' : ℝ) = (d : ℝ) := by exact_mod_cast hgd'
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hd'1 : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_pos
  have hsR_sq : sR * sR = (R : ℝ) := Real.mul_self_sqrt (by positivity)
  have hexpand : (2 * sR / (g : ℝ) + 3) * (2 * sR / (d' : ℝ) + 3) =
      4 * (R : ℝ) / (d : ℝ) + 6 * sR / (g : ℝ) + 6 * sR / (d' : ℝ) + 9 := by
    rw [← hgd'R, ← hsR_sq]; field_simp [(show (g : ℝ) ≠ 0 by linarith), (show (d' : ℝ) ≠ 0 by linarith)]; ring
  have h1 : 6 * sR / (g : ℝ) ≤ 6 * sR := div_le_self (by positivity) hg1
  have h2 : 6 * sR / (d' : ℝ) ≤ 6 * sR := div_le_self (by positivity) hd'1
  linarith [hcardR, hexpand, h1, h2]

end

end FouvryIwaniec1997
