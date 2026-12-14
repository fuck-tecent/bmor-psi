import Conjectures.Goldbach.AnfMinpAkenoBoundedErrorGapTheorem.TwistedExpSumLow

open Finset BigOperators TZPS MaynardExpCluster

namespace AkenoGap

/-!
Intermediate squarefree major-arc (`r = r_W * r_perp`, `r_W ∣ W`, `Coprime r_perp W`,
`Squarefree r_perp`) exponential-sum approximation `F_major_inter_approx` for `F_wSigned`,
using prime-by-prime CRT factorization of additive phases and the twisted quadratic-form
bounds `abs_Q1Div_le` / `abs_Q2Div_le`.
-/

/-! ### Part 1: CRT phase factorization and local prime-set character sums -/

lemma ee_div_mul_coprime {p q a : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    ∃ a1 a2 : ℕ, a1 < p ∧ a2 < q ∧
      (Nat.Coprime a (p * q) → Nat.Coprime a1 p ∧ Nat.Coprime a2 q) ∧
      ∀ m : ℕ, ee (((a : ℝ) * (m : ℝ)) / ((p * q : ℕ) : ℝ)) =
        ee (((a1 : ℝ) * (m : ℝ)) / (p : ℝ)) * ee (((a2 : ℝ) * (m : ℝ)) / (q : ℝ)) := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q := by
    have h := Nat.gcd_eq_gcd_ab p q
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  set z1 : ℤ := ((a : ℤ) * Nat.gcdB p q) % (p : ℤ)
  set z2 : ℤ := ((a : ℤ) * Nat.gcdA p q) % (q : ℤ)
  have hz1_nn : 0 ≤ z1 := Int.emod_nonneg _ hpZ.ne'
  have hz1_lt : z1 < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
  have hz2_nn : 0 ≤ z2 := Int.emod_nonneg _ hqZ.ne'
  have hz2_lt : z2 < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
  set a1 : ℕ := z1.toNat
  set a2 : ℕ := z2.toNat
  have ha1_cast : (a1 : ℤ) = z1 := Int.toNat_of_nonneg hz1_nn
  have ha2_cast : (a2 : ℤ) = z2 := Int.toNat_of_nonneg hz2_nn
  have ha1_lt : a1 < p := by omega
  have ha2_lt : a2 < q := by omega
  have hdvd_p : (p : ℤ) ∣ (a1 : ℤ) * (q : ℤ) + (a2 : ℤ) * (p : ℤ) - (a : ℤ) := by
    have hmod1 : (a1 : ℤ) = (a : ℤ) * Nat.gcdB p q - (p : ℤ) * (((a : ℤ) * Nat.gcdB p q) / (p : ℤ)) := by
      have h := Int.emod_add_mul_ediv ((a : ℤ) * Nat.gcdB p q) (p : ℤ)
      dsimp only [z1] at ha1_cast; linarith
    refine ⟨(a2 : ℤ) - (a : ℤ) * Nat.gcdA p q - (((a : ℤ) * Nat.gcdB p q) / (p : ℤ)) * (q : ℤ), ?_⟩
    rw [hmod1]
    have hqB : (q : ℤ) * Nat.gcdB p q = 1 - (p : ℤ) * Nat.gcdA p q := by linarith
    calc ((a : ℤ) * Nat.gcdB p q - (p : ℤ) * (((a : ℤ) * Nat.gcdB p q) / (p : ℤ))) * (q : ℤ) +
            (a2 : ℤ) * (p : ℤ) - (a : ℤ)
        = (a : ℤ) * ((q : ℤ) * Nat.gcdB p q) - (p : ℤ) * ((((a : ℤ) * Nat.gcdB p q) / (p : ℤ)) * (q : ℤ)) +
            (a2 : ℤ) * (p : ℤ) - (a : ℤ) := by ring
      _ = (a : ℤ) * (1 - (p : ℤ) * Nat.gcdA p q) - (p : ℤ) * ((((a : ℤ) * Nat.gcdB p q) / (p : ℤ)) * (q : ℤ)) +
            (a2 : ℤ) * (p : ℤ) - (a : ℤ) := by rw [hqB]
      _ = (p : ℤ) * ((a2 : ℤ) - (a : ℤ) * Nat.gcdA p q - (((a : ℤ) * Nat.gcdB p q) / (p : ℤ)) * (q : ℤ)) := by ring
  have hdvd_q : (q : ℤ) ∣ (a1 : ℤ) * (q : ℤ) + (a2 : ℤ) * (p : ℤ) - (a : ℤ) := by
    have hmod2 : (a2 : ℤ) = (a : ℤ) * Nat.gcdA p q - (q : ℤ) * (((a : ℤ) * Nat.gcdA p q) / (q : ℤ)) := by
      have h := Int.emod_add_mul_ediv ((a : ℤ) * Nat.gcdA p q) (q : ℤ)
      dsimp only [z2] at ha2_cast; linarith
    refine ⟨(a1 : ℤ) - (a : ℤ) * Nat.gcdB p q - (((a : ℤ) * Nat.gcdA p q) / (q : ℤ)) * (p : ℤ), ?_⟩
    rw [hmod2]
    have hpA : (p : ℤ) * Nat.gcdA p q = 1 - (q : ℤ) * Nat.gcdB p q := by linarith
    calc (a1 : ℤ) * (q : ℤ) +
            ((a : ℤ) * Nat.gcdA p q - (q : ℤ) * (((a : ℤ) * Nat.gcdA p q) / (q : ℤ))) * (p : ℤ) - (a : ℤ)
        = (a1 : ℤ) * (q : ℤ) + (a : ℤ) * ((p : ℤ) * Nat.gcdA p q) -
            (q : ℤ) * ((((a : ℤ) * Nat.gcdA p q) / (q : ℤ)) * (p : ℤ)) - (a : ℤ) := by ring
      _ = (a1 : ℤ) * (q : ℤ) + (a : ℤ) * (1 - (q : ℤ) * Nat.gcdB p q) -
            (q : ℤ) * ((((a : ℤ) * Nat.gcdA p q) / (q : ℤ)) * (p : ℤ)) - (a : ℤ) := by rw [hpA]
      _ = (q : ℤ) * ((a1 : ℤ) - (a : ℤ) * Nat.gcdB p q - (((a : ℤ) * Nat.gcdA p q) / (q : ℤ)) * (p : ℤ)) := by ring
  have hisc : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  obtain ⟨t, ht⟩ := hisc.mul_dvd hdvd_p hdvd_q
  refine ⟨a1, a2, ha1_lt, ha2_lt, ?_, ?_⟩
  · intro hacop
    have hap : Nat.Coprime a p := hacop.coprime_dvd_right (dvd_mul_right p q)
    have haq : Nat.Coprime a q := hacop.coprime_dvd_right (dvd_mul_left q p)
    constructor
    · rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd a1 p
      have hg1 : g ∣ a1 := Nat.gcd_dvd_left a1 p
      have hg2 : g ∣ p := Nat.gcd_dvd_right a1 p
      have hgaZ : (g : ℤ) ∣ (a : ℤ) := by
        have h1 : (g : ℤ) ∣ (a1 : ℤ) := Int.natCast_dvd_natCast.mpr hg1
        have h2 : (g : ℤ) ∣ (p : ℤ) := Int.natCast_dvd_natCast.mpr hg2
        have hcomb : (a : ℤ) = (a1 : ℤ) * (q : ℤ) + (a2 : ℤ) * (p : ℤ) - (p : ℤ) * (q : ℤ) * t := by linarith
        rw [hcomb]
        exact dvd_sub (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _))
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _)
      have hga : g ∣ a := Int.natCast_dvd_natCast.mp hgaZ
      exact Nat.dvd_one.mp (hap.gcd_eq_one ▸ Nat.dvd_gcd hga hg2)
    · rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd a2 q
      have hg1 : g ∣ a2 := Nat.gcd_dvd_left a2 q
      have hg2 : g ∣ q := Nat.gcd_dvd_right a2 q
      have hgaZ : (g : ℤ) ∣ (a : ℤ) := by
        have h1 : (g : ℤ) ∣ (a2 : ℤ) := Int.natCast_dvd_natCast.mpr hg1
        have h2 : (g : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hg2
        have hcomb : (a : ℤ) = (a1 : ℤ) * (q : ℤ) + (a2 : ℤ) * (p : ℤ) - (p : ℤ) * (q : ℤ) * t := by linarith
        rw [hcomb]
        exact dvd_sub (dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_left h1 _))
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _)
      have hga : g ∣ a := Int.natCast_dvd_natCast.mp hgaZ
      exact Nat.dvd_one.mp (haq.gcd_eq_one ▸ Nat.dvd_gcd hga hg2)
  · intro m
    rw [← ee_add]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have htR : (a1 : ℝ) * (q : ℝ) + (a2 : ℝ) * (p : ℝ) - (a : ℝ) = (p : ℝ) * (q : ℝ) * (t : ℝ) := by
      exact_mod_cast ht
    have harg : ((a1 : ℝ) * (m : ℝ)) / (p : ℝ) + ((a2 : ℝ) * (m : ℝ)) / (q : ℝ) =
        ((a : ℝ) * (m : ℝ)) / ((p * q : ℕ) : ℝ) + (((t * (m : ℤ) : ℤ) : ℝ)) := by
      push_cast
      field_simp [hpR, hqR]
      linear_combination (m : ℝ) * htR
    rw [harg, ee_add_int]

lemma ee_div_prod_primes_eq_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {a : ℕ} (hcop : Nat.Coprime a (∏ p ∈ S, p)) :
    ∃ b : ℕ → ℕ, (∀ p ∈ S, Nat.Coprime (b p) p) ∧
      ∀ m : ℕ, ee (((a : ℝ) * (m : ℝ)) / ((∏ p ∈ S, p : ℕ) : ℝ)) =
        ∏ p ∈ S, ee (((b p : ℝ) * (m : ℝ)) / (p : ℝ)) := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty =>
    refine ⟨fun _ => 1, by simp, fun m => ?_⟩
    simp only [Finset.prod_empty, Nat.cast_one, div_one]
    have h0 : (a : ℝ) * (m : ℝ) = 0 + (((a * m : ℕ) : ℤ) : ℝ) := by push_cast; ring
    rw [h0, ee_add_int, ee_zero]
  | insert p S hpS ih =>
    have hpp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    set q' := ∏ r ∈ S, r
    have hq'_pos : 1 ≤ q' := Finset.prod_pos fun r hr => (hS' r hr).pos
    have hcop_pq' : Nat.Coprime p q' := Nat.Coprime.prod_right fun r hr => by
      have hne : p ≠ r := fun heq => hpS (heq ▸ hr)
      exact (Nat.coprime_primes hpp (hS' r hr)).mpr hne
    rw [Finset.prod_insert hpS] at hcop ⊢
    obtain ⟨a1, a2, _, _, hcop12, hee12⟩ := ee_div_mul_coprime hpp.one_le hq'_pos hcop_pq' (a := a)
    obtain ⟨ha1_cop, ha2_cop⟩ := hcop12 hcop
    obtain ⟨b', hb'_cop, hb'_eq⟩ := ih hS' ha2_cop
    refine ⟨fun r => if r = p then a1 else b' r, ?_, ?_⟩
    · intro r hr
      rcases mem_insert.mp hr with rfl | hrS
      · dsimp only; rw [if_pos rfl]; exact ha1_cop
      · have hne : r ≠ p := fun heq => hpS (heq ▸ hrS)
        dsimp only; rw [if_neg hne]; exact hb'_cop r hrS
    · intro m
      rw [hee12 m, Finset.prod_insert hpS]
      simp only [↓reduceIte]
      congr 1
      rw [hb'_eq m]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r ≠ p := fun heq => hpS (heq ▸ hr)
      simp [hne]

lemma ee_div_squarefree_eq_prod {q a : ℕ} (hsq : Squarefree q) (hcop : Nat.Coprime a q) :
    ∃ b : ℕ → ℕ, (∀ p ∈ q.primeFactors, Nat.Coprime (b p) p) ∧
      ∀ m : ℕ, ee (((a : ℝ) * (m : ℝ)) / (q : ℝ)) =
        ∏ p ∈ q.primeFactors, ee (((b p : ℝ) * (m : ℝ)) / (p : ℝ)) := by
  have hprod : ∏ p ∈ q.primeFactors, p = q := Nat.prod_primeFactors_of_squarefree hsq
  have hcop' : Nat.Coprime a (∏ p ∈ q.primeFactors, p) := hprod.symm ▸ hcop
  obtain ⟨b, hb_cop, hb_eq⟩ := ee_div_prod_primes_eq_prod q.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) hcop'
  refine ⟨b, hb_cop, fun m => ?_⟩
  have hm := hb_eq m
  rwa [hprod] at hm

lemma ee_mod_eq {b p m r : ℕ} (hp : 1 ≤ p) (hmod : m % p = r % p) :
    ee (((b : ℝ) * (m : ℝ)) / (p : ℝ)) = ee (((b : ℝ) * (r : ℝ)) / (p : ℝ)) := by
  have hdiv : (p : ℤ) ∣ (m : ℤ) - (r : ℤ) := by
    have h1 : (m : ℤ) % (p : ℤ) = (r : ℤ) % (p : ℤ) := by exact_mod_cast hmod
    exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h1, sub_self, Int.zero_emod])
  obtain ⟨k, hk⟩ := hdiv
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hkR : (m : ℝ) - (r : ℝ) = (p : ℝ) * (k : ℝ) := by exact_mod_cast hk
  have harg : ((b : ℝ) * (m : ℝ)) / (p : ℝ) = ((b : ℝ) * (r : ℝ)) / (p : ℝ) + (((b : ℤ) * k : ℤ) : ℝ) := by
    push_cast; field_simp [hpR]; linear_combination (b : ℝ) * hkR
  rw [harg, ee_add_int]

lemma ee_of_dvd_add {b p m h0 : ℕ} (hp : 1 ≤ p) (hdvd : p ∣ m + h0) :
    ee (((b : ℝ) * (m : ℝ)) / (p : ℝ)) = ee (-((b : ℝ) * (h0 : ℝ)) / (p : ℝ)) := by
  obtain ⟨k, hk⟩ := hdvd
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hkR : (m : ℝ) + (h0 : ℝ) = (p : ℝ) * (k : ℝ) := by exact_mod_cast hk
  have harg : ((b : ℝ) * (m : ℝ)) / (p : ℝ) = -((b : ℝ) * (h0 : ℝ)) / (p : ℝ) + (((b * k : ℕ) : ℤ) : ℝ) := by
    push_cast; field_simp [hpR]; linear_combination (b : ℝ) * hkR
  rw [harg, ee_add_int]

lemma sum_ee_range_prime_eq_zero {p b : ℕ} (hp : p.Prime) (hcop : Nat.Coprime b p) :
    (∑ u ∈ Finset.range p, ee (((b : ℝ) * (u : ℝ)) / (p : ℝ))) = 0 := by
  let θ : ℂ := 2 * Real.pi * Complex.I * ((b : ℂ) / (p : ℂ))
  have hz : IsPrimitiveRoot (Complex.exp θ) p :=
    Complex.isPrimitiveRoot_exp_of_coprime b p hp.ne_zero hcop
  have hrew : (∑ u ∈ Finset.range p, ee (((b : ℝ) * (u : ℝ)) / (p : ℝ))) =
      ∑ u ∈ Finset.range p, (Complex.exp θ) ^ u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Complex.exp_nat_mul]
    unfold ee θ; congr 1; push_cast; ring
  rw [hrew, hz.geom_sum_eq_zero hp.one_lt]

lemma sum_ee_range_coprime_prime {p b h0 : ℕ} (hp : p.Prime) (hcop : Nat.Coprime b p) :
    (∑ u ∈ (Finset.range p).filter (fun u => Nat.Coprime (u + h0) p), ee (((b : ℝ) * (u : ℝ)) / (p : ℝ))) =
      -ee (-((b : ℝ) * (h0 : ℝ)) / (p : ℝ)) := by
  set u0 : ℕ := (p - h0 % p) % p
  have hu0_lt : u0 < p := Nat.mod_lt _ hp.pos
  have hu0_dvd : p ∣ u0 + h0 := by
    have hrem : h0 % p < p := Nat.mod_lt h0 hp.pos
    have hdiv : h0 = p * (h0 / p) + h0 % p := (Nat.div_add_mod h0 p).symm
    by_cases hr0 : h0 % p = 0
    · have hu0_0 : u0 = 0 := by dsimp only [u0]; rw [hr0, Nat.sub_zero, Nat.mod_self]
      rw [hu0_0, zero_add]; exact Nat.dvd_of_mod_eq_zero hr0
    · have hu0_eq : u0 = p - h0 % p := Nat.mod_eq_of_lt (by omega)
      rw [hu0_eq]
      refine ⟨h0 / p + 1, ?_⟩
      rw [Nat.mul_add, mul_one]; omega
  have hfilt : (Finset.range p).filter (fun u => Nat.Coprime (u + h0) p) = (Finset.range p).erase u0 := by
    ext u; simp only [mem_filter, mem_range, mem_erase]
    constructor
    · rintro ⟨hu, huc⟩
      refine ⟨?_, hu⟩
      rintro rfl
      exact hp.not_dvd_one (huc.gcd_eq_one ▸ Nat.dvd_gcd hu0_dvd dvd_rfl)
    · rintro ⟨hne, hu⟩
      refine ⟨hu, ?_⟩
      rw [Nat.coprime_comm]
      refine hp.coprime_iff_not_dvd.mpr fun hdvd => hne ?_
      have hmod : u + h0 ≡ u0 + h0 [MOD p] := by
        change (u + h0) % p = (u0 + h0) % p
        rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.mod_eq_zero_of_dvd hu0_dvd]
      have hu_eq : u ≡ u0 [MOD p] := Nat.ModEq.add_right_cancel' h0 hmod
      change u % p = u0 % p at hu_eq
      rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hu0_lt] at hu_eq
  rw [hfilt]
  have hadd := Finset.add_sum_erase (Finset.range p) (fun u => ee (((b : ℝ) * (u : ℝ)) / (p : ℝ))) (mem_range.mpr hu0_lt)
  rw [sum_ee_range_prime_eq_zero hp hcop] at hadd
  have hee0 : ee (((b : ℝ) * (u0 : ℝ)) / (p : ℝ)) = ee (-((b : ℝ) * (h0 : ℝ)) / (p : ℝ)) :=
    ee_of_dvd_add hp.one_le hu0_dvd
  rw [hee0] at hadd
  exact eq_neg_of_add_eq_zero_right hadd

lemma sum_range_prod_ee_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (b : ℕ → ℕ) (hb : ∀ p ∈ S, Nat.Coprime (b p) p) :
    (∑ u ∈ Finset.range (∏ p ∈ S, p), ∏ p ∈ S, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) =
      if S = ∅ then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS _ =>
    have hne_emp : insert p S ≠ ∅ := Finset.insert_ne_empty p S
    rw [if_neg hne_emp, Finset.prod_insert hpS]
    have hpp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    set q' := ∏ r ∈ S, r
    have hq'_pos : 0 < q' := Finset.prod_pos fun r hr => (hS' r hr).pos
    have hcop_pq' : Nat.Coprime p q' := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hpp (hS' r hr)).mpr (fun heq => hpS (heq ▸ hr))
    have hbij : (∑ u ∈ Finset.range (p * q'), ∏ r ∈ insert p S, ee (((b r : ℝ) * (u : ℝ)) / (r : ℝ))) =
        ∑ xy ∈ Finset.range p ×ˢ Finset.range q',
          ee (((b p : ℝ) * (xy.1 : ℝ)) / (p : ℝ)) *
            ∏ r ∈ S, ee (((b r : ℝ) * (xy.2 : ℝ)) / (r : ℝ)) := by
      refine Finset.sum_bij (fun u _ => (u % p, u % q')) ?_ ?_ ?_ ?_
      · intro u _; exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt u hpp.pos), mem_range.mpr (Nat.mod_lt u hq'_pos)⟩
      · intro u1 hu1 u2 hu2 heq
        have h1 : u1 ≡ u2 [MOD p] := congrArg Prod.fst heq
        have h2 : u1 ≡ u2 [MOD q'] := congrArg Prod.snd heq
        have h12 : u1 ≡ u2 [MOD p * q'] := (Nat.modEq_and_modEq_iff_modEq_mul hcop_pq').mp ⟨h1, h2⟩
        change u1 % (p * q') = u2 % (p * q') at h12
        rwa [Nat.mod_eq_of_lt (mem_range.mp hu1), Nat.mod_eq_of_lt (mem_range.mp hu2)] at h12
      · intro xy hxy
        have hx := mem_range.mp (mem_product.mp hxy).1
        have hy := mem_range.mp (mem_product.mp hxy).2
        set cr := Nat.chineseRemainder hcop_pq' xy.1 xy.2
        refine ⟨cr.val % (p * q'), mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hpp.pos hq'_pos)), ?_⟩
        ext
        · have h1 : cr.val % (p * q') % p = cr.val % p := Nat.mod_mul_right_mod cr.val p q'
          have h2 : cr.val % p = xy.1 % p := cr.property.1
          rw [h1, h2, Nat.mod_eq_of_lt hx]
        · have h1 : cr.val % (p * q') % q' = cr.val % q' := Nat.mod_mul_left_mod cr.val p q'
          have h2 : cr.val % q' = xy.2 % q' := cr.property.2
          rw [h1, h2, Nat.mod_eq_of_lt hy]
      · intro u _
        rw [Finset.prod_insert hpS]
        refine congrArg₂ (· * ·) ?_ ?_
        · exact ee_mod_eq hpp.one_le (Nat.mod_mod u p).symm
        · refine Finset.prod_congr rfl fun r hr => ?_
          have hr_dvd : r ∣ q' := Finset.dvd_prod_of_mem (fun x => x) hr
          exact ee_mod_eq (hS' r hr).one_le (Nat.mod_mod_of_dvd u hr_dvd).symm
    rw [hbij, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_ee_range_prime_eq_zero hpp (hb p (mem_insert_self p S)), zero_mul]

lemma sum_range_coprime_prod_ee_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (b : ℕ → ℕ) (hb : ∀ p ∈ S, Nat.Coprime (b p) p) (h0 : ℕ) :
    (∑ u ∈ (Finset.range (∏ p ∈ S, p)).filter (fun u => Nat.Coprime (u + h0) (∏ p ∈ S, p)),
        ∏ p ∈ S, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) =
      ∏ p ∈ S, (-ee (-((b p : ℝ) * (h0 : ℝ)) / (p : ℝ))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hpp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    set q' := ∏ r ∈ S, r
    have hq'_pos : 0 < q' := Finset.prod_pos fun r hr => (hS' r hr).pos
    have hcop_pq' : Nat.Coprime p q' := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hpp (hS' r hr)).mpr (fun heq => hpS (heq ▸ hr))
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
    have hbij : (∑ u ∈ (Finset.range (p * q')).filter (fun u => Nat.Coprime (u + h0) (p * q')),
          ∏ r ∈ insert p S, ee (((b r : ℝ) * (u : ℝ)) / (r : ℝ))) =
        ∑ xy ∈ ((Finset.range p).filter (fun x => Nat.Coprime (x + h0) p)) ×ˢ
               ((Finset.range q').filter (fun y => Nat.Coprime (y + h0) q')),
          ee (((b p : ℝ) * (xy.1 : ℝ)) / (p : ℝ)) *
            ∏ r ∈ S, ee (((b r : ℝ) * (xy.2 : ℝ)) / (r : ℝ)) := by
      refine Finset.sum_bij (fun u _ => (u % p, u % q')) ?_ ?_ ?_ ?_
      · intro u hu
        have huc := (mem_filter.mp hu).2
        have hcp : Nat.Coprime (u % p + h0) p := by
          have h1 : Nat.Coprime (u + h0) p := huc.coprime_dvd_right (dvd_mul_right p q')
          have hmod : (u % p + h0) ≡ (u + h0) [MOD p] := (Nat.mod_modEq u p).add_right h0
          rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]; exact h1.gcd_eq_one
        have hcq : Nat.Coprime (u % q' + h0) q' := by
          have h1 : Nat.Coprime (u + h0) q' := huc.coprime_dvd_right (dvd_mul_left q' p)
          have hmod : (u % q' + h0) ≡ (u + h0) [MOD q'] := (Nat.mod_modEq u q').add_right h0
          rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]; exact h1.gcd_eq_one
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt u hpp.pos), hcp⟩,
          mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt u hq'_pos), hcq⟩⟩
      · intro u1 hu1 u2 hu2 heq
        have h1 : u1 ≡ u2 [MOD p] := congrArg Prod.fst heq
        have h2 : u1 ≡ u2 [MOD q'] := congrArg Prod.snd heq
        have h12 : u1 ≡ u2 [MOD p * q'] := (Nat.modEq_and_modEq_iff_modEq_mul hcop_pq').mp ⟨h1, h2⟩
        change u1 % (p * q') = u2 % (p * q') at h12
        rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hu1).1),
             Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hu2).1)] at h12
      · intro xy hxy
        have hxf := mem_filter.mp (mem_product.mp hxy).1
        have hyf := mem_filter.mp (mem_product.mp hxy).2
        have hx := mem_range.mp hxf.1
        have hy := mem_range.mp hyf.1
        set cr := Nat.chineseRemainder hcop_pq' xy.1 xy.2
        set u := cr.val % (p * q')
        have hu_p : u % p = xy.1 := by
          have h1 : u % p = cr.val % p := Nat.mod_mul_right_mod cr.val p q'
          have h2 : cr.val % p = xy.1 % p := cr.property.1
          rw [h1, h2, Nat.mod_eq_of_lt hx]
        have hu_q : u % q' = xy.2 := by
          have h1 : u % q' = cr.val % q' := Nat.mod_mul_left_mod cr.val p q'
          have h2 : cr.val % q' = xy.2 % q' := cr.property.2
          rw [h1, h2, Nat.mod_eq_of_lt hy]
        have hcp : Nat.Coprime (u + h0) p := by
          have hmod : (u + h0) ≡ (xy.1 + h0) [MOD p] := by
            have : u ≡ xy.1 [MOD p] := by change u % p = xy.1 % p; rw [hu_p, Nat.mod_eq_of_lt hx]
            exact this.add_right h0
          rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]; exact hxf.2.gcd_eq_one
        have hcq : Nat.Coprime (u + h0) q' := by
          have hmod : (u + h0) ≡ (xy.2 + h0) [MOD q'] := by
            have : u ≡ xy.2 [MOD q'] := by change u % q' = xy.2 % q'; rw [hu_q, Nat.mod_eq_of_lt hy]
            exact this.add_right h0
          rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]; exact hyf.2.gcd_eq_one
        refine ⟨u, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hpp.pos hq'_pos)), hcp.mul_right hcq⟩, ?_⟩
        exact Prod.ext hu_p hu_q
      · intro u _
        rw [Finset.prod_insert hpS]
        refine congrArg₂ (· * ·) ?_ ?_
        · exact ee_mod_eq hpp.one_le (Nat.mod_mod u p).symm
        · refine Finset.prod_congr rfl fun r hr => ?_
          have hr_dvd : r ∣ q' := Finset.dvd_prod_of_mem (fun x => x) hr
          exact ee_mod_eq (hS' r hr).one_le (Nat.mod_mod_of_dvd u hr_dvd).symm
    rw [hbij, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_ee_range_coprime_prime hpp (hb p (mem_insert_self p S)),
        ih hS' (fun r hr => hb r (mem_insert_of_mem hr))]

/-! ### Part 2: Twisted quadratic forms `Q1Twisted` / `Q2Twisted` and `Icc M t` approximations -/

noncomputable def f1Loc {K : ℕ} (h : Fin K → ℕ) (b : ℕ → ℕ) (p : ℕ) (d e : Fin K → ℕ) : ℂ :=
  ∑ i : Fin K, if p ∣ Nat.lcm (d i) (e i) then ee (-((b p : ℝ) * (h i : ℝ)) / (p : ℝ)) else 0

noncomputable def Q1Twisted (K R W : ℕ) (h : Fin K → ℕ) (b : ℕ → ℕ) (q : ℕ)
    (lam : (Fin K → ℕ) → ℝ) : ℂ :=
  ∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W,
    if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
      ((lam d * lam e / (∏ i : Fin K, (Nat.lcm (d i) (e i) : ℝ)) : ℝ) : ℂ) *
        ∏ p ∈ q.primeFactors, f1Loc h b p d e
    else 0

noncomputable def alphaLoc {K : ℕ} (h : Fin K → ℕ) (b : ℕ → ℕ) (j : Fin K) (p : ℕ) : ℂ :=
  -ee (-((b p : ℝ) * (h j : ℝ)) / (p : ℝ)) / (((p : ℝ) - 1 : ℝ) : ℂ)

noncomputable def f2Loc {K : ℕ} (h : Fin K → ℕ) (b : ℕ → ℕ) (j : Fin K) (p : ℕ) (d e : Fin K → ℕ) : ℂ :=
  alphaLoc h b j p +
    ∑ i ∈ Finset.univ.erase j,
      if p ∣ Nat.lcm (d i) (e i) then ee (-((b p : ℝ) * (h i : ℝ)) / (p : ℝ)) - alphaLoc h b j p else 0

noncomputable def Q2Twisted (K R W : ℕ) (h : Fin K → ℕ) (b : ℕ → ℕ) (q : ℕ) (j : Fin K)
    (lam : (Fin K → ℕ) → ℝ) : ℂ :=
  ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
    ∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
      if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
        ((lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) : ℝ) : ℂ) *
          ∏ p ∈ q.primeFactors, f2Loc h b j p d e
      else 0

private lemma prod_dvd_of_squarefree_primeFactors {q L : ℕ} (hsq : Squarefree q) :
    let q_in := Nat.gcd q L
    let q_out := q / q_in
    q_in * q_out = q ∧
    Nat.Coprime q_in q_out ∧
    Nat.Coprime q_out L ∧
    Squarefree q_in ∧
    Squarefree q_out ∧
    q_in.primeFactors = q.primeFactors.filter (fun p => p ∣ L) ∧
    q_out.primeFactors = q.primeFactors.filter (fun p => ¬ p ∣ L) := by
  intro q_in q_out
  have hq_ne : q ≠ 0 := hsq.ne_zero
  have hqin_dvd : q_in ∣ q := Nat.gcd_dvd_left q L
  have hmul : q_in * q_out = q := Nat.mul_div_cancel' hqin_dvd
  have hsq_mul : Squarefree (q_in * q_out) := hmul.symm ▸ hsq
  obtain ⟨hcop_io, hsq_in, hsq_out⟩ := Nat.squarefree_mul_iff.mp hsq_mul
  have hcop_outL : Nat.Coprime q_out L := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd q_out L).minFac
    have hpp : p.Prime := Nat.minFac_prime hne
    have hp_out : p ∣ q_out := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hp_L : p ∣ L := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hp_q : p ∣ q := hp_out.trans (hmul ▸ dvd_mul_left q_out q_in)
    have hp_in : p ∣ q_in := Nat.dvd_gcd hp_q hp_L
    exact hpp.not_dvd_one (hcop_io.gcd_eq_one ▸ Nat.dvd_gcd hp_in hp_out)
  have hpf_in : q_in.primeFactors = q.primeFactors.filter (fun p => p ∣ L) := by
    ext p; simp only [Nat.mem_primeFactors, mem_filter]
    constructor
    · rintro ⟨hpp, hp_in, _⟩
      exact ⟨⟨hpp, hp_in.trans hqin_dvd, hq_ne⟩, hp_in.trans (Nat.gcd_dvd_right q L)⟩
    · rintro ⟨⟨hpp, hp_q, _⟩, hp_L⟩
      exact ⟨hpp, Nat.dvd_gcd hp_q hp_L, hsq_in.ne_zero⟩
  have hpf_out : q_out.primeFactors = q.primeFactors.filter (fun p => ¬ p ∣ L) := by
    ext p; simp only [Nat.mem_primeFactors, mem_filter]
    constructor
    · rintro ⟨hpp, hp_out, _⟩
      refine ⟨⟨hpp, hp_out.trans (hmul ▸ dvd_mul_left q_out q_in), hq_ne⟩, fun hp_L => ?_⟩
      exact hpp.not_dvd_one (hcop_outL.gcd_eq_one ▸ Nat.dvd_gcd hp_out hp_L)
    · rintro ⟨⟨hpp, hp_q, _⟩, hnp_L⟩
      refine ⟨hpp, ?_, hsq_out.ne_zero⟩
      rw [← hmul] at hp_q
      rcases hpp.dvd_mul.mp hp_q with hp_in | hp_out
      · exact absurd (hp_in.trans (Nat.gcd_dvd_right q L)) hnp_L
      · exact hp_out
  exact ⟨hmul, hcop_io, hcop_outL, hsq_in, hsq_out, hpf_in, hpf_out⟩

lemma S1_twisted_Icc_t_approx {K R D M t v q a_perp : ℕ} {h : Fin K → ℕ} {b : ℕ → ℕ} {B_lam : ℝ}
    (hinj : Function.Injective h) (hbd : ∀ i : Fin K, h i ≤ D)
    (hM1 : 1 ≤ M) (hMt : M ≤ t) (hv : v < TZPS.primorial D)
    (hq_sqf : Squarefree q) (hq_copW : Nat.Coprime q (TZPS.primorial D))
    (hb_cop : ∀ p ∈ q.primeFactors, Nat.Coprime (b p) p)
    (hb_eq : ∀ m : ℕ, ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ)) = ∏ p ∈ q.primeFactors, ee (((b p : ℝ) * (m : ℝ)) / (p : ℝ)))
    (y : (Fin K → ℕ) → ℝ) (hy_supp : ∀ r, r ∉ TupleBox K R (TZPS.primorial D) → y r = 0)
    (hB_nn : 0 ≤ B_lam) (hB : ∀ d ∈ TupleBox K R (TZPS.primorial D), |lambdaOfY K R (TZPS.primorial D) y d| ≤ B_lam) :
    let W := TZPS.primorial D
    let lam := lambdaOfY K R W y
    ‖(∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
        (((∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 : ℝ) : ℂ) *
          ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))) -
      ((((t - M + 1 : ℕ) : ℝ) / (W : ℝ) : ℝ) : ℂ) * Q1Twisted K R W h b q lam‖ ≤
      2 * (q : ℝ) * ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 := by
  classical
  intro W lam
  have hW_pos : 1 ≤ W := TZPS.primorial_pos D
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq_sqf.ne_zero
  have hv_mod : v % W = v := Nat.mod_eq_of_lt hv
  have hsq_exp : (∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
        (((∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 : ℝ) : ℂ) *
          ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))) =
      ∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W,
        ((lam d * lam e : ℝ) : ℂ) *
          ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i),
            ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ)) := by
    have hred_m : ∀ m : ℕ, (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) =
        ∑ d ∈ TupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0 := fun m => by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hnd => ?_
      have h0 : lam d = 0 := TZPS.lambdaOfY_eq_zero_of_not_TupleBox y hy_supp hnd
      simp [h0]
    calc _ = ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
            ∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W,
              ((lam d * lam e : ℝ) : ℂ) *
                (if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i then ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ)) else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hred_m m, sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hd : ∀ i : Fin K, d i ∣ m + h i
          · by_cases he : ∀ i : Fin K, e i ∣ m + h i
            · have hl : ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i := fun i => Nat.lcm_dvd (hd i) (he i)
              simp [hd, he, hl]
            · have hl : ¬ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i := fun h1 =>
                he fun i => (Nat.dvd_lcm_right _ _).trans (h1 i)
              simp [hd, he, hl]
          · have hl : ¬ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i := fun h1 =>
              hd fun i => (Nat.dvd_lcm_left _ _).trans (h1 i)
            simp [hd, hl]
      _ = ∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W,
            ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
              ((lam d * lam e : ℝ) : ℂ) *
                (if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i then ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ)) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
  rw [hsq_exp]
  unfold Q1Twisted
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hper_de : ∀ d ∈ TupleBox K R W, ∀ e ∈ TupleBox K R W,
      ‖((lam d * lam e : ℝ) : ℂ) *
          (∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i),
            ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))) -
        ((((t - M + 1 : ℕ) : ℝ) / (W : ℝ) : ℝ) : ℂ) *
          (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
            ((lam d * lam e / (∏ i : Fin K, (Nat.lcm (d i) (e i) : ℝ)) : ℝ) : ℂ) *
              ∏ p ∈ q.primeFactors, f1Loc h b p d e
          else 0)‖ ≤ 2 * (q : ℝ) * B_lam ^ 2 := by
    intro d hd e he
    have hd' := mem_SqfTupleBox_iff.mp (mem_filter.mp hd).1
    have he' := mem_SqfTupleBox_iff.mp (mem_filter.mp he).1
    have hd_pair := pairwise_coprime_of_squarefree_prod (mem_filter.mp hd).2.1
    have he_pair := pairwise_coprime_of_squarefree_prod (mem_filter.mp he).2.1
    by_cases hcross : ∀ u w : Fin K, u ≠ w → Nat.Coprime (d u) (e w)
    · rw [if_pos hcross]
      set Lf : Fin K → ℕ := fun i => Nat.lcm (d i) (e i)
      set L : ℕ := ∏ i : Fin K, Lf i
      have hLf_pos : ∀ i : Fin K, 1 ≤ Lf i := fun i =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by have := (hd' i).1; omega) (by have := (he' i).1; omega))
      have hLf_pair : ∀ i j : Fin K, i ≠ j → Nat.Coprime (Lf i) (Lf j) := fun i j hij =>
        (((hd_pair i j hij).mul_right (hcross i j hij)).mul_left
          ((hcross j i hij.symm).symm.mul_right (he_pair i j hij))).coprime_dvd_left
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) |>.coprime_dvd_right
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      have hLf_copW : ∀ i : Fin K, Nat.Coprime (Lf i) W := fun i =>
        ((hd' i).2.2.2.mul_left (he' i).2.2.2).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      have hL_pos : 1 ≤ L := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (by have := hLf_pos i; omega))
      have hL_copW : Nat.Coprime L W := Nat.Coprime.prod_left fun i _ => hLf_copW i
      obtain ⟨r_crt, hr_lt, hr_iff0⟩ := TZPS.crt_shifted_system hW_pos v h Lf hLf_pos hLf_copW hLf_pair
      have hr_iff : ∀ m : ℕ, (m % W = v ∧ ∀ i : Fin K, Lf i ∣ m + h i) ↔ m % (W * L) = r_crt := fun m => by
        rw [← hv_mod]; exact hr_iff0 m
      -- Split `q = q_in * q_out`
      set q_in := Nat.gcd q L
      set q_out := q / q_in
      obtain ⟨hq_mul, hcop_io, hcop_outL, hsq_in, hsq_out, hpf_in, hpf_out⟩ :=
        prod_dvd_of_squarefree_primeFactors (L := L) hq_sqf
      have hqout_pos : 1 ≤ q_out := Nat.pos_of_ne_zero hsq_out.ne_zero
      have hcop_outW : Nat.Coprime q_out W := hq_copW.coprime_dvd_left (hq_mul ▸ dvd_mul_left q_out q_in)
      have hcop_outWL : Nat.Coprime q_out (W * L) := hcop_outW.mul_right hcop_outL
      -- For every `m` satisfying `∀ i, Lf i ∣ m + h i`, evaluate the `q_in` factor of `ee(a_perp * m / q)`
      have hprod_split : ∀ m : ℕ, (∀ i : Fin K, Lf i ∣ m + h i) →
          ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ)) =
            (∏ p ∈ q_in.primeFactors, f1Loc h b p d e) *
            (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (m : ℝ)) / (p : ℝ))) := by
        intro m hm
        rw [hb_eq m]
        have hdisj : Disjoint q_in.primeFactors q_out.primeFactors := by
          rw [hpf_in, hpf_out]; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : q.primeFactors = q_in.primeFactors ∪ q_out.primeFactors := by
          rw [hpf_in, hpf_out]
          ext p; simp only [mem_union, mem_filter]; by_cases h : p ∣ L <;> simp [h]
        rw [hunion, Finset.prod_union hdisj]
        congr 1
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp_L : p ∣ L := by rw [hpf_in] at hp; exact (mem_filter.mp hp).2
        obtain ⟨i0, _, hi0⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hp_L
        unfold f1Loc
        rw [Finset.sum_eq_single i0]
        · rw [if_pos hi0]
          exact ee_of_dvd_add hpp.one_le (hi0.trans (hm i0))
        · intro i _ hne
          have hnd : ¬ p ∣ Lf i := fun hi =>
            hpp.not_dvd_one ((hLf_pair i0 i hne.symm).gcd_eq_one ▸ Nat.dvd_gcd hi0 hi)
          rw [if_neg hnd]
        · intro h; exact absurd (mem_univ i0) h
      -- Split the inner sum over `u = m % q_out ∈ range q_out`
      set S_m := (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Lf i ∣ m + h i)
      have hinner_split : (∑ m ∈ S_m, ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))) =
          (∏ p ∈ q_in.primeFactors, f1Loc h b p d e) *
            ∑ u ∈ Finset.range q_out,
              (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) *
                (((Finset.Icc M t).filter (fun m => m % (W * L) = r_crt ∧ m % q_out = u)).card : ℂ) := by
        have h1 : (∑ m ∈ S_m, ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))) =
            (∏ p ∈ q_in.primeFactors, f1Loc h b p d e) *
              ∑ m ∈ S_m, ∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (m : ℝ)) / (p : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => hprod_split m (mem_filter.mp hm).2.2
        rw [h1]; congr 1
        have hfib := (Finset.sum_fiberwise_of_maps_to (s := S_m) (t := Finset.range q_out) (g := fun m => m % q_out)
          (fun m _ => mem_range.mpr (Nat.mod_lt m hqout_pos))
          (fun m => ∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (m : ℝ)) / (p : ℝ)))).symm
        rw [hfib]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hset : S_m.filter (fun m => m % q_out = u) =
            (Finset.Icc M t).filter (fun m => m % (W * L) = r_crt ∧ m % q_out = u) := by
          ext m; simp only [S_m, mem_filter, hr_iff m, and_assoc]
        rw [hset]
        have hconst : ∀ m ∈ (Finset.Icc M t).filter (fun m => m % (W * L) = r_crt ∧ m % q_out = u),
            (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (m : ℝ)) / (p : ℝ))) =
            ∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ)) := fun m hm => by
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp_dvd := Nat.dvd_of_mem_primeFactors hp
          have hm_u : m % q_out = u := (mem_filter.mp hm).2.2
          have hmod_p : m % p = u % p := by rw [← hm_u, Nat.mod_mod_of_dvd m hp_dvd]
          exact ee_mod_eq hpp.one_le hmod_p
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
      -- Evaluate the main term `(t - M + 1) / (W * L) * ∏_{p ∣ q} f1Loc`
      have hmain_eq : (∏ p ∈ q_in.primeFactors, f1Loc h b p d e) *
            ∑ u ∈ Finset.range q_out,
              (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) *
                ((((t - M + 1 : ℕ) : ℝ) / ((W * L * q_out : ℕ) : ℝ) : ℝ) : ℂ) =
          ((((t - M + 1 : ℕ) : ℝ) / ((W * L : ℕ) : ℝ) : ℝ) : ℂ) * ∏ p ∈ q.primeFactors, f1Loc h b p d e := by
        rw [← Finset.sum_mul]
        have hprod_out : ∏ p ∈ q_out.primeFactors, p = q_out := Nat.prod_primeFactors_of_squarefree hsq_out
        have hsum_u := sum_range_prod_ee_primes q_out.primeFactors
          (fun _ hp => Nat.prime_of_mem_primeFactors hp) b
          (fun p hp => hb_cop p (by rw [hpf_out] at hp; exact (mem_filter.mp hp).1))
        rw [hprod_out] at hsum_u
        rw [hsum_u]
        by_cases hemp : q_out.primeFactors = ∅
        · rw [if_pos hemp]
          have hqout1 : q_out = 1 := by rw [← hprod_out, hemp, Finset.prod_empty]
          have hqin_eq : q_in.primeFactors = q.primeFactors := by
            have hunion : q.primeFactors = q_in.primeFactors ∪ q_out.primeFactors := by
              rw [hpf_in, hpf_out]
              ext p; simp only [mem_union, mem_filter]; by_cases h : p ∣ L <;> simp [h]
            rw [hunion, hemp, union_empty]
          rw [hqout1, mul_one, hqin_eq]; ring
        · rw [if_neg hemp, zero_mul, mul_zero]
          obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hp0_f : p0 ∈ q.primeFactors ∧ ¬ p0 ∣ L := by rw [hpf_out] at hp0; exact mem_filter.mp hp0
          have hf0 : f1Loc h b p0 d e = 0 := by
            unfold f1Loc
            refine Finset.sum_eq_zero fun i _ => ?_
            have hnd : ¬ p0 ∣ Lf i := fun hi => hp0_f.2 (hi.trans (Finset.dvd_prod_of_mem Lf (mem_univ i)))
            rw [if_neg hnd]
          rw [Finset.prod_eq_zero hp0_f.1 hf0, mul_zero]
      -- Subtract main term from `hinner_split`
      have hfactor_eq : ((lam d * lam e : ℝ) : ℂ) * (∑ m ∈ S_m, ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))) -
            ((((t - M + 1 : ℕ) : ℝ) / (W : ℝ) : ℝ) : ℂ) *
              (((lam d * lam e / (∏ i : Fin K, (Lf i : ℝ)) : ℝ) : ℂ) * ∏ p ∈ q.primeFactors, f1Loc h b p d e) =
          ((lam d * lam e : ℝ) : ℂ) * (∏ p ∈ q_in.primeFactors, f1Loc h b p d e) *
            ∑ u ∈ Finset.range q_out,
              (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) *
                ((((Finset.Icc M t).filter (fun m => m % (W * L) = r_crt ∧ m % q_out = u)).card : ℝ) -
                  ((t - M + 1 : ℕ) : ℝ) / ((W * L * q_out : ℕ) : ℝ) : ℝ) := by
        have hcast_WL : ((((t - M + 1 : ℕ) : ℝ) / (W : ℝ) : ℝ) : ℂ) * ((lam d * lam e / (∏ i : Fin K, (Lf i : ℝ)) : ℝ) : ℂ) =
            ((lam d * lam e : ℝ) : ℂ) * ((((t - M + 1 : ℕ) : ℝ) / ((W * L : ℕ) : ℝ) : ℝ) : ℂ) := by
          have hLcast : (L : ℝ) = ∏ i : Fin K, (Lf i : ℝ) := by dsimp only [L]; rw [Nat.cast_prod]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1; rw [Nat.cast_mul, hLcast]; ring
        have h2 : ((((t - M + 1 : ℕ) : ℝ) / (W : ℝ) : ℝ) : ℂ) *
              (((lam d * lam e / (∏ i : Fin K, (Lf i : ℝ)) : ℝ) : ℂ) * ∏ p ∈ q.primeFactors, f1Loc h b p d e) =
            ((lam d * lam e : ℝ) : ℂ) * (∏ p ∈ q_in.primeFactors, f1Loc h b p d e) *
              ∑ u ∈ Finset.range q_out,
                (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) *
                  ((((t - M + 1 : ℕ) : ℝ) / ((W * L * q_out : ℕ) : ℝ) : ℝ) : ℂ) := by
          rw [← mul_assoc, hcast_WL, mul_assoc, ← hmain_eq, ← mul_assoc]
        rw [hinner_split, ← mul_assoc, h2, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        rw [← mul_sub, Complex.ofReal_sub, Complex.ofReal_natCast]
      rw [hfactor_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hlam_bd : |lam d| * |lam e| ≤ B_lam ^ 2 := by
        rw [sq]; exact mul_le_mul (hB d hd) (hB e he) (abs_nonneg _) hB_nn
      have hnorm_in : ‖∏ p ∈ q_in.primeFactors, f1Loc h b p d e‖ = 1 := by
        rw [norm_prod]
        refine Finset.prod_eq_one fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp_L : p ∣ L := by rw [hpf_in] at hp; exact (mem_filter.mp hp).2
        obtain ⟨i0, _, hi0⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hp_L
        unfold f1Loc
        rw [Finset.sum_eq_single i0]
        · rw [if_pos hi0, norm_ee]
        · intro i _ hne
          have hnd : ¬ p ∣ Lf i := fun hi => hpp.not_dvd_one ((hLf_pair i0 i hne.symm).gcd_eq_one ▸ Nat.dvd_gcd hi0 hi)
          rw [if_neg hnd]
        · intro h; exact absurd (mem_univ i0) h
      have hnorm_sum_u : ‖∑ u ∈ Finset.range q_out,
            (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) *
              ((((Finset.Icc M t).filter (fun m => m % (W * L) = r_crt ∧ m % q_out = u)).card : ℝ) -
                ((t - M + 1 : ℕ) : ℝ) / ((W * L * q_out : ℕ) : ℝ) : ℝ)‖ ≤ 2 * (q : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        have hper_u : ∀ u ∈ Finset.range q_out,
            ‖(∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) *
              ((((Finset.Icc M t).filter (fun m => m % (W * L) = r_crt ∧ m % q_out = u)).card : ℝ) -
                ((t - M + 1 : ℕ) : ℝ) / ((W * L * q_out : ℕ) : ℝ) : ℝ)‖ ≤ 2 := by
          intro u hu
          rw [norm_mul, norm_prod, Finset.prod_eq_one (fun _ _ => norm_ee _), one_mul, Complex.norm_real, Real.norm_eq_abs]
          have hu_lt := mem_range.mp hu
          set cr := Nat.chineseRemainder hcop_outWL.symm r_crt u
          set ru := cr.val % (W * L * q_out)
          have hru_lt : ru < W * L * q_out := Nat.mod_lt _ (Nat.mul_pos (Nat.mul_pos hW_pos hL_pos) hqout_pos)
          have hfilt_eq : (Finset.Icc M t).filter (fun m => m % (W * L) = r_crt ∧ m % q_out = u) =
              (Finset.Icc M t).filter (fun m => m % (W * L * q_out) = ru) := by
            ext m; simp only [mem_filter]
            refine and_congr_right fun _ => ?_
            have h1 : ru % (W * L) = r_crt := by
              rw [Nat.mod_mul_right_mod, cr.property.1, Nat.mod_eq_of_lt hr_lt]
            have h2 : ru % q_out = u := by
              rw [Nat.mod_mul_left_mod, cr.property.2, Nat.mod_eq_of_lt hu_lt]
            constructor
            · rintro ⟨hm1, hm2⟩
              have hme : m ≡ ru [MOD W * L * q_out] :=
                (Nat.modEq_and_modEq_iff_modEq_mul hcop_outWL.symm).mp
                  ⟨by change m % (W * L) = ru % (W * L); rw [hm1, h1],
                   by change m % q_out = ru % q_out; rw [hm2, h2]⟩
              change m % (W * L * q_out) = ru % (W * L * q_out) at hme
              rwa [Nat.mod_eq_of_lt hru_lt] at hme
            · intro hme
              exact ⟨by rw [← Nat.mod_mul_right_mod m (W * L) q_out, hme, h1],
                     by rw [← Nat.mod_mul_left_mod m (W * L) q_out, hme, h2]⟩
          rw [hfilt_eq]
          exact card_Icc_mod_approx_t (Nat.mul_pos (Nat.mul_pos hW_pos hL_pos) hqout_pos) hru_lt hM1 hMt
        refine (Finset.sum_le_sum hper_u).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hqout_le : (q_out : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q q_in
        linarith
      rw [hnorm_in, mul_one]
      have hcomb := mul_le_mul hlam_bd hnorm_sum_u (norm_nonneg _) (sq_nonneg B_lam)
      linarith [show B_lam ^ 2 * (2 * (q : ℝ)) = 2 * (q : ℝ) * B_lam ^ 2 by ring]
    · rw [if_neg hcross, mul_zero, sub_zero]
      -- Filter is empty since some `u ≠ w` fails coprimality
      push Not at hcross
      obtain ⟨u, w, huw, hnc⟩ := hcross
      have hemp : (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        have hml := (mem_filter.mp hm).2.2
        exact hnc (TZPS.coprime_of_dvd_shifted hinj hbd huw
          ((Nat.dvd_lcm_left _ _).trans (hml u)) ((Nat.dvd_lcm_right _ _).trans (hml w)) (hd' u).2.2.2)
      rw [hemp, Finset.sum_empty, mul_zero, norm_zero]
      positivity
  have hsum_le : (∑ d ∈ TupleBox K R W, ‖∑ e ∈ TupleBox K R W,
        (((lam d * lam e : ℝ) : ℂ) *
          (∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i),
            ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))) -
        ((((t - M + 1 : ℕ) : ℝ) / (W : ℝ) : ℝ) : ℂ) *
          (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
            ((lam d * lam e / (∏ i : Fin K, (Nat.lcm (d i) (e i) : ℝ)) : ℝ) : ℂ) *
              ∏ p ∈ q.primeFactors, f1Loc h b p d e
          else 0))‖) ≤ 2 * (q : ℝ) * ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 := by
    calc _ ≤ ∑ d ∈ TupleBox K R W, ∑ _e ∈ TupleBox K R W, (2 * (q : ℝ) * B_lam ^ 2) :=
          Finset.sum_le_sum fun d hd => (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => hper_de d hd e he)
      _ = ((TupleBox K R W).card : ℝ) * (((TupleBox K R W).card : ℝ) * (2 * (q : ℝ) * B_lam ^ 2)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by ring
  refine (Finset.sum_le_sum fun d _ => ?_).trans hsum_le
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

set_option maxHeartbeats 1200000 in
lemma S2_twisted_Icc_t_approx {K R D M t v q a_perp : ℕ} {h : Fin K → ℕ} {b : ℕ → ℕ} {C_grh B_lam : ℝ}
    (hinj : Function.Injective h) (hbd : ∀ i : Fin K, h i ≤ D)
    (hRM : R < M) (hM3 : 3 ≤ M) (hMt : M ≤ t) (ht2M : t ≤ 2 * M) (hhM : ∀ i : Fin K, h i ≤ M)
    (hv : v < TZPS.primorial D) (j : Fin K) (hv_cop : Nat.Coprime (v + h j) (TZPS.primorial D))
    (hq_sqf : Squarefree q) (hq_copW : Nat.Coprime q (TZPS.primorial D)) (hq_ltM : q < M)
    (hb_cop : ∀ p ∈ q.primeFactors, Nat.Coprime (b p) p)
    (hb_eq : ∀ m : ℕ, ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ)) = ∏ p ∈ q.primeFactors, ee (((b p : ℝ) * (m : ℝ)) / (p : ℝ)))
    (hC_grh : 0 < C_grh)
    (hgrh : ∀ q r X : ℕ, 0 < q → Nat.Coprime r q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = r % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (y : (Fin K → ℕ) → ℝ) (hy_supp : ∀ r, r ∉ TupleBox K R (TZPS.primorial D) → y r = 0)
    (hB_nn : 0 ≤ B_lam) (hB : ∀ d ∈ TupleBox K R (TZPS.primorial D), |lambdaOfY K R (TZPS.primorial D) y d| ≤ B_lam) :
    let W := TZPS.primorial D
    let lam := lambdaOfY K R W y
    ‖(∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
        (((∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j) : ℝ) : ℂ) *
          ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))) -
      ((((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ) : ℝ) : ℂ) * Q2Twisted K R W h b q j lam‖ ≤
      (q : ℝ) * ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 *
        (2 * C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (q : ℝ) * (M : ℝ))) ^ 2 +
          4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) := by
  classical
  intro W lam
  have hW_pos : 1 ≤ W := TZPS.primorial_pos D
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq_sqf.ne_zero
  set E_th : ℝ := 2 * C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (q : ℝ) * (M : ℝ))) ^ 2 +
    4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2
  have hEth_nn : 0 ≤ E_th := by dsimp only [E_th]; positivity
  -- Expand square and drop `d j ≠ 1 ∨ e j ≠ 1` (since `thetaPrime (m + h j) = 0` when `1 < d j ≤ R < M ≤ m + h j`)
  have hsq_exp : (∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
        (((∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j) : ℝ) : ℂ) *
          ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))) =
      ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
        ∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
          ((lam d * lam e : ℝ) : ℂ) *
            ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i),
              (thetaPrime (m + h j) : ℂ) * ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ)) := by
    have hred_m : ∀ m ∈ Finset.Icc M t,
        (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) * thetaPrime (m + h j) =
        (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1), if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) *
          thetaPrime (m + h j) := fun m hm => by
      have hmM : M ≤ m := (mem_Icc.mp hm).1
      by_cases hp : (m + h j).Prime
      · congr 1
        symm
        refine Finset.sum_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun d hd hnd => ?_
        by_cases htb : d ∈ TupleBox K R W
        · have hdj_ne1 : d j ≠ 1 := fun h1 => hnd (mem_filter.mpr ⟨htb, h1⟩)
          have hd' := mem_SqfTupleBox_iff.mp (mem_filter.mp htb).1
          have hnot_dvd : ¬ (∀ i : Fin K, d i ∣ m + h i) := fun hall => by
            rcases hp.eq_one_or_self_of_dvd (d j) (hall j) with h1 | heq
            · exact hdj_ne1 h1
            · have : d j ≤ R := (hd' j).2.1; omega
          simp [hnot_dvd]
        · have h0 : lam d = 0 := TZPS.lambdaOfY_eq_zero_of_not_TupleBox y hy_supp htb
          simp [h0]
      · simp [thetaPrime, hp]
    calc _ = ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
            ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
              ∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
                ((lam d * lam e : ℝ) : ℂ) *
                  (if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i then
                    (thetaPrime (m + h j) : ℂ) * ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))
                  else 0) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmI := (mem_filter.mp hm).1
          have hsq' : (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j) =
              (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1), if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 *
                thetaPrime (m + h j) := by
            by_cases hp : (m + h j).Prime
            · have hpos : thetaPrime (m + h j) ≠ 0 := by
                unfold thetaPrime; rw [if_pos hp]; exact (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
              have h1 := mul_right_cancel₀ hpos (hred_m m hmI)
              rw [h1]
            · simp [thetaPrime, hp]
          rw [hsq', sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_mul]
          simp_rw [Finset.sum_mul]
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hd : ∀ i : Fin K, d i ∣ m + h i
          · by_cases he : ∀ i : Fin K, e i ∣ m + h i
            · have hl : ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i := fun i => Nat.lcm_dvd (hd i) (he i)
              rw [if_pos hd, if_pos he, if_pos hl]; push_cast; ring
            · have hl : ¬ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i := fun h1 =>
                he fun i => (Nat.dvd_lcm_right _ _).trans (h1 i)
              simp [hd, he, hl]
          · have hl : ¬ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i := fun h1 =>
              hd fun i => (Nat.dvd_lcm_left _ _).trans (h1 i)
            simp [hd, hl]
      _ = ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
            ∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
              ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
                ((lam d * lam e : ℝ) : ℂ) *
                  (if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i then
                    (thetaPrime (m + h j) : ℂ) * ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))
                  else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
  rw [hsq_exp]
  unfold Q2Twisted
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hper_de : ∀ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
      ∀ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
      ‖((lam d * lam e : ℝ) : ℂ) *
          (∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i),
            (thetaPrime (m + h j) : ℂ) * ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))) -
        ((((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ) : ℝ) : ℂ) *
          (if ∀ u w : Fin K, u ≠ w → Nat.Coprime (d u) (e w) then
            ((lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) : ℝ) : ℂ) *
              ∏ p ∈ q.primeFactors, f2Loc h b j p d e
          else 0)‖ ≤ (q : ℝ) * B_lam ^ 2 * E_th := by
    intro d hd_f e he_f
    have hd := (mem_filter.mp hd_f).1
    have he := (mem_filter.mp he_f).1
    have hdj : d j = 1 := (mem_filter.mp hd_f).2
    have hej : e j = 1 := (mem_filter.mp he_f).2
    have hd' := mem_SqfTupleBox_iff.mp (mem_filter.mp hd).1
    have he' := mem_SqfTupleBox_iff.mp (mem_filter.mp he).1
    have hd_pair := pairwise_coprime_of_squarefree_prod (mem_filter.mp hd).2.1
    have he_pair := pairwise_coprime_of_squarefree_prod (mem_filter.mp he).2.1
    by_cases hcross : ∀ u w : Fin K, u ≠ w → Nat.Coprime (d u) (e w)
    · rw [if_pos hcross]
      set Lf : Fin K → ℕ := fun i => Nat.lcm (d i) (e i)
      set L : ℕ := ∏ i : Fin K, Lf i
      have hLf_j : Lf j = 1 := by dsimp only [Lf]; rw [hdj, hej]; simp
      have hLf_pos : ∀ i : Fin K, 1 ≤ Lf i := fun i =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by have := (hd' i).1; omega) (by have := (he' i).1; omega))
      have hLf_pair : ∀ i k : Fin K, i ≠ k → Nat.Coprime (Lf i) (Lf k) := fun i k hik =>
        (((hd_pair i k hik).mul_right (hcross i k hik)).mul_left
          ((hcross k i hik.symm).symm.mul_right (he_pair i k hik))).coprime_dvd_left
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) |>.coprime_dvd_right
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      have hLf_copW : ∀ i : Fin K, Nat.Coprime (Lf i) W := fun i =>
        ((hd' i).2.2.2.mul_left (he' i).2.2.2).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      have hL_pos : 1 ≤ L := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (by have := hLf_pos i; omega))
      have hL_copW : Nat.Coprime L W := Nat.Coprime.prod_left fun i _ => hLf_copW i
      have hL_le_R2 : L ≤ R * R := by
        have h1 : L ∣ (∏ i : Fin K, d i) * ∏ i : Fin K, e i := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_dvd_prod_of_dvd Lf (fun i => d i * e i) fun i _ =>
            Nat.lcm_dvd_mul (d i) (e i)
        have hpos_de : 0 < (∏ i : Fin K, d i) * ∏ i : Fin K, e i :=
          Nat.mul_pos (Finset.prod_pos fun i _ => (hd' i).1) (Finset.prod_pos fun i _ => (he' i).1)
        exact (Nat.le_of_dvd hpos_de h1).trans (Nat.mul_le_mul (mem_filter.mp hd).2.2 (mem_filter.mp he).2.2)
      have hv_mod : v % W = v := Nat.mod_eq_of_lt hv
      obtain ⟨r_crt, hr_lt, hr_iff0⟩ := TZPS.crt_shifted_system hW_pos v h Lf hLf_pos hLf_copW hLf_pair
      have hr_iff : ∀ m : ℕ, (m % W = v ∧ ∀ i : Fin K, Lf i ∣ m + h i) ↔ m % (W * L) = r_crt := fun m => by
        rw [← hv_mod]; exact hr_iff0 m
      have hrcrt_copWL : Nat.Coprime (r_crt + h j) (W * L) := by
        have hr_props := (hr_iff0 r_crt).mpr (Nat.mod_eq_of_lt hr_lt)
        exact coprime_crt_shift_of_lcm hinj hbd hv_cop hLf_j hLf_copW hr_props.1 hr_props.2
      -- Split `q = q_in * q_out`
      set q_in := Nat.gcd q L
      set q_out := q / q_in
      obtain ⟨hq_mul, hcop_io, hcop_outL, hsq_in, hsq_out, hpf_in, hpf_out⟩ :=
        prod_dvd_of_squarefree_primeFactors (L := L) hq_sqf
      have hqout_pos : 1 ≤ q_out := Nat.pos_of_ne_zero hsq_out.ne_zero
      have hcop_outW : Nat.Coprime q_out W := hq_copW.coprime_dvd_left (hq_mul ▸ dvd_mul_left q_out q_in)
      have hcop_outWL : Nat.Coprime q_out (W * L) := hcop_outW.mul_right hcop_outL
      -- For every `m` with `∀ i, Lf i ∣ m + h i`, evaluate `q_in` factor
      have hprod_split : ∀ m : ℕ, (∀ i : Fin K, Lf i ∣ m + h i) →
          ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ)) =
            (∏ p ∈ q_in.primeFactors, f2Loc h b j p d e) *
            (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (m : ℝ)) / (p : ℝ))) := by
        intro m hm
        rw [hb_eq m]
        have hdisj : Disjoint q_in.primeFactors q_out.primeFactors := by
          rw [hpf_in, hpf_out]; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : q.primeFactors = q_in.primeFactors ∪ q_out.primeFactors := by
          rw [hpf_in, hpf_out]
          ext p; simp only [mem_union, mem_filter]; by_cases h : p ∣ L <;> simp [h]
        rw [hunion, Finset.prod_union hdisj]
        congr 1
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp_L : p ∣ L := by rw [hpf_in] at hp; exact (mem_filter.mp hp).2
        obtain ⟨i0, _, hi0⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hp_L
        have hi0_ne : i0 ≠ j := fun heq => hpp.not_dvd_one (hLf_j ▸ heq ▸ hi0)
        unfold f2Loc
        rw [Finset.sum_eq_single i0]
        · rw [if_pos hi0, add_sub_cancel]
          exact ee_of_dvd_add hpp.one_le (hi0.trans (hm i0))
        · intro i _ hne
          have hnd : ¬ p ∣ Lf i := fun hi => hpp.not_dvd_one ((hLf_pair i0 i hne.symm).gcd_eq_one ▸ Nat.dvd_gcd hi0 hi)
          rw [if_neg hnd]
        · intro h; exact absurd (mem_erase.mpr ⟨hi0_ne, mem_univ i0⟩) h
      -- Split inner sum over `u = m % q_out ∈ (range q_out).filter (fun u => Coprime (u + h j) q_out)`
      set S_m := (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Lf i ∣ m + h i)
      set U_cop := (Finset.range q_out).filter (fun u => Nat.Coprime (u + h j) q_out)
      have hinner_split : (∑ m ∈ S_m, (thetaPrime (m + h j) : ℂ) * ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))) =
          (∏ p ∈ q_in.primeFactors, f2Loc h b j p d e) *
            ∑ u ∈ U_cop,
              (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) *
                ((∑ m ∈ (Finset.Icc M t).filter (fun m => m % (W * L) = r_crt ∧ m % q_out = u), thetaPrime (m + h j) : ℝ) : ℂ) := by
        have h1 : (∑ m ∈ S_m, (thetaPrime (m + h j) : ℂ) * ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))) =
            (∏ p ∈ q_in.primeFactors, f2Loc h b j p d e) *
              ∑ m ∈ S_m, (thetaPrime (m + h j) : ℂ) * ∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (m : ℝ)) / (p : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hprod_split m (mem_filter.mp hm).2.2]; ring
        rw [h1]; congr 1
        have hfib := (Finset.sum_fiberwise_of_maps_to (s := S_m) (t := Finset.range q_out) (g := fun m => m % q_out)
          (fun m _ => mem_range.mpr (Nat.mod_lt m hqout_pos))
          (fun m => (thetaPrime (m + h j) : ℂ) * ∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (m : ℝ)) / (p : ℝ)))).symm
        rw [hfib]
        have hdrop : (∑ u ∈ Finset.range q_out, ∑ m ∈ S_m.filter (fun m => m % q_out = u),
              (thetaPrime (m + h j) : ℂ) * ∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (m : ℝ)) / (p : ℝ))) =
            ∑ u ∈ U_cop, ∑ m ∈ S_m.filter (fun m => m % q_out = u),
              (thetaPrime (m + h j) : ℂ) * ∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (m : ℝ)) / (p : ℝ)) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnu => ?_
          have hnc : ¬ Nat.Coprime (u + h j) q_out := fun hc => hnu (mem_filter.mpr ⟨hu, hc⟩)
          refine Finset.sum_eq_zero fun m hm => ?_
          have hmI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1
          have hmu : m % q_out = u := (mem_filter.mp hm).2
          have hnc_m : ¬ Nat.Coprime (m + h j) q_out := fun hc => hnc (by
            have hmod : (u + h j) ≡ (m + h j) [MOD q_out] := (hmu ▸ Nat.mod_modEq m q_out).add_right (h j)
            rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]; exact hc.gcd_eq_one)
          have hnotp : ¬ (m + h j).Prime := fun hp => by
            have hg_ne1 : Nat.gcd (m + h j) q_out ≠ 1 := fun h1 => hnc_m (Nat.coprime_iff_gcd_eq_one.mpr h1)
            set p0 := (Nat.gcd (m + h j) q_out).minFac
            have hp0 : p0.Prime := Nat.minFac_prime hg_ne1
            have hp0_m : p0 ∣ m + h j := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
            have hp0_q : p0 ∣ q_out := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
            rcases hp.eq_one_or_self_of_dvd p0 hp0_m with h1 | heq
            · exact hp0.ne_one h1
            · have hp0_le : p0 ≤ q := (Nat.le_of_dvd hqout_pos hp0_q).trans (Nat.div_le_self q q_in)
              omega
          simp [thetaPrime, hnotp]
        rw [hdrop]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hset : S_m.filter (fun m => m % q_out = u) =
            (Finset.Icc M t).filter (fun m => m % (W * L) = r_crt ∧ m % q_out = u) := by
          ext m; simp only [S_m, mem_filter, hr_iff m, and_assoc]
        rw [hset]
        have hconst : ∀ m ∈ (Finset.Icc M t).filter (fun m => m % (W * L) = r_crt ∧ m % q_out = u),
            (thetaPrime (m + h j) : ℂ) * (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (m : ℝ)) / (p : ℝ))) =
            (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) * (thetaPrime (m + h j) : ℂ) := fun m hm => by
          rw [mul_comm]
          refine congrArg (· * (thetaPrime (m + h j) : ℂ)) ?_
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp_dvd := Nat.dvd_of_mem_primeFactors hp
          have hm_u : m % q_out = u := (mem_filter.mp hm).2.2
          exact ee_mod_eq hpp.one_le (by rw [← hm_u, Nat.mod_mod_of_dvd m hp_dvd])
        rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, Complex.ofReal_sum]
      -- Evaluate the main term
      have htot_L : L.totient = ∏ i : Fin K, (Lf i).totient := by
        dsimp only [L]
        have hprod_tot : ∀ (s : Finset (Fin K)), (∀ i ∈ s, ∀ k ∈ s, i ≠ k → Nat.Coprime (Lf i) (Lf k)) →
            (∏ i ∈ s, Lf i).totient = ∏ i ∈ s, (Lf i).totient := fun s => by
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hpc
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have hcop_a : Nat.Coprime (Lf a) (∏ i ∈ s, Lf i) :=
              Nat.Coprime.prod_right fun i hi => hpc a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
            rw [Nat.totient_mul hcop_a, ih fun i hi k hk hik => hpc i (mem_insert_of_mem hi) k (mem_insert_of_mem hk) hik]
        exact hprod_tot Finset.univ fun i _ k _ hik => hLf_pair i k hik
      have htot_WLq : (W * L * q_out).totient = W.totient * L.totient * q_out.totient := by
        rw [Nat.totient_mul hcop_outWL.symm, Nat.totient_mul hL_copW.symm]
      have hmain_eq : (∏ p ∈ q_in.primeFactors, f2Loc h b j p d e) *
            ∑ u ∈ U_cop,
              (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) *
                ((((t - M + 1 : ℕ) : ℝ) / ((W * L * q_out).totient : ℝ) : ℝ) : ℂ) =
          ((((t - M + 1 : ℕ) : ℝ) / ((W.totient : ℝ) * (L.totient : ℝ)) : ℝ) : ℂ) *
            ∏ p ∈ q.primeFactors, f2Loc h b j p d e := by
        rw [← Finset.sum_mul]
        have hprod_out : ∏ p ∈ q_out.primeFactors, p = q_out := Nat.prod_primeFactors_of_squarefree hsq_out
        have hsum_u := sum_range_coprime_prod_ee_primes q_out.primeFactors
          (fun _ hp => Nat.prime_of_mem_primeFactors hp) b
          (fun p hp => hb_cop p (by rw [hpf_out] at hp; exact (mem_filter.mp hp).1)) (h j)
        rw [hprod_out] at hsum_u
        change (∏ p ∈ q_in.primeFactors, f2Loc h b j p d e) *
            ((∑ u ∈ U_cop, ∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) *
              ((((t - M + 1 : ℕ) : ℝ) / ((W * L * q_out).totient : ℝ) : ℝ) : ℂ)) = _
        rw [hsum_u]
        have hqout_tot : (q_out.totient : ℂ) = ∏ p ∈ q_out.primeFactors, (((p : ℝ) - 1 : ℝ) : ℂ) := by
          have h1 : q_out.totient = ∏ p ∈ q_out.primeFactors, (p - 1) := by
            conv_lhs => rw [← hprod_out]
            have hind : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := fun S => by
              induction S using Finset.induction_on with
              | empty => intro _; simp
              | insert p S hpS ih =>
                intro hS
                have hpp := hS p (mem_insert_self p S)
                have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
                rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
                have hcop : Nat.Coprime p (∏ r ∈ S, r) := Nat.Coprime.prod_right fun r hr =>
                  (Nat.coprime_primes hpp (hS' r hr)).mpr (fun heq => hpS (heq ▸ hr))
                rw [Nat.totient_mul hcop, Nat.totient_prime hpp, ih hS']
            exact hind q_out.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
          rw [h1, Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          rw [Nat.cast_sub hpp.one_le, Nat.cast_one, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one]
        have hdisj : Disjoint q_in.primeFactors q_out.primeFactors := by
          rw [hpf_in, hpf_out]; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : q.primeFactors = q_in.primeFactors ∪ q_out.primeFactors := by
          rw [hpf_in, hpf_out]
          ext p; simp only [mem_union, mem_filter]; by_cases h : p ∣ L <;> simp [h]
        have hf2_out : ∀ p ∈ q_out.primeFactors, f2Loc h b j p d e = alphaLoc h b j p := fun p hp => by
          have hnp_L : ¬ p ∣ L := by rw [hpf_out] at hp; exact (mem_filter.mp hp).2
          unfold f2Loc
          have hsum0 : (∑ i ∈ Finset.univ.erase j,
              if p ∣ Lf i then ee (-((b p : ℝ) * (h i : ℝ)) / (p : ℝ)) - alphaLoc h b j p else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => if_neg fun hi => hnp_L (hi.trans (Finset.dvd_prod_of_mem Lf (mem_univ i)))
          rw [hsum0, add_zero]
        have hprod_alpha : (∏ p ∈ q_out.primeFactors, (-ee (-((b p : ℝ) * (h j : ℝ)) / (p : ℝ)))) / (q_out.totient : ℂ) =
            ∏ p ∈ q_out.primeFactors, f2Loc h b j p d e := by
          rw [hqout_tot, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [hf2_out p hp]; rfl
        rw [htot_WLq, hunion, Finset.prod_union hdisj, ← hprod_alpha]
        have hdiv_eq : ((((t - M + 1 : ℕ) : ℝ) / ((W.totient * L.totient * q_out.totient : ℕ) : ℝ) : ℝ) : ℂ) =
            ((((t - M + 1 : ℕ) : ℝ) / ((W.totient : ℝ) * (L.totient : ℝ)) : ℝ) : ℂ) / (q_out.totient : ℂ) := by
          rw [← Complex.ofReal_natCast q_out.totient, ← Complex.ofReal_div]
          congr 1; rw [Nat.cast_mul, Nat.cast_mul, div_div]
        rw [hdiv_eq]; ring
      -- Subtract main term from `hinner_split`
      have hfactor_eq : ((lam d * lam e : ℝ) : ℂ) *
            (∑ m ∈ S_m, (thetaPrime (m + h j) : ℂ) * ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))) -
          ((((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ) : ℝ) : ℂ) *
            (((lam d * lam e / (∏ i : Fin K, ((Lf i).totient : ℝ)) : ℝ) : ℂ) *
              ∏ p ∈ q.primeFactors, f2Loc h b j p d e) =
          ((lam d * lam e : ℝ) : ℂ) * (∏ p ∈ q_in.primeFactors, f2Loc h b j p d e) *
            ∑ u ∈ U_cop,
              (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) *
                (((∑ m ∈ (Finset.Icc M t).filter (fun m => m % (W * L) = r_crt ∧ m % q_out = u), thetaPrime (m + h j)) -
                  ((t - M + 1 : ℕ) : ℝ) / ((W * L * q_out).totient : ℝ) : ℝ) : ℂ) := by
        have hLtot_R : (L.totient : ℝ) = ∏ i : Fin K, ((Lf i).totient : ℝ) := by rw [htot_L, Nat.cast_prod]
        have hcast_WL : ((((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ) : ℝ) : ℂ) *
              ((lam d * lam e / (∏ i : Fin K, ((Lf i).totient : ℝ)) : ℝ) : ℂ) =
            ((lam d * lam e : ℝ) : ℂ) *
              ((((t - M + 1 : ℕ) : ℝ) / ((W.totient : ℝ) * (L.totient : ℝ)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1; rw [hLtot_R]; ring
        have h2 : ((((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ) : ℝ) : ℂ) *
              (((lam d * lam e / (∏ i : Fin K, ((Lf i).totient : ℝ)) : ℝ) : ℂ) *
                ∏ p ∈ q.primeFactors, f2Loc h b j p d e) =
            ((lam d * lam e : ℝ) : ℂ) * (∏ p ∈ q_in.primeFactors, f2Loc h b j p d e) *
              ∑ u ∈ U_cop,
                (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) *
                  ((((t - M + 1 : ℕ) : ℝ) / ((W * L * q_out).totient : ℝ) : ℝ) : ℂ) := by
          rw [← mul_assoc, hcast_WL, mul_assoc, ← hmain_eq, ← mul_assoc]
        rw [hinner_split, ← mul_assoc, h2, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        rw [← mul_sub, Complex.ofReal_sub]
      rw [hfactor_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hlam_bd : |lam d| * |lam e| ≤ B_lam ^ 2 := by
        rw [sq]; exact mul_le_mul (hB d hd) (hB e he) (abs_nonneg _) hB_nn
      have hnorm_in : ‖∏ p ∈ q_in.primeFactors, f2Loc h b j p d e‖ = 1 := by
        rw [norm_prod]
        refine Finset.prod_eq_one fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp_L : p ∣ L := by rw [hpf_in] at hp; exact (mem_filter.mp hp).2
        obtain ⟨i0, _, hi0⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hp_L
        have hi0_ne : i0 ≠ j := fun heq => hpp.not_dvd_one (hLf_j ▸ heq ▸ hi0)
        unfold f2Loc
        rw [Finset.sum_eq_single i0]
        · rw [if_pos hi0, add_sub_cancel, norm_ee]
        · intro i _ hne
          have hnd : ¬ p ∣ Lf i := fun hi => hpp.not_dvd_one ((hLf_pair i0 i hne.symm).gcd_eq_one ▸ Nat.dvd_gcd hi0 hi)
          rw [if_neg hnd]
        · intro h; exact absurd (mem_erase.mpr ⟨hi0_ne, mem_univ i0⟩) h
      have hnorm_sum_u : ‖∑ u ∈ U_cop,
            (∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) *
              (((∑ m ∈ (Finset.Icc M t).filter (fun m => m % (W * L) = r_crt ∧ m % q_out = u), thetaPrime (m + h j)) -
                ((t - M + 1 : ℕ) : ℝ) / ((W * L * q_out).totient : ℝ) : ℝ) : ℂ)‖ ≤ (q : ℝ) * E_th := by
        refine (norm_sum_le _ _).trans ?_
        have hper_u : ∀ u ∈ U_cop,
            ‖(∏ p ∈ q_out.primeFactors, ee (((b p : ℝ) * (u : ℝ)) / (p : ℝ))) *
              (((∑ m ∈ (Finset.Icc M t).filter (fun m => m % (W * L) = r_crt ∧ m % q_out = u), thetaPrime (m + h j)) -
                ((t - M + 1 : ℕ) : ℝ) / ((W * L * q_out).totient : ℝ) : ℝ) : ℂ)‖ ≤ E_th := by
          intro u hu
          rw [norm_mul, norm_prod, Finset.prod_eq_one (fun _ _ => norm_ee _), one_mul, Complex.norm_real, Real.norm_eq_abs]
          have hu_lt := mem_range.mp (mem_filter.mp hu).1
          have hu_cop := (mem_filter.mp hu).2
          set Q' := W * L * q_out
          have hQ'_pos : 1 ≤ Q' := Nat.mul_pos (Nat.mul_pos hW_pos hL_pos) hqout_pos
          set cr := Nat.chineseRemainder hcop_outWL.symm r_crt u
          set ru := cr.val % Q'
          have hru_lt : ru < Q' := Nat.mod_lt _ hQ'_pos
          have hru_WL : ru % (W * L) = r_crt := by
            rw [Nat.mod_mul_right_mod, cr.property.1, Nat.mod_eq_of_lt hr_lt]
          have hru_q : ru % q_out = u := by
            rw [Nat.mod_mul_left_mod, cr.property.2, Nat.mod_eq_of_lt hu_lt]
          have hru_cop : Nat.Coprime (ru + h j) Q' := by
            have h1 : Nat.Coprime (ru + h j) (W * L) := by
              have hmod : (ru + h j) ≡ (r_crt + h j) [MOD W * L] :=
                (show ru ≡ r_crt [MOD W * L] by change ru % (W * L) = r_crt % (W * L); rw [hru_WL, Nat.mod_eq_of_lt hr_lt]).add_right (h j)
              rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]; exact hrcrt_copWL.gcd_eq_one
            have h2 : Nat.Coprime (ru + h j) q_out := by
              have hmod : (ru + h j) ≡ (u + h j) [MOD q_out] :=
                (show ru ≡ u [MOD q_out] by change ru % q_out = u % q_out; rw [hru_q, Nat.mod_eq_of_lt hu_lt]).add_right (h j)
              rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]; exact hu_cop.gcd_eq_one
            exact h1.mul_right h2
          have hfilt_eq : (Finset.Icc M t).filter (fun m => m % (W * L) = r_crt ∧ m % q_out = u) =
              (Finset.Icc M t).filter (fun m => (m + h j) % Q' = (ru + h j) % Q') := by
            ext m; simp only [mem_filter]
            refine and_congr_right fun _ => ?_
            have hiff_m : (m % (W * L) = r_crt ∧ m % q_out = u) ↔ m % Q' = ru := by
              constructor
              · rintro ⟨hm1, hm2⟩
                have hme : m ≡ ru [MOD Q'] := (Nat.modEq_and_modEq_iff_modEq_mul hcop_outWL.symm).mp
                  ⟨by change m % (W * L) = ru % (W * L); rw [hm1, hru_WL],
                   by change m % q_out = ru % q_out; rw [hm2, hru_q]⟩
                change m % Q' = ru % Q' at hme
                rwa [Nat.mod_eq_of_lt hru_lt] at hme
              · intro hme
                exact ⟨by rw [← Nat.mod_mul_right_mod m (W * L) q_out, hme, hru_WL],
                       by rw [← Nat.mod_mul_left_mod m (W * L) q_out, hme, hru_q]⟩
            rw [hiff_m]
            constructor
            · intro hme
              calc (m + h j) % Q' = (m % Q' + h j % Q') % Q' := Nat.add_mod _ _ _
                _ = (ru % Q' + h j % Q') % Q' := by rw [hme, Nat.mod_eq_of_lt hru_lt]
                _ = (ru + h j) % Q' := (Nat.add_mod _ _ _).symm
            · intro hadd
              have hme : m + h j ≡ ru + h j [MOD Q'] := hadd
              have hmc : m ≡ ru [MOD Q'] := Nat.ModEq.add_right_cancel' (h j) hme
              change m % Q' = ru % Q' at hmc
              rwa [Nat.mod_eq_of_lt hru_lt] at hmc
          rw [hfilt_eq]
          have hth := sum_thetaPrime_Icc_mod_approx_t hQ'_pos hru_cop hM3 hMt ht2M (hhM j) hC_grh hgrh
          refine hth.trans ?_
          have hQ'_le : (Q' : ℝ) ≤ (W : ℝ) * (R : ℝ) ^ 2 * (q : ℝ) := by
            have h1 : Q' ≤ W * (R * R) * q :=
              Nat.mul_le_mul (Nat.mul_le_mul_left W hL_le_R2) (Nat.div_le_self q q_in)
            have h1R : (Q' : ℝ) ≤ ((W * (R * R) * q : ℕ) : ℝ) := by exact_mod_cast h1
            refine h1R.trans_eq ?_; push_cast; ring
          have hlog_le : Real.log (6 * (Q' : ℝ) * (M : ℝ)) ≤
              Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (q : ℝ) * (M : ℝ)) := by
            refine Real.log_le_log (by positivity) ?_
            have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
            nlinarith [hQ'_le, hM_nn]
          have hlog_nn : 0 ≤ Real.log (6 * (Q' : ℝ) * (M : ℝ)) := by
            refine Real.log_nonneg ?_
            have h1 : (1 : ℝ) ≤ (Q' : ℝ) := by exact_mod_cast hQ'_pos
            have h2 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
            nlinarith
          have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
          dsimp only [E_th]
          have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * C_grh * Real.sqrt (3 * (M : ℝ)))
          linarith
        refine (Finset.sum_le_sum hper_u).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (U_cop.card : ℝ) ≤ (q : ℝ) := by
          have h1 : U_cop.card ≤ q_out := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
          exact_mod_cast h1.trans (Nat.div_le_self q q_in)
        exact mul_le_mul_of_nonneg_right hcard hEth_nn
      rw [hnorm_in, mul_one]
      have hcomb := mul_le_mul hlam_bd hnorm_sum_u (norm_nonneg _) (sq_nonneg B_lam)
      linarith [show B_lam ^ 2 * ((q : ℝ) * E_th) = (q : ℝ) * B_lam ^ 2 * E_th by ring]
    · rw [if_neg hcross, mul_zero, sub_zero]
      push Not at hcross
      obtain ⟨u, w, huw, hnc⟩ := hcross
      have hemp : (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        have hml := (mem_filter.mp hm).2.2
        exact hnc (TZPS.coprime_of_dvd_shifted hinj hbd huw
          ((Nat.dvd_lcm_left _ _).trans (hml u)) ((Nat.dvd_lcm_right _ _).trans (hml w)) (hd' u).2.2.2)
      rw [hemp, Finset.sum_empty, mul_zero, norm_zero]
      positivity
  have hsum_le : (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
        ‖∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
          (((lam d * lam e : ℝ) : ℂ) *
            (∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i),
              (thetaPrime (m + h j) : ℂ) * ee (((a_perp : ℝ) * (m : ℝ)) / (q : ℝ))) -
          ((((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ) : ℝ) : ℂ) *
            (if ∀ u w : Fin K, u ≠ w → Nat.Coprime (d u) (e w) then
              ((lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) : ℝ) : ℂ) *
                ∏ p ∈ q.primeFactors, f2Loc h b j p d e
            else 0))‖) ≤ (q : ℝ) * ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 * E_th := by
    have hcard_le : (((TupleBox K R W).filter (fun d => d j = 1)).card : ℝ) ≤ ((TupleBox K R W).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc _ ≤ ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
            ∑ _e ∈ (TupleBox K R W).filter (fun e => e j = 1), ((q : ℝ) * B_lam ^ 2 * E_th) :=
          Finset.sum_le_sum fun d hd => (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => hper_de d hd e he)
      _ = (((TupleBox K R W).filter (fun d => d j = 1)).card : ℝ) ^ 2 * ((q : ℝ) * B_lam ^ 2 * E_th) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((TupleBox K R W).card : ℝ) ^ 2 * ((q : ℝ) * B_lam ^ 2 * E_th) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun d _ => ?_).trans hsum_le
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

/-! ### Part 3: Coefficient norm bounds for `Q1Twisted` and `Q2Twisted` via `abs_Q1Div_le` / `abs_Q2Div_le` -/

lemma prod_primes_dvd_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    (∏ p ∈ S, p) ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hpp := hS p (mem_insert_self p S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    have hcop : Nat.Coprime p (∏ r ∈ S, r) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hpp (hS' r hr)).mpr (fun heq => hpS (heq ▸ hr))
    rw [Finset.prod_insert hpS]
    constructor
    · intro hdvd r hr
      rcases mem_insert.mp hr with rfl | hrS
      · exact (dvd_mul_right r _).trans hdvd
      · exact ((ih hS').mp ((dvd_mul_left _ p).trans hdvd)) r hrS
    · intro hall
      exact hcop.mul_dvd_of_dvd_of_dvd (hall p (mem_insert_self p S))
        ((ih hS').mpr fun r hr => hall r (mem_insert_of_mem hr))

lemma lcm_prod_subset_primes {S A B : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hA : A ⊆ S) (hB : B ⊆ S) :
    Nat.lcm (∏ p ∈ A, p) (∏ p ∈ B, p) = ∏ p ∈ A ∪ B, p := by
  classical
  have hsq_union : Squarefree (∏ p ∈ A ∪ B, p) := by
    have hind : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := fun T => by
      induction T using Finset.induction_on with
      | empty => intro _; simp [squarefree_one]
      | insert p T hpT ih =>
        intro hT
        have hpp := hT p (mem_insert_self p T)
        have hT' : ∀ r ∈ T, r.Prime := fun r hr => hT r (mem_insert_of_mem hr)
        rw [Finset.prod_insert hpT]
        exact Nat.squarefree_mul_iff.mpr
          ⟨Nat.Coprime.prod_right fun r hr => (Nat.coprime_primes hpp (hT' r hr)).mpr (fun h => hpT (h ▸ hr)),
           hpp.squarefree, ih hT'⟩
    exact hind (A ∪ B) fun p hp => hS p (Finset.union_subset hA hB hp)
  have h1 : Nat.lcm (∏ p ∈ A, p) (∏ p ∈ B, p) ∣ ∏ p ∈ A ∪ B, p :=
    Nat.lcm_dvd (Finset.prod_dvd_prod_of_subset A (A ∪ B) (fun p => p) Finset.subset_union_left)
      (Finset.prod_dvd_prod_of_subset B (A ∪ B) (fun p => p) Finset.subset_union_right)
  have h2 : (∏ p ∈ A ∪ B, p) ∣ Nat.lcm (∏ p ∈ A, p) (∏ p ∈ B, p) := by
    rw [prod_primes_dvd_iff (fun p hp => hS p (Finset.union_subset hA hB hp))]
    intro p hp
    rcases mem_union.mp hp with hpA | hpB
    · exact (Finset.dvd_prod_of_mem (fun x => x) hpA).trans (Nat.dvd_lcm_left _ _)
    · exact (Finset.dvd_prod_of_mem (fun x => x) hpB).trans (Nat.dvd_lcm_right _ _)
  exact Nat.dvd_antisymm h1 h2


end AkenoGap
