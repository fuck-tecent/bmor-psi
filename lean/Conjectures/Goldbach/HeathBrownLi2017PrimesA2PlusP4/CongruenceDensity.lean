import Mathlib

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

/-- Number of solutions u in ZMod d to u^2 + 1 = 0 (defined as 0 for d = 0). -/
noncomputable def rho (d : ℕ) : ℕ :=
  if _h : d = 0 then 0
  else
    letI : NeZero d := ⟨_h⟩
    (Finset.univ.filter (fun u : ZMod d => u ^ 2 + 1 = 0)).card

/-- Number of solutions u in ZMod d to u^2 + c^2 = 0 (defined as 0 for d = 0). -/
noncomputable def rhoShift (c d : ℕ) : ℕ :=
  if _h : d = 0 then 0
  else
    letI : NeZero d := ⟨_h⟩
    (Finset.univ.filter (fun u : ZMod d => u ^ 2 + (c : ZMod d) ^ 2 = 0)).card

/-- Number of k in [1, M] with d dividing (2 * k)^2 + c^2. -/
noncomputable def countEvenCong (c d M : ℕ) : ℕ :=
  ((Finset.Icc 1 M).filter (fun k => d ∣ (2 * k) ^ 2 + c ^ 2)).card

lemma rho_zero : rho 0 = 0 := by
  simp [rho]

lemma rho_eq_card {d : ℕ} [NeZero d] :
    rho d = (Finset.univ.filter (fun u : ZMod d => u ^ 2 + 1 = 0)).card := by
  have hd : d ≠ 0 := NeZero.ne d
  simp [rho, hd]

lemma rhoShift_eq_card (c : ℕ) {d : ℕ} [NeZero d] :
    rhoShift c d = (Finset.univ.filter (fun u : ZMod d => u ^ 2 + (c : ZMod d) ^ 2 = 0)).card := by
  have hd : d ≠ 0 := NeZero.ne d
  simp [rhoShift, hd]

lemma rho_one : rho 1 = 1 := by
  rw [rho_eq_card]
  decide

lemma rho_two : rho 2 = 1 := by
  rw [rho_eq_card]
  decide

/-- When gcd(c, d) = 1, the number of roots of u^2 + c^2 = 0 mod d equals rho d. -/
theorem rhoShift_eq_rho_of_coprime {c d : ℕ} (hcop : Nat.Coprime c d) :
    rhoShift c d = rho d := by
  by_cases hd : d = 0
  · subst hd
    simp [rhoShift, rho]
  · have : NeZero d := ⟨hd⟩
    rw [rhoShift_eq_card, rho_eq_card]
    have hunit : IsUnit (c : ZMod d) := (ZMod.isUnit_iff_coprime c d).mpr hcop
    rcases hunit with ⟨u, hu⟩
    apply Finset.card_bij (fun (x : ZMod d) _ => x * ((u⁻¹ : (ZMod d)ˣ) : ZMod d))
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hmul : (x * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) ^ 2 + 1 =
          (x ^ 2 + (c : ZMod d) ^ 2) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) ^ 2 := by
        rw [← hu]
        have hinv : ((u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) = 1 := by
          exact_mod_cast Units.mul_inv u
        calc (x * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) ^ 2 + 1
            = x ^ 2 * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) ^ 2 +
                ((u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) ^ 2 := by
              rw [hinv]; ring
          _ = (x ^ 2 + (u : ZMod d) ^ 2) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) ^ 2 := by ring
      rw [hmul, hx, zero_mul]
    · intro x₁ _ x₂ _ heq
      have h1 := congrArg (fun z => z * (u : ZMod d)) heq
      have hinv : (((u⁻¹ : (ZMod d)ˣ) : ZMod d) * (u : ZMod d)) = 1 := by
        exact_mod_cast Units.inv_mul u
      rw [mul_assoc, hinv, mul_one, mul_assoc, hinv, mul_one] at h1
      exact h1
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y * (u : ZMod d), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hu]
        calc (y * (u : ZMod d)) ^ 2 + (u : ZMod d) ^ 2
            = (y ^ 2 + 1) * (u : ZMod d) ^ 2 := by ring
          _ = 0 * (u : ZMod d) ^ 2 := by rw [hy]
          _ = 0 := zero_mul _
      · have hinv : ((u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) = 1 := by
          exact_mod_cast Units.mul_inv u
        rw [mul_assoc, hinv, mul_one]

/-- Multiplicativity of rho via the Chinese Remainder Theorem. -/
theorem rho_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    rho (m * n) = rho m * rho n := by
  by_cases hm : m = 0
  · subst hm
    simp [rho]
  by_cases hn : n = 0
  · subst hn
    simp [rho]
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  rw [rho_eq_card, rho_eq_card, rho_eq_card, ← Finset.card_product]
  let crt := ZMod.chineseRemainder hcop
  apply Finset.card_bij (fun x _ => crt x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    have h0 : crt (x ^ 2 + 1) = (0, 0) := by
      rw [hx]
      exact map_zero crt
    have h1 : crt (x ^ 2 + 1) = ((crt x).1 ^ 2 + 1, (crt x).2 ^ 2 + 1) := by
      rw [map_add, map_pow, map_one]
      rfl
    rw [h1] at h0
    exact Prod.mk.inj h0
  · intro x₁ _ x₂ _ heq
    exact crt.injective heq
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨crt.symm y, ?_, crt.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply crt.injective
    rw [map_add, map_pow, map_one, map_zero, crt.apply_symm_apply]
    exact Prod.ext hy.1 hy.2

/-- For primes q = 1 (mod 4), rho q = 2. -/
theorem rho_prime_eq_two {q : ℕ} (hq : Nat.Prime q) (hmod : q % 4 = 1) : rho q = 2 := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  rw [rho_eq_card]
  have hne3 : q % 4 ≠ 3 := by omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr hne3
  have hr2 : r ^ 2 = -1 := by
    rw [sq]
    exact hr.symm
  have hne_neg : r ≠ -r := by
    intro heq
    have h2r : (2 : ZMod q) * r = 0 := by
      have : r + r = 0 := by
        calc r + r = r + (-r) := by nth_rw 2 [heq]
          _ = 0 := add_neg_cancel r
      calc (2 : ZMod q) * r = r + r := two_mul r
        _ = 0 := this
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h20
      rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) by norm_num, ZMod.natCast_eq_zero_iff] at h20
      have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) h20
      have hq2 := hq.two_le
      omega
    have hr0 : r = 0 := (mul_eq_zero.mp h2r).resolve_left h2ne
    rw [hr0, zero_pow (by norm_num : 2 ≠ 0)] at hr2
    have h10 : (1 : ZMod q) = 0 := by
      calc (1 : ZMod q) = -(-1 : ZMod q) := by ring
        _ = -(0 : ZMod q) := by rw [← hr2]
        _ = 0 := by ring
    exact one_ne_zero h10
  have hset : (Finset.univ.filter (fun u : ZMod q => u ^ 2 + 1 = 0)) = {r, -r} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hu
      have hdiff : (u - r) * (u + r) = 0 := by
        calc (u - r) * (u + r) = u ^ 2 - r ^ 2 := by ring
          _ = u ^ 2 - (-1) := by rw [hr2]
          _ = u ^ 2 + 1 := by ring
          _ = 0 := hu
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    · rintro (rfl | rfl)
      · rw [hr2]; ring
      · calc (-r) ^ 2 + 1 = r ^ 2 + 1 := by ring
          _ = -1 + 1 := by rw [hr2]
          _ = 0 := by ring
  rw [hset, Finset.card_pair hne_neg]

/-- For primes q = 3 (mod 4), rho q = 0. -/
theorem rho_prime_eq_zero {q : ℕ} (hq : Nat.Prime q) (hmod : q % 4 = 3) : rho q = 0 := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  rw [rho_eq_card]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ hu
  have hsq : IsSquare (-1 : ZMod q) := ⟨u, by
    have : u ^ 2 = -1 := eq_neg_of_add_eq_zero_left hu
    rw [← sq]
    exact this.symm⟩
  exact (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq hmod

/-- For any prime q, rho q <= 2. -/
theorem rho_prime_le_two {q : ℕ} (hq : Nat.Prime q) : rho q ≤ 2 := by
  by_cases h2 : q = 2
  · subst h2; rw [rho_two]; omega
  · have hodd : Odd q := hq.odd_of_ne_two h2
    rw [Nat.odd_iff] at hodd
    have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · rw [rho_prime_eq_two hq h1]
    · rw [rho_prime_eq_zero hq h3]; omega

/-- For any squarefree d >= 1, rho d equals the product of rho q over prime factors q of d. -/
theorem rho_squarefree_eq_prod {d : ℕ} (hd : Squarefree d) :
    rho d = ∏ q ∈ d.primeFactors, rho q := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hd0 : d ≠ 0 := hd.ne_zero
    by_cases hd1 : d = 1
    · subst hd1
      simp [rho_one]
    · have hp : Nat.Prime d.minFac := Nat.minFac_prime hd1
      set p := d.minFac
      have hpd : p ∣ d := Nat.minFac_dvd d
      rcases hpd with ⟨m, hm⟩
      have hm0 : m ≠ 0 := by
        intro h0; subst h0; simp at hm; exact hd0 hm
      have hnot_pm : ¬ p ∣ m := by
        intro hpm
        have hp2 : p * p ∣ d := by
          rw [hm]
          exact mul_dvd_mul_left p hpm
        exact hp.not_isUnit (hd p hp2)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnot_pm
      have hm_sq : Squarefree m := by
        intro k hk
        exact hd k (hm ▸ dvd_mul_of_dvd_right hk p)
      have hm_lt : m < d := by
        have hp2 : 2 ≤ p := hp.two_le
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        nlinarith
      have hpf : d.primeFactors = insert p m.primeFactors := by
        rw [hm, Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
        simp
      have hp_not_mem : p ∉ m.primeFactors := by
        rw [Nat.mem_primeFactors]
        rintro ⟨_, hpm, _⟩
        exact hnot_pm hpm
      rw [hm, rho_mul_of_coprime hcop, ih m hm_lt hm_sq]
      rw [← hm, hpf, Finset.prod_insert hp_not_mem]

/-- For squarefree d, rho d <= 2 ^ d.primeFactors.card. -/
theorem rho_squarefree_le_two_pow {d : ℕ} (hd : Squarefree d) :
    rho d ≤ 2 ^ d.primeFactors.card := by
  rw [rho_squarefree_eq_prod hd]
  calc ∏ q ∈ d.primeFactors, rho q
      ≤ ∏ _q ∈ d.primeFactors, 2 :=
        Finset.prod_le_prod (fun q hq => rho_prime_le_two (Nat.prime_of_mem_primeFactors hq))
    _ = 2 ^ d.primeFactors.card := by simp

/-- For squarefree d, rho d <= d.divisors.card. -/
theorem rho_squarefree_le_divisors {d : ℕ} (hd : Squarefree d) :
    rho d ≤ d.divisors.card := by
  have hcard : 2 ^ d.primeFactors.card ≤ d.divisors.card := by
    have hsub : d.primeFactors.powerset.image (fun s => ∏ q ∈ s, q) ⊆ d.divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      rw [Nat.mem_divisors]
      refine ⟨?_, hd.ne_zero⟩
      rw [Finset.mem_powerset] at hs
      have hprod_dvd : (∏ q ∈ s, q) ∣ (∏ q ∈ d.primeFactors, q) :=
        Finset.prod_dvd_prod_of_subset s d.primeFactors id hs
      have hrad : (∏ q ∈ d.primeFactors, q) = d := Nat.prod_primeFactors_of_squarefree hd
      rwa [hrad] at hprod_dvd
    have hinj : Set.InjOn (fun s : Finset ℕ => ∏ q ∈ s, q) (d.primeFactors.powerset : Set (Finset ℕ)) := by
      intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_powerset] at hs₁ hs₂
      ext q
      constructor
      · intro hq
        have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors (hs₁ hq)
        have hdvd : q ∣ ∏ r ∈ s₂, r := by
          rw [← heq]
          exact Finset.dvd_prod_of_mem id hq
        obtain ⟨r, hr, hqr⟩ := hqp.prime.exists_mem_finset_dvd hdvd
        have hrp : Nat.Prime r := Nat.prime_of_mem_primeFactors (hs₂ hr)
        have hqr_eq : q = r := (Nat.prime_dvd_prime_iff_eq hqp hrp).mp hqr
        rwa [hqr_eq]
      · intro hq
        have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors (hs₂ hq)
        have hdvd : q ∣ ∏ r ∈ s₁, r := by
          rw [heq]
          exact Finset.dvd_prod_of_mem id hq
        obtain ⟨r, hr, hqr⟩ := hqp.prime.exists_mem_finset_dvd hdvd
        have hrp : Nat.Prime r := Nat.prime_of_mem_primeFactors (hs₁ hr)
        have hqr_eq : q = r := (Nat.prime_dvd_prime_iff_eq hqp hrp).mp hqr
        rwa [hqr_eq]
    calc 2 ^ d.primeFactors.card
        = d.primeFactors.powerset.card := (Finset.card_powerset _).symm
      _ = (d.primeFactors.powerset.image (fun s => ∏ q ∈ s, q)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ d.divisors.card := Finset.card_le_card hsub
  exact (rho_squarefree_le_two_pow hd).trans hcard

/-- For odd d and gcd(c, d) = 1, the number of k in ZMod d with (2*k)^2 + c^2 = 0 equals rho d. -/
lemma card_zmod_two_mul_sq_add_sq {c d : ℕ} [NeZero d] (hodd : Odd d) (hcop : Nat.Coprime c d) :
    (Finset.univ.filter (fun k : ZMod d => (2 * k) ^ 2 + (c : ZMod d) ^ 2 = 0)).card = rho d := by
  rw [← rhoShift_eq_rho_of_coprime hcop, rhoShift_eq_card]
  have hcop2 : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h2
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2))
  have hunit2 : IsUnit ((2 : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime 2 d).mpr hcop2
  rcases hunit2 with ⟨u2, hu2⟩
  have hu2' : (u2 : ZMod d) = (2 : ZMod d) := by
    simpa using hu2
  apply Finset.card_bij (fun (k : ZMod d) _ => 2 * k)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk
  · intro k₁ _ k₂ _ heq
    have h1 := congrArg (fun z => ((u2⁻¹ : (ZMod d)ˣ) : ZMod d) * z) heq
    rw [← hu2'] at h1
    have hinv : (((u2⁻¹ : (ZMod d)ˣ) : ZMod d) * (u2 : ZMod d)) = 1 := by
      exact_mod_cast Units.inv_mul u2
    rw [← mul_assoc, hinv, one_mul, ← mul_assoc, hinv, one_mul] at h1
    exact h1
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨((u2⁻¹ : (ZMod d)ˣ) : ZMod d) * y, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmul : (2 : ZMod d) * (((u2⁻¹ : (ZMod d)ˣ) : ZMod d) * y) = y := by
        rw [← hu2', ← mul_assoc]
        have hinv : ((u2 : ZMod d) * ((u2⁻¹ : (ZMod d)ˣ) : ZMod d)) = 1 := by
          exact_mod_cast Units.mul_inv u2
        rw [hinv, one_mul]
      rw [hmul]
      exact hy
    · rw [← hu2', ← mul_assoc]
      have hinv : ((u2 : ZMod d) * ((u2⁻¹ : (ZMod d)ˣ) : ZMod d)) = 1 := by
        exact_mod_cast Units.mul_inv u2
      rw [hinv, one_mul]

/-- Exact count on any complete residue block [a + 1, a + d]. -/
lemma countEvenCong_block {c d a : ℕ} (hd : 0 < d) (hodd : Odd d) (hcop : Nat.Coprime c d) :
    ((Finset.Icc (a + 1) (a + d)).filter (fun k => d ∣ (2 * k) ^ 2 + c ^ 2)).card = rho d := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [← card_zmod_two_mul_sq_add_sq hodd hcop]
  apply Finset.card_bij (fun (k : ℕ) _ => (k : ZMod d))
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ, true_and] at hk ⊢
    have h0 : (((2 * k) ^ 2 + c ^ 2 : ℕ) : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ d).mpr hk.2
    push_cast at h0
    exact h0
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    rw [ZMod.natCast_eq_natCast_iff'] at heq
    have h1 : k₁ - (a + 1) < d := by omega
    have h2 : k₂ - (a + 1) < d := by omega
    by_cases hle : k₁ ≤ k₂
    · have hdvd : d ∣ k₂ - k₁ := (Nat.modEq_iff_dvd' hle).mp heq
      have hlt : k₂ - k₁ < d := by omega
      have h0 : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    · have hle2 : k₂ ≤ k₁ := by omega
      have hdvd : d ∣ k₁ - k₂ := (Nat.modEq_iff_dvd' hle2).mp heq.symm
      have hlt : k₁ - k₂ < d := by omega
      have h0 : k₁ - k₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    set r := (y - ((a + 1 : ℕ) : ZMod d)).val
    have hr_lt : r < d := ZMod.val_lt _
    refine ⟨a + 1 + r, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff]
      have hcast : ((a + 1 + r : ℕ) : ZMod d) = y := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        push_cast
        ring
      push_cast
      rw [show (a : ZMod d) + 1 + (r : ZMod d) = ((a + 1 + r : ℕ) : ZMod d) by push_cast; ring,
        hcast]
      exact hy
    · push_cast
      rw [ZMod.natCast_zmod_val]
      push_cast
      ring

/-- Upper bound on any subinterval [a + 1, a + r] with r <= d. -/
lemma countEvenCong_partial_le {c d a r : ℕ} (hd : 0 < d) (hr : r ≤ d)
    (hodd : Odd d) (hcop : Nat.Coprime c d) :
    ((Finset.Icc (a + 1) (a + r)).filter (fun k => d ∣ (2 * k) ^ 2 + c ^ 2)).card ≤ rho d := by
  rw [← countEvenCong_block (a := a) hd hodd hcop]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
  exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩

/-- Exact count on [1, q * d] equals q * rho d. -/
lemma countEvenCong_mul {c d : ℕ} (hd : 0 < d) (hodd : Odd d) (hcop : Nat.Coprime c d)
    (q : ℕ) : countEvenCong c d (q * d) = q * rho d := by
  induction q with
  | zero =>
    simp [countEvenCong]
  | succ q ih =>
    unfold countEvenCong at ih ⊢
    have hsplit : Finset.Icc 1 ((q + 1) * d) =
        Finset.Icc 1 (q * d) ∪ Finset.Icc (q * d + 1) (q * d + d) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      have hmul : (q + 1) * d = q * d + d := by ring
      rw [hmul]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (q * d)) (Finset.Icc (q * d + 1) (q * d + d)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [ih, countEvenCong_block hd hodd hcop]
    ring

/-- Fundamental interval congruence bound: for odd d >= 1 with gcd(c, d) = 1 and any M,
(M / d) * rho d <= countEvenCong c d M <= (M / d + 1) * rho d. -/
theorem countEvenCong_bounds {c d M : ℕ} (hd : 0 < d) (hodd : Odd d) (hcop : Nat.Coprime c d) :
    (M / d) * rho d ≤ countEvenCong c d M ∧ countEvenCong c d M ≤ (M / d + 1) * rho d := by
  set q := M / d
  set r := M % d
  have hM : M = q * d + r := by
    rw [mul_comm]
    exact (Nat.div_add_mod M d).symm
  have hr : r ≤ d := le_of_lt (Nat.mod_lt M hd)
  have hsplit : Finset.Icc 1 M =
      Finset.Icc 1 (q * d) ∪ Finset.Icc (q * d + 1) (q * d + r) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (q * d)) (Finset.Icc (q * d + 1) (q * d + r)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hcard : countEvenCong c d M = q * rho d +
      ((Finset.Icc (q * d + 1) (q * d + r)).filter (fun k => d ∣ (2 * k) ^ 2 + c ^ 2)).card := by
    unfold countEvenCong
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [← countEvenCong, countEvenCong_mul hd hodd hcop q]
  have hrem := countEvenCong_partial_le (a := q * d) hd hr hodd hcop
  constructor
  · omega
  · have : (q + 1) * rho d = q * rho d + rho d := by ring
    omega

/-- Real-valued Type I single-modulus error bound with explicit constant 1:
|countEvenCong c d M - M * rho d / d| <= rho d. -/
theorem abs_countEvenCong_sub_main_le {c d M : ℕ} (hd : 0 < d) (hodd : Odd d)
    (hcop : Nat.Coprime c d) :
    |(countEvenCong c d M : ℝ) - (M : ℝ) * (rho d : ℝ) / (d : ℝ)| ≤ (rho d : ℝ) := by
  have hbounds := countEvenCong_bounds (M := M) hd hodd hcop
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hrho_nonneg : (0 : ℝ) ≤ (rho d : ℝ) := Nat.cast_nonneg _
  have hdiv_eq : (M : ℝ) = ((M / d : ℕ) : ℝ) * (d : ℝ) + ((M % d : ℕ) : ℝ) := by
    have hnat : M = (M / d) * d + M % d := by
      rw [mul_comm]
      exact (Nat.div_add_mod M d).symm
    exact_mod_cast hnat
  have hrem_lt : ((M % d : ℕ) : ℝ) < (d : ℝ) := by
    exact_mod_cast Nat.mod_lt M hd
  have hrem_nonneg : (0 : ℝ) ≤ ((M % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmain_lo : ((M / d : ℕ) : ℝ) * (rho d : ℝ) ≤ (M : ℝ) * (rho d : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos, hdiv_eq]
    nlinarith
  have hmain_hi : (M : ℝ) * (rho d : ℝ) / (d : ℝ) ≤ (((M / d : ℕ) : ℝ) + 1) * (rho d : ℝ) := by
    rw [div_le_iff₀ hd_pos, hdiv_eq]
    nlinarith
  have hlo : ((M / d : ℕ) : ℝ) * (rho d : ℝ) ≤ (countEvenCong c d M : ℝ) := by
    exact_mod_cast hbounds.1
  have hhi : (countEvenCong c d M : ℝ) ≤ (((M / d : ℕ) : ℝ) + 1) * (rho d : ℝ) := by
    have h2 : (countEvenCong c d M : ℝ) ≤ ((M / d + 1 : ℕ) : ℝ) * (rho d : ℝ) := by
      exact_mod_cast hbounds.2
    push_cast at h2
    exact h2
  rw [abs_le]
  constructor <;> linarith

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
