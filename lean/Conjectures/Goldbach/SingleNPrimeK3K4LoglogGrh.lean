import Mathlib
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh

namespace SingleNK3K4Proof

def ValidKR (k r : ℕ) : Prop :=
  (k = 3 ∧ (r = 1 ∨ r = 2)) ∨ (k = 4 ∧ (r = 1 ∨ r = 2 ∨ r = 3))

def primeSet (P : ℕ) : Finset ℕ :=
  (Finset.Icc 1 P).filter Nat.Prime

def tauB : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | 1, n => if n = 0 then 0 else 1
  | b + 1, n => (Nat.divisors n).sum (fun d => tauB b d)

def omegaCount (n : ℕ) : ℕ :=
  n.primeFactorsList.length

def powerDiff (k r : ℕ) (x : Fin (2 ^ r) → ℕ) : ℤ :=
  Finset.sum Finset.univ (fun i : Fin (2 ^ r) =>
    if i.1 < 2 ^ (r - 1) then ((x i ^ k : ℕ) : ℤ) else -((x i ^ k : ℕ) : ℤ))

noncomputable def rhoFull (k r d : ℕ) : ℝ :=
  if hd : d = 0 then 0 else
    letI : NeZero d := ⟨hd⟩
    (((Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod d =>
        Finset.sum Finset.univ (fun i : Fin (2 ^ r) =>
          if i.1 < 2 ^ (r - 1) then x i ^ k else -(x i ^ k)) = 0)).card : ℝ)
      / ((d : ℝ) ^ (2 ^ r)))

noncomputable def rhoUnits (k r d : ℕ) : ℝ :=
  if hd : d = 0 then 0 else
    letI : NeZero d := ⟨hd⟩
    (((Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod d =>
        (∀ i, IsUnit (x i)) ∧
        Finset.sum Finset.univ (fun i : Fin (2 ^ r) =>
          if i.1 < 2 ^ (r - 1) then x i ^ k else -(x i ^ k)) = 0)).card : ℝ)
      / ((Nat.totient d : ℝ) ^ (2 ^ r)))

noncomputable def ePhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

noncomputable def expSum (A : Finset ℕ) (k : ℕ) (θ : ℝ) : ℂ :=
  Finset.sum A (fun x => ePhase (((x ^ k : ℕ) : ℝ) * θ))

noncomputable def powMoment (A : Finset ℕ) (k m : ℕ) : ℝ :=
  intervalIntegral (fun θ : ℝ => ‖expSum A k θ‖ ^ m) (0 : ℝ) 1 MeasureTheory.volume

section Track1
theorem lemma_1c_poly_le_exp :
    ∀ (B δ : ℝ), 0 ≤ B → 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ v : ℝ, 1 ≤ v → v ^ B ≤ K * Real.exp (δ * v) := by
  intro B δ hB hδ
  set m : ℕ := ⌊B⌋₊ + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hBm : B ≤ (m : ℝ) := by
    dsimp [m]
    push_cast
    exact (Nat.lt_floor_add_one B).le
  refine ⟨((m : ℝ) / δ) ^ m, by positivity, fun v hv => ?_⟩
  have h1 : v ^ B ≤ v ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hv hBm
  rw [Real.rpow_natCast] at h1
  set x : ℝ := δ * v / (m : ℝ)
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_exp : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpow_exp : x ^ m ≤ Real.exp (δ * v) := by
    calc x ^ m ≤ (Real.exp x) ^ m := pow_le_pow_left₀ hx_nonneg hx_exp m
      _ = Real.exp ((m : ℝ) * x) := (Real.exp_nat_mul x m).symm
      _ = Real.exp (δ * v) := by
          congr 1
          dsimp [x]
          field_simp
  have hid : v ^ m = ((m : ℝ) / δ) ^ m * x ^ m := by
    rw [← mul_pow]
    congr 1
    dsimp [x]
    field_simp
  calc v ^ B ≤ v ^ m := h1
    _ = ((m : ℝ) / δ) ^ m * x ^ m := hid
    _ ≤ ((m : ℝ) / δ) ^ m * Real.exp (δ * v) :=
        mul_le_mul_of_nonneg_left hpow_exp (by positivity)

theorem lemma_2_prime_lower :
    ∃ c0 : ℝ, 0 < c0 ∧ ∃ P0 : ℕ, 3 ≤ P0 ∧ ∀ P : ℕ, P0 ≤ P →
      c0 * (P : ℝ) / Real.log (P : ℝ) ≤ ((primeSet P).card : ℝ) := by
  refine ⟨Real.log 2, Real.log_pos one_lt_two, 4, by omega, fun P hP => ?_⟩
  have hcard : (primeSet P).card = Nat.primeCounting P := by
    unfold primeSet
    rw [← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]
  rw [hcard, mul_comm (Real.log 2) (P : ℝ)]
  exact Chebyshev.pi_ge_of_four_le hP

private lemma p1_tauB_succ (b n : ℕ) :
    tauB (b + 1) n = (Nat.divisors n).sum (fun d => tauB b d) := by
  cases b with
  | zero =>
    by_cases hn : n = 0
    · subst hn
      simp [tauB]
    · have h1 : 1 ∈ Nat.divisors n := Nat.one_mem_divisors.mpr hn
      change (if n = 0 then 0 else 1) = (Nat.divisors n).sum (fun d => if d = 1 then 1 else 0)
      simp [hn, h1]
  | succ b' =>
    rfl

private lemma p1_tauB_zero_right (b : ℕ) (hb : 1 ≤ b) : tauB b 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_comm 1 k, p1_tauB_succ]
  simp

private lemma p1_tauB_one_right (b : ℕ) : tauB b 1 = 1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [p1_tauB_succ]
    simp [ih]

private lemma p1_divisors_mul_eq_image {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.divisors (m * n) =
      (Nat.divisors m ×ˢ Nat.divisors n).image (fun p => p.1 * p.2) := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  ext d
  simp only [Finset.mem_image, Finset.mem_product, Nat.mem_divisors, Prod.exists]
  constructor
  · rintro ⟨hd, _⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by positivity)
    set g : ℕ := Nat.gcd d m
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hd_pos
    have hgd : g ∣ d := Nat.gcd_dvd_left d m
    have hgm : g ∣ m := Nat.gcd_dvd_right d m
    have hcop : Nat.Coprime (d / g) (m / g) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set c : ℕ := Nat.gcd (d / g) (m / g)
      have hcd : g * c ∣ d := by
        calc g * c ∣ g * (d / g) := Nat.mul_dvd_mul_left g (Nat.gcd_dvd_left (d / g) (m / g))
          _ = d := Nat.mul_div_cancel' hgd
      have hcm : g * c ∣ m := by
        calc g * c ∣ g * (m / g) := Nat.mul_dvd_mul_left g (Nat.gcd_dvd_right (d / g) (m / g))
          _ = m := Nat.mul_div_cancel' hgm
      have hcg : g * c ∣ g := Nat.dvd_gcd hcd hcm
      have hle : g * c ≤ g * 1 := by
        simpa using Nat.le_of_dvd hg_pos hcg
      have hc1 : c ≤ 1 := Nat.le_of_mul_le_mul_left hle hg_pos
      have hc_pos : 0 < c :=
        Nat.gcd_pos_of_pos_left (m / g) (Nat.div_pos (Nat.le_of_dvd hd_pos hgd) hg_pos)
      omega
    have hdiv_n : d / g ∣ n := by
      obtain ⟨k, hk⟩ := hd
      have heq : g * ((m / g) * n) = g * ((d / g) * k) := by
        calc g * ((m / g) * n) = (g * (m / g)) * n := by ring
          _ = m * n := by rw [Nat.mul_div_cancel' hgm]
          _ = d * k := hk
          _ = (g * (d / g)) * k := by rw [Nat.mul_div_cancel' hgd]
          _ = g * ((d / g) * k) := by ring
      have hdvd : d / g ∣ (m / g) * n := ⟨k, Nat.eq_of_mul_eq_mul_left hg_pos heq⟩
      exact hcop.dvd_of_dvd_mul_left hdvd
    exact ⟨g, d / g, ⟨⟨hgm, hm0⟩, ⟨hdiv_n, hn0⟩⟩, Nat.mul_div_cancel' hgd⟩
  · rintro ⟨u, v, ⟨⟨hu, _⟩, ⟨hv, _⟩⟩, rfl⟩
    exact ⟨Nat.mul_dvd_mul hu hv, hmn0⟩

private lemma p1_sum_image_le_nat {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (g : ℕ → ℕ) :
    (s.image f).sum g ≤ s.sum (fun x => g (f x)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hfa : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hfa]
      exact le_trans ih (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hfa]
      exact Nat.add_le_add_left ih (g (f a))

theorem lemma_1b_tau_mul :
    ∀ b m n : ℕ, 1 ≤ b → Nat.Coprime m n → tauB b (m * n) = tauB b m * tauB b n := by
  intro b
  induction b with
  | zero =>
    intro m n hb
    omega
  | succ b ih =>
    intro m n _ hmn
    by_cases hm0 : m = 0
    · subst hm0
      have hn1 : n = 1 := Nat.coprime_zero_left n |>.mp hmn
      subst hn1
      simp [p1_tauB_zero_right (b + 1) (by omega), p1_tauB_one_right]
    by_cases hn0 : n = 0
    · subst hn0
      have hm1 : m = 1 := Nat.coprime_zero_right m |>.mp hmn
      subst hm1
      simp [p1_tauB_zero_right (b + 1) (by omega), p1_tauB_one_right]
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
      simp [tauB, hm0, hn0, hmn0]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [p1_tauB_succ, p1_tauB_succ, p1_tauB_succ, p1_divisors_mul_eq_image hm1 hn1]
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(Nat.divisors m ×ˢ Nat.divisors n) := by
        rintro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 (heq : u1 * v1 = u2 * v2)
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors] at h1 h2
        have hc1 : Nat.Coprime u1 v2 := (hmn.coprime_dvd_left h1.1.1).coprime_dvd_right h2.2.1
        have hc2 : Nat.Coprime u2 v1 := (hmn.coprime_dvd_left h2.1.1).coprime_dvd_right h1.2.1
        have hu12 : u1 ∣ u2 := hc1.dvd_of_dvd_mul_right ⟨v1, heq.symm⟩
        have hu21 : u2 ∣ u1 := hc2.dvd_of_dvd_mul_right ⟨v2, heq⟩
        have hueq : u1 = u2 := Nat.dvd_antisymm hu12 hu21
        subst hueq
        have hu_pos : 0 < u1 := Nat.pos_of_dvd_of_pos h1.1.1 hm1
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hu_pos heq)
      rw [Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have huv : Nat.Coprime u v :=
        (hmn.coprime_dvd_left (Nat.dvd_of_mem_divisors hu)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hv)
      exact ih u v hb_pos huv

theorem lemma_1b_tau_submul :
    ∀ b m n : ℕ, 1 ≤ b → 1 ≤ m → 1 ≤ n → tauB b (m * n) ≤ tauB b m * tauB b n := by
  intro b
  induction b with
  | zero =>
    intro m n hb
    omega
  | succ b ih =>
    intro m n _ hm hn
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · have hm0 : m ≠ 0 := by omega
      have hn0 : n ≠ 0 := by omega
      have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
      simp [tauB, hm0, hn0, hmn0]
    · rw [p1_tauB_succ, p1_tauB_succ, p1_tauB_succ, p1_divisors_mul_eq_image hm hn]
      calc ((Nat.divisors m ×ˢ Nat.divisors n).image (fun p => p.1 * p.2)).sum (tauB b)
          ≤ (Nat.divisors m ×ˢ Nat.divisors n).sum (fun p => tauB b (p.1 * p.2)) :=
            p1_sum_image_le_nat _ _ _
        _ ≤ (Nat.divisors m ×ˢ Nat.divisors n).sum (fun p => tauB b p.1 * tauB b p.2) := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            simp only [Finset.mem_product, Nat.mem_divisors] at hp
            exact ih p.1 p.2 hb_pos
              (Nat.pos_of_dvd_of_pos hp.1.1 hm) (Nat.pos_of_dvd_of_pos hp.2.1 hn)
        _ = (Nat.divisors m).sum (tauB b) * (Nat.divisors n).sum (tauB b) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            dsimp
            exact (Finset.mul_sum _ _ _).symm

private lemma p1_tauB_prime_pow_succ (b p a : ℕ) (hp : Nat.Prime p) :
    tauB (b + 1) (p ^ a) = (Finset.range (a + 1)).sum (fun j => tauB b (p ^ j)) := by
  rw [p1_tauB_succ, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

theorem lemma_1b_tau_prime_pow :
    ∀ b p a : ℕ, 1 ≤ b → Nat.Prime p →
      tauB b (p ^ a) ≤ b ^ a ∧ tauB b (p ^ a) ≤ (a + 1) ^ (b - 1) := by
  intro b
  induction b with
  | zero =>
    intro p a hb
    omega
  | succ b ih =>
    intro p a _ hp
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · simp [tauB, hp.ne_zero]
    · constructor
      · induction a with
        | zero =>
          simp [p1_tauB_one_right]
        | succ a iha =>
          rw [p1_tauB_prime_pow_succ b p (a + 1) hp, Finset.sum_range_succ,
            ← p1_tauB_prime_pow_succ b p a hp]
          have h1 : tauB b (p ^ (a + 1)) ≤ b ^ (a + 1) := (ih p (a + 1) hb_pos hp).1
          have h2 : b ^ a ≤ (b + 1) ^ a := Nat.pow_le_pow_left (by omega) a
          calc tauB (b + 1) (p ^ a) + tauB b (p ^ (a + 1))
              ≤ (b + 1) ^ a + b ^ (a + 1) := Nat.add_le_add iha h1
            _ = (b + 1) ^ a + b * b ^ a := by rw [pow_succ']
            _ ≤ (b + 1) ^ a + b * (b + 1) ^ a :=
                Nat.add_le_add_left (Nat.mul_le_mul_left b h2) _
            _ = (b + 1) ^ (a + 1) := by rw [pow_succ']; ring
      · rw [p1_tauB_prime_pow_succ b p a hp]
        calc (Finset.range (a + 1)).sum (fun j => tauB b (p ^ j))
            ≤ (Finset.range (a + 1)).sum (fun j => (j + 1) ^ (b - 1)) :=
              Finset.sum_le_sum (fun j _ => (ih p j hb_pos hp).2)
          _ ≤ (Finset.range (a + 1)).sum (fun _ => (a + 1) ^ (b - 1)) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              rw [Finset.mem_range] at hj
              exact Nat.pow_le_pow_left (by omega) (b - 1)
          _ = (a + 1) * (a + 1) ^ (b - 1) := by simp
          _ = (a + 1) ^ ((b + 1) - 1) := by
              have hb1 : (b - 1) + 1 = b := by omega
              rw [Nat.add_sub_cancel, ← pow_succ', hb1]

theorem lemma_1b_tau_pos :
    ∀ b n : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ tauB b n := by
  intro b n hb hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_comm 1 k, p1_tauB_succ]
  have h1 : 1 ∈ Nat.divisors n := Nat.one_mem_divisors.mpr (by omega)
  calc 1 = tauB k 1 := (p1_tauB_one_right k).symm
    _ ≤ (Nat.divisors n).sum (fun d => tauB k d) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1

private lemma p1_tauB_prod_primes (b : ℕ) (hb : 1 ≤ b) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (e : ℕ → ℕ) :
    tauB b (s.prod (fun p => p ^ e p)) = s.prod (fun p => tauB b (p ^ e p)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [p1_tauB_one_right]
  | insert q s hq ih =>
    have hq_prime : Nat.Prime q := hs q (Finset.mem_insert_self q s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    have hcop : Nat.Coprime (q ^ e q) (s.prod (fun p => p ^ e p)) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hp_prime : Nat.Prime p := hs_prime p hp
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact Nat.coprime_pow_primes (e q) (e p) hq_prime hp_prime hne
    rw [lemma_1b_tau_mul b _ _ hb hcop, ih hs_prime]

theorem lemma_1b_tau_rpow :
    ∀ (b : ℕ) (δ : ℝ), 1 ≤ b → 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (tauB b n : ℝ) ≤ C * (n : ℝ) ^ δ := by
  intro b δ hb hδ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨K, hK_pos, hK⟩ :=
    lemma_1c_poly_le_exp ((b - 1 : ℕ) : ℝ) (δ * Real.log 2) (by positivity) (by positivity)
  set C1 : ℝ := max 1 (K * Real.exp (δ * Real.log 2))
  have hC1_ge1 : 1 ≤ C1 := le_max_left _ _
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one hC1_ge1
  set M : ℕ := ⌈(b : ℝ) ^ (1 / δ)⌉₊
  refine ⟨C1 ^ M, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hfact : n.primeFactors.prod (fun p => p ^ (n.factorization p)) = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hn0
  have htau_eq : tauB b n = n.primeFactors.prod (fun p => tauB b (p ^ (n.factorization p))) := by
    conv_lhs => rw [← hfact]
    exact p1_tauB_prod_primes b hb n.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) n.factorization
  have hterm : ∀ p ∈ n.primeFactors,
      (tauB b (p ^ (n.factorization p)) : ℝ) ≤
        (if p ≤ M then C1 else 1) * (((p ^ (n.factorization p) : ℕ) : ℝ) ^ δ) := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    set a : ℕ := n.factorization p
    have hpp := lemma_1b_tau_prime_pow b p a hb hp_prime
    have hpa_rpow : (((p ^ a : ℕ) : ℝ) ^ δ) = ((p : ℝ) ^ δ) ^ a := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [hpa_rpow]
    split_ifs with hpM
    · have h2 : (tauB b (p ^ a) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (b - 1) := by exact_mod_cast hpp.2
      have hv1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ a + 1)
      have hv_rpow : (((a + 1 : ℕ) : ℝ) ^ (b - 1)) = (((a + 1 : ℕ) : ℝ) ^ ((b - 1 : ℕ) : ℝ)) :=
        (Real.rpow_natCast _ _).symm
      have hpoly := hK ((a + 1 : ℕ) : ℝ) hv1
      rw [← hv_rpow] at hpoly
      have hexp : Real.exp (δ * Real.log 2 * ((a + 1 : ℕ) : ℝ)) =
          Real.exp (δ * Real.log 2) * ((2 : ℝ) ^ δ) ^ a := by
        push_cast
        rw [mul_add, mul_one, Real.exp_add, mul_comm (δ * Real.log 2) (a : ℝ),
          Real.exp_nat_mul, mul_comm]
        congr 2
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      have hp2 : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp_prime.two_le) hδ.le
      calc (tauB b (p ^ a) : ℝ)
          ≤ ((a + 1 : ℕ) : ℝ) ^ (b - 1) := h2
        _ ≤ K * Real.exp (δ * Real.log 2 * ((a + 1 : ℕ) : ℝ)) := hpoly
        _ = (K * Real.exp (δ * Real.log 2)) * ((2 : ℝ) ^ δ) ^ a := by rw [hexp]; ring
        _ ≤ C1 * ((2 : ℝ) ^ δ) ^ a :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ C1 * ((p : ℝ) ^ δ) ^ a :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp2 a) hC1_pos.le
    · rw [not_le] at hpM
      have hMp : ((M : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpM.le
      have hbM : (b : ℝ) ^ (1 / δ) ≤ (p : ℝ) := le_trans (Nat.le_ceil _) hMp
      have hbp : (b : ℝ) ≤ (p : ℝ) ^ δ := by
        calc (b : ℝ) = ((b : ℝ) ^ (1 / δ)) ^ δ := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hbM hδ.le
      have h1 : (tauB b (p ^ a) : ℝ) ≤ (b : ℝ) ^ a := by exact_mod_cast hpp.1
      rw [one_mul]
      exact le_trans h1 (pow_le_pow_left₀ (by positivity) hbp a)
  have hprod_rpow : ∀ (s : Finset ℕ) (g : ℕ → ℝ), (∀ x ∈ s, 0 ≤ g x) →
      s.prod (fun x => (g x) ^ δ) = (s.prod g) ^ δ := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp [Real.one_rpow]
    | insert q s hq ih =>
      have hq_nn : 0 ≤ g q := hg q (Finset.mem_insert_self q s)
      have hs_nn : ∀ x ∈ s, 0 ≤ g x := fun x hx => hg x (Finset.mem_insert_of_mem hx)
      rw [Finset.prod_insert hq, Finset.prod_insert hq, ih hs_nn,
        ← Real.mul_rpow hq_nn (Finset.prod_nonneg hs_nn)]
  have hprod_le : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) → s.prod f ≤ s.prod g := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert q s hq ih =>
      have hq_nn : 0 ≤ f q := hf q (Finset.mem_insert_self q s)
      have hq_le : f q ≤ g q := hfg q (Finset.mem_insert_self q s)
      have hs_nn : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
      have hs_le : ∀ x ∈ s, f x ≤ g x := fun x hx => hfg x (Finset.mem_insert_of_mem hx)
      rw [Finset.prod_insert hq, Finset.prod_insert hq]
      exact mul_le_mul hq_le (ih hs_nn hs_le) (Finset.prod_nonneg hs_nn) (le_trans hq_nn hq_le)
  rw [htau_eq, Nat.cast_prod]
  calc n.primeFactors.prod (fun p => (tauB b (p ^ (n.factorization p)) : ℝ))
      ≤ n.primeFactors.prod
          (fun p => (if p ≤ M then C1 else 1) * (((p ^ (n.factorization p) : ℕ) : ℝ) ^ δ)) :=
        hprod_le n.primeFactors _ _ (fun p _ => Nat.cast_nonneg _) hterm
    _ = (n.primeFactors.prod (fun p => if p ≤ M then C1 else 1)) *
          (n.primeFactors.prod (fun p => (((p ^ (n.factorization p) : ℕ) : ℝ) ^ δ))) :=
        Finset.prod_mul_distrib
    _ ≤ (C1 ^ M) * ((n : ℝ) ^ δ) := by
        have hprod_n :
            n.primeFactors.prod (fun p => (((p ^ (n.factorization p) : ℕ) : ℝ) ^ δ)) =
              (n : ℝ) ^ δ := by
          rw [hprod_rpow n.primeFactors (fun p => ((p ^ (n.factorization p) : ℕ) : ℝ))
              (fun p _ => Nat.cast_nonneg _), ← Nat.cast_prod, hfact]
        rw [hprod_n]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        have hsub : n.primeFactors.filter (fun p => p ≤ M) ⊆ Finset.Icc 1 M := by
          intro p hp
          simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
          exact Finset.mem_Icc.mpr ⟨hp.1.1.one_le, hp.2⟩
        have hcard : (n.primeFactors.filter (fun p => p ≤ M)).card ≤ M := by
          calc (n.primeFactors.filter (fun p => p ≤ M)).card
              ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
            _ = M := by simp
        exact pow_le_pow_right₀ hC1_ge1 hcard

private lemma p1_sum_inv_factored_le (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (F : Finset ℕ) (hF : ∀ m ∈ F, 1 ≤ m ∧ ∀ p, Nat.Prime p → p ∣ m → p ∈ s) :
    F.sum (fun m => (m : ℝ)⁻¹) ≤ s.prod (fun p => (1 - (p : ℝ)⁻¹)⁻¹) := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    have hsub : F ⊆ ({1} : Finset ℕ) := by
      intro m hm
      rw [Finset.mem_singleton]
      obtain ⟨hm1, hmp⟩ := hF m hm
      by_contra hne
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hne
      exact Finset.notMem_empty p (hmp p hp hpm)
    calc F.sum (fun m => (m : ℝ)⁻¹)
        ≤ ({1} : Finset ℕ).sum (fun m => (m : ℝ)⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun m _ _ => inv_nonneg.mpr (Nat.cast_nonneg m))
      _ = 1 := by simp
      _ = (∅ : Finset ℕ).prod (fun p => (1 - (p : ℝ)⁻¹)⁻¹) := by simp
  | insert q s hq ih =>
    have hq_prime : Nat.Prime q := hs q (Finset.mem_insert_self q s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    set K : ℕ := F.sup (fun m => m.factorization q)
    set F' : Finset ℕ := F.image (fun m => m / q ^ (m.factorization q))
    have hF' : ∀ m' ∈ F', 1 ≤ m' ∧ ∀ p, Nat.Prime p → p ∣ m' → p ∈ s := by
      intro m' hm'
      rcases Finset.mem_image.mp hm' with ⟨m, hm, rfl⟩
      obtain ⟨hm1, hmp⟩ := hF m hm
      have hm0 : m ≠ 0 := by omega
      have hdvd : q ^ (m.factorization q) ∣ m := Nat.ordProj_dvd m q
      have hnotdvd : ¬ q ∣ (m / q ^ (m.factorization q)) := Nat.not_dvd_ordCompl hq_prime hm0
      have hpos : 1 ≤ m / q ^ (m.factorization q) :=
        Nat.div_pos (Nat.le_of_dvd hm1 hdvd) (pow_pos hq_prime.pos _)
      refine ⟨hpos, fun p hp hpm' => ?_⟩
      have hpm : p ∣ m := dvd_trans hpm' (Nat.div_dvd_of_dvd hdvd)
      have hmem : p ∈ insert q s := hmp p hp hpm
      rcases Finset.mem_insert.mp hmem with rfl | hps
      · exact False.elim (hnotdvd hpm')
      · exact hps
    have hinj : Set.InjOn (fun m : ℕ => (m.factorization q, m / q ^ (m.factorization q))) ↑F := by
      intro m1 hm1 m2 hm2 heq
      simp only [Prod.mk.injEq] at heq
      have h1 : q ^ (m1.factorization q) * (m1 / q ^ (m1.factorization q)) = m1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m1 q)
      have h2 : q ^ (m2.factorization q) * (m2 / q ^ (m2.factorization q)) = m2 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m2 q)
      calc m1 = q ^ (m1.factorization q) * (m1 / q ^ (m1.factorization q)) := h1.symm
        _ = q ^ (m2.factorization q) * (m2 / q ^ (m2.factorization q)) := by rw [heq.2, heq.1]
        _ = m2 := h2
    have hmap : ∀ m ∈ F,
        (m.factorization q, m / q ^ (m.factorization q)) ∈ Finset.range (K + 1) ×ˢ F' := by
      intro m hm
      rw [Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := fun x : ℕ => x.factorization q) hm),
        Finset.mem_image_of_mem _ hm⟩
    have hval : ∀ m ∈ F,
        (m : ℝ)⁻¹ = (((q : ℝ)⁻¹) ^ (m.factorization q)) *
          (((m / q ^ (m.factorization q) : ℕ) : ℝ)⁻¹) := by
      intro m _
      have h1 : q ^ (m.factorization q) * (m / q ^ (m.factorization q)) = m :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m q)
      conv_lhs => rw [← h1]
      push_cast
      rw [mul_inv, inv_pow]
    have hgeom : (Finset.range (K + 1)).sum (fun a => ((q : ℝ)⁻¹) ^ a) ≤ (1 - (q : ℝ)⁻¹)⁻¹ := by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.two_le
      have hq_inv_lt : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hpos : 0 < 1 - (q : ℝ)⁻¹ := by linarith
      have hmul : (Finset.range (K + 1)).sum (fun a => ((q : ℝ)⁻¹) ^ a) * (1 - (q : ℝ)⁻¹) ≤ 1 := by
        have h1 := geom_sum_mul_neg ((q : ℝ)⁻¹) (K + 1)
        have h2 : (0 : ℝ) ≤ ((q : ℝ)⁻¹) ^ (K + 1) := by positivity
        linarith
      calc (Finset.range (K + 1)).sum (fun a => ((q : ℝ)⁻¹) ^ a)
          = ((Finset.range (K + 1)).sum (fun a => ((q : ℝ)⁻¹) ^ a) * (1 - (q : ℝ)⁻¹)) *
              (1 - (q : ℝ)⁻¹)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
        _ ≤ 1 * (1 - (q : ℝ)⁻¹)⁻¹ :=
            mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpos.le)
        _ = (1 - (q : ℝ)⁻¹)⁻¹ := one_mul _
    rw [Finset.prod_insert hq]
    let gPair : ℕ × ℕ → ℝ := fun p => (((q : ℝ)⁻¹) ^ p.1) * ((p.2 : ℝ)⁻¹)
    let fMap : ℕ → ℕ × ℕ := fun m => (m.factorization q, m / q ^ (m.factorization q))
    calc F.sum (fun m => (m : ℝ)⁻¹)
        = F.sum (fun m => gPair (fMap m)) := Finset.sum_congr rfl hval
      _ = (F.image fMap).sum gPair := (Finset.sum_image hinj).symm
      _ ≤ (Finset.range (K + 1) ×ˢ F').sum gPair :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            (fun p _ _ => mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)) p.1)
              (inv_nonneg.mpr (Nat.cast_nonneg p.2)))
      _ = ((Finset.range (K + 1)).sum (fun a => ((q : ℝ)⁻¹) ^ a)) *
            (F'.sum (fun m' => (m' : ℝ)⁻¹)) := by
          dsimp [gPair]
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          dsimp
          exact (Finset.mul_sum _ _ _).symm
      _ ≤ (1 - (q : ℝ)⁻¹)⁻¹ * s.prod (fun p => (1 - (p : ℝ)⁻¹)⁻¹) :=
          mul_le_mul hgeom (ih hs_prime F' hF') (by positivity)
            (inv_nonneg.mpr (by
              have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.two_le
              have : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
              linarith))

private lemma p1_log_inv_one_sub_le {x : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.log ((1 - x)⁻¹) ≤ x + 2 * x ^ 2 := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by
    have : (1 - x) * (1 + x + 2 * x ^ 2) = 1 + x ^ 2 * (1 - 2 * x) := by ring
    rw [this]
    have h2 : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
    linarith
  have hinv_le : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    linarith
  have hexp : 1 + x + 2 * x ^ 2 ≤ Real.exp (x + 2 * x ^ 2) := by
    linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
  calc Real.log ((1 - x)⁻¹)
      ≤ Real.log (Real.exp (x + 2 * x ^ 2)) :=
        Real.log_le_log (inv_pos.mpr hpos) (le_trans hinv_le hexp)
    _ = x + 2 * x ^ 2 := Real.log_exp _

private lemma p1_sum_inv_sq_le_one (N : ℕ) :
    (Finset.Icc 2 N).sum (fun n => 1 / ((n : ℝ) ^ 2)) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : 1 ≤ N
    · suffices h : ∀ m : ℕ, 1 ≤ m →
          (Finset.Icc 2 m).sum (fun n => 1 / ((n : ℝ) ^ 2)) ≤ 1 - 1 / (m : ℝ) by
        have hstep := h (N + 1) (by omega)
        have hpos : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
        linarith
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      clear ih hN N hm
      induction k with
      | zero => simp
      | succ k ihk =>
        have h1 : 1 + (k + 1) = (1 + k) + 1 := by omega
        rw [h1, Finset.sum_Icc_succ_top (by omega : 2 ≤ (1 + k) + 1)]
        have hk_pos : (0 : ℝ) < ((1 + k : ℕ) : ℝ) := by positivity
        have hk1_pos : (0 : ℝ) < (((1 + k) + 1 : ℕ) : ℝ) := by positivity
        have hterm : 1 / ((((1 + k) + 1 : ℕ) : ℝ) ^ 2) ≤
            1 / ((1 + k : ℕ) : ℝ) - 1 / (((1 + k) + 1 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ hk_pos.ne' hk1_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          nlinarith
        linarith
    · have : N = 0 := by omega
      subst this
      simp

private lemma p1_mertens_nat_lower (N : ℕ) (hN : 3 ≤ N) :
    Real.log (Real.log (N : ℝ)) - 2 ≤
      (Nat.primesLE N).sum (fun p => (1 : ℝ) / (p : ℝ)) := by
  have hlog3 : 1 < Real.log (N : ℝ) := by
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hexp : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hN3
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  have hharm : Real.log (N : ℝ) ≤ (Finset.Icc 1 N).sum (fun m => (m : ℝ)⁻¹) := by
    have h1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ (harmonic N : ℝ) := log_add_one_le_harmonic N
    have h2 : (harmonic N : ℝ) = (Finset.Icc 1 N).sum (fun m => (m : ℝ)⁻¹) := by
      simp [harmonic_eq_sum_Icc]
    have h3 : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_succ N))
    linarith
  have hF : ∀ m ∈ Finset.Icc 1 N, 1 ≤ m ∧ ∀ p, Nat.Prime p → p ∣ m → p ∈ Nat.primesLE N := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨hm.1, fun p hp hpm => ?_⟩
    rw [Nat.mem_primesLE]
    exact ⟨le_trans (Nat.le_of_dvd hm.1 hpm) hm.2, hp⟩
  have heuler := p1_sum_inv_factored_le (Nat.primesLE N)
    (fun p hp => Nat.prime_of_mem_primesLE hp) (Finset.Icc 1 N) hF
  have hlogN_le : Real.log (N : ℝ) ≤ (Nat.primesLE N).prod (fun p => (1 - (p : ℝ)⁻¹)⁻¹) :=
    le_trans hharm heuler
  have hprod_ne : ∀ p ∈ Nat.primesLE N, ((1 - (p : ℝ)⁻¹)⁻¹ : ℝ) ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.two_le_of_mem_primesLE hp)
    have hp_inv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact inv_ne_zero (by linarith)
  have hlog_prod : Real.log (Real.log (N : ℝ)) ≤
      (Nat.primesLE N).sum (fun p => Real.log ((1 - (p : ℝ)⁻¹)⁻¹)) := by
    calc Real.log (Real.log (N : ℝ))
        ≤ Real.log ((Nat.primesLE N).prod (fun p => (1 - (p : ℝ)⁻¹)⁻¹)) :=
          Real.log_le_log (by linarith) hlogN_le
      _ = (Nat.primesLE N).sum (fun p => Real.log ((1 - (p : ℝ)⁻¹)⁻¹)) :=
          Real.log_prod hprod_ne
  have hsum_bound :
      (Nat.primesLE N).sum (fun p => Real.log ((1 - (p : ℝ)⁻¹)⁻¹)) ≤
        (Nat.primesLE N).sum (fun p => (1 : ℝ) / (p : ℝ)) + 2 := by
    calc (Nat.primesLE N).sum (fun p => Real.log ((1 - (p : ℝ)⁻¹)⁻¹))
        ≤ (Nat.primesLE N).sum (fun p => (p : ℝ)⁻¹ + 2 * ((p : ℝ)⁻¹) ^ 2) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.two_le_of_mem_primesLE hp)
          have hle : (p : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [inv_eq_one_div]
            exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
          exact p1_log_inv_one_sub_le (by positivity) hle
      _ = (Nat.primesLE N).sum (fun p => (1 : ℝ) / (p : ℝ)) +
            2 * (Nat.primesLE N).sum (fun p => 1 / ((p : ℝ) ^ 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl (fun p _ => by rw [one_div])
          · congr 1
            refine Finset.sum_congr rfl (fun p _ => by rw [inv_pow, one_div])
      _ ≤ (Nat.primesLE N).sum (fun p => (1 : ℝ) / (p : ℝ)) + 2 * 1 := by
          have hsub : Nat.primesLE N ⊆ Finset.Icc 2 N := by
            rw [Nat.primesLE_eq_filter_Icc_two]
            exact Finset.filter_subset _ _
          have hsq : (Nat.primesLE N).sum (fun p => 1 / ((p : ℝ) ^ 2)) ≤ 1 :=
            le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun p _ _ => div_nonneg zero_le_one (sq_nonneg (p : ℝ))))
              (p1_sum_inv_sq_le_one N)
          linarith
      _ = (Nat.primesLE N).sum (fun p => (1 : ℝ) / (p : ℝ)) + 2 := by ring
  linarith

private lemma p1_pow_div_dvd_factorial (p n : ℕ) (hp : 1 ≤ p) :
    p ^ (n / p) ∣ Nat.factorial n := by
  suffices h : ∀ k : ℕ, p ^ k ∣ Nat.factorial (k * p) by
    exact dvd_trans (h (n / p)) (Nat.factorial_dvd_factorial (Nat.div_mul_le_self n p))
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ (k + 1) * p := Nat.mul_pos (by omega) hp
    have hsplit : Nat.factorial ((k + 1) * p) =
        ((k + 1) * p) * Nat.factorial ((k + 1) * p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.factorial_succ, Nat.sub_add_cancel hpos]
    rw [pow_succ', mul_comm p (p ^ k), hsplit, mul_comm ((k + 1) * p)]
    refine Nat.mul_dvd_mul ?_ (dvd_mul_left p (k + 1))
    have hle : k * p ≤ (k + 1) * p - 1 := by
      have : k * p + p = (k + 1) * p := by ring
      omega
    exact dvd_trans ih (Nat.factorial_dvd_factorial hle)

private lemma p1_prod_pow_dvd_of_primes (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (e : ℕ → ℕ) (M : ℕ) (hdvd : ∀ p ∈ s, p ^ e p ∣ M) :
    s.prod (fun p => p ^ e p) ∣ M := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    have hq_prime : Nat.Prime q := hs q (Finset.mem_insert_self q s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq]
    have hcop : Nat.Coprime (q ^ e q) (s.prod (fun p => p ^ e p)) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hp_prime : Nat.Prime p := hs_prime p hp
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact Nat.coprime_pow_primes (e q) (e p) hq_prime hp_prime hne
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd q (Finset.mem_insert_self q s))
      (ih hs_prime (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private lemma p1_mertens_first_ub (n : ℕ) (hn : 1 ≤ n) :
    (Nat.primesLE n).sum (fun p => Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (n : ℝ) + 2 := by
  have hdvd : (Nat.primesLE n).prod (fun p => p ^ (n / p)) ∣ Nat.factorial n :=
    p1_prod_pow_dvd_of_primes (Nat.primesLE n) (fun p hp => Nat.prime_of_mem_primesLE hp)
      (fun p => n / p) (Nat.factorial n)
      (fun p hp => p1_pow_div_dvd_factorial p n (Nat.prime_of_mem_primesLE hp).one_le)
  have hle_nat : (Nat.primesLE n).prod (fun p => p ^ (n / p)) ≤ n ^ n :=
    le_trans (Nat.le_of_dvd (Nat.factorial_pos n) hdvd) (Nat.factorial_le_pow n)
  have hprod_pos : (0 : ℝ) < ((Nat.primesLE n).prod (fun p => p ^ (n / p)) : ℕ) := by
    rw [Nat.cast_pos]
    exact Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _)
  have hlog_le :
      (Nat.primesLE n).sum (fun p => ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
        (n : ℝ) * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log hprod_pos (by exact_mod_cast hle_nat :
      (((Nat.primesLE n).prod (fun p => p ^ (n / p)) : ℕ) : ℝ) ≤ ((n ^ n : ℕ) : ℝ))
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
        exact_mod_cast (pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero))] at h1
    push_cast at h1
    simpa only [Real.log_pow] using h1
  have hdiv_bound : ∀ p ∈ Nat.primesLE n,
      (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) ≤
        ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) + Real.log (p : ℝ) := by
    intro p hp
    have hp_pos : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
    have hpR_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hlt : n < (n / p + 1) * p := by
      have hmod := Nat.div_add_mod n p
      have hlt_mod : Nat.mod n p < p := Nat.mod_lt n hp_pos
      have : p * (n / p) + Nat.mod n p = n := hmod
      nlinarith
    have hR : (n : ℝ) ≤ (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by
      exact_mod_cast hlt.le
    have hdiv : (n : ℝ) / (p : ℝ) ≤ ((n / p : ℕ) : ℝ) + 1 := (div_le_iff₀ hpR_pos).mpr hR
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    have := mul_le_mul_of_nonneg_right hdiv hlogp_nn
    linarith [show (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) = ((n : ℝ) / (p : ℝ)) * Real.log (p : ℝ)
      by ring]
  have hsum := Finset.sum_le_sum hdiv_bound
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have htheta : (Nat.primesLE n).sum (fun p => Real.log (p : ℝ)) ≤ Real.log 4 * (n : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log n]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have hlog4_le2 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htotal :
      (n : ℝ) * (Nat.primesLE n).sum (fun p => Real.log (p : ℝ) / (p : ℝ)) ≤
        (n : ℝ) * (Real.log (n : ℝ) + 2) := by
    have h2n : Real.log 4 * (n : ℝ) ≤ 2 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hlog4_le2 (by positivity)
    linarith
  exact le_of_mul_le_mul_left htotal hnR_pos

private noncomputable def p1_aTerm (n : ℕ) : ℝ :=
  if Nat.Prime n then Real.log (n : ℝ) / (n : ℝ) else 0

private noncomputable def p1_ASum (n : ℕ) : ℝ :=
  (Finset.Icc 2 n).sum p1_aTerm

private lemma p1_ASum_eq (n : ℕ) :
    p1_ASum n = (Nat.primesLE n).sum (fun p => Real.log (p : ℝ) / (p : ℝ)) := by
  unfold p1_ASum p1_aTerm
  rw [Nat.primesLE_eq_filter_Icc_two, Finset.sum_filter]

private lemma p1_mertens_ab_identity (N : ℕ) (hN : 2 ≤ N) :
    (Finset.Icc 2 N).sum (fun n => p1_aTerm n / Real.log (n : ℝ)) =
      p1_ASum N / Real.log (N : ℝ) +
        (Finset.Icc 2 (N - 1)).sum
          (fun n => p1_ASum n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction k with
  | zero =>
    simp [p1_ASum]
  | succ k ih =>
    have h1 : 2 + (k + 1) = (2 + k) + 1 := by omega
    have h2 : (2 + k) + 1 - 1 = 2 + k := by omega
    have h3 : 2 + k - 1 + 1 = 2 + k := by omega
    rw [h1, Finset.sum_Icc_succ_top (by omega : 2 ≤ (2 + k) + 1), ih, h2]
    have hIcc : Finset.Icc 2 (2 + k) = insert (2 + k) (Finset.Icc 2 (2 + k - 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : 2 + k ∉ Finset.Icc 2 (2 + k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hAsucc : p1_ASum ((2 + k) + 1) = p1_ASum (2 + k) + p1_aTerm ((2 + k) + 1) := by
      unfold p1_ASum
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ (2 + k) + 1)]
    rw [hAsucc]
    ring

private lemma p1_mertens_telescope_ub (N : ℕ) (hN : 2 ≤ N) :
    (Finset.Icc 2 (N - 1)).sum
        (fun n => (Real.log (n : ℝ) + 2) *
          (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) ≤
      (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2)) +
        2 * (1 / Real.log 2 - 1 / Real.log (N : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h1 : 2 + (k + 1) - 1 = (2 + k - 1) + 1 := by omega
    have h2 : (2 + k - 1) + 1 = 2 + k := by omega
    have h3 : 2 + (k + 1) = (2 + k) + 1 := by omega
    rw [h1, Finset.sum_Icc_succ_top (by omega : 2 ≤ (2 + k - 1) + 1), h2, h3]
    set m : ℕ := 2 + k
    have hm2 : 2 ≤ m := by omega
    have hu : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hv : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
    have hlog_step : 1 - Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) ≤
        Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hv hu)
      rw [inv_div, Real.log_div hv.ne' hu.ne'] at h
      exact h
    have halg : (Real.log (m : ℝ) + 2) *
        (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
        (1 - Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ)) +
          2 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
      have hu_ne : Real.log (m : ℝ) ≠ 0 := hu.ne'
      have hv_ne : Real.log ((m + 1 : ℕ) : ℝ) ≠ 0 := hv.ne'
      field_simp
    linarith

private lemma p1_mertens_nat_upper (N : ℕ) (hN : 3 ≤ N) :
    (Nat.primesLE N).sum (fun p => (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (N : ℝ)) + (1 + 2 / Real.log 2 - Real.log (Real.log 2)) := by
  have hsum_eq :
      (Nat.primesLE N).sum (fun p => (1 : ℝ) / (p : ℝ)) =
        (Finset.Icc 2 N).sum (fun n => p1_aTerm n / Real.log (n : ℝ)) := by
    rw [Nat.primesLE_eq_filter_Icc_two, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    unfold p1_aTerm
    split_ifs with hp
    · have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      field_simp
    · simp
  rw [hsum_eq, p1_mertens_ab_identity N (by omega)]
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hAN : p1_ASum N / Real.log (N : ℝ) ≤ 1 + 2 / Real.log (N : ℝ) := by
    have h1 : p1_ASum N ≤ Real.log (N : ℝ) + 2 := by
      rw [p1_ASum_eq]
      exact p1_mertens_first_ub N (by omega)
    calc p1_ASum N / Real.log (N : ℝ)
        ≤ (Real.log (N : ℝ) + 2) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right h1 hlogN.le
      _ = 1 + 2 / Real.log (N : ℝ) := by
          rw [add_div, div_self hlogN.ne']
  have hmid :
      (Finset.Icc 2 (N - 1)).sum
          (fun n => p1_ASum n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) ≤
        (Finset.Icc 2 (N - 1)).sum
          (fun n => (Real.log (n : ℝ) + 2) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_le_sum (fun n hn => ?_)
    rw [Finset.mem_Icc] at hn
    have hu : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hv : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast (Nat.le_succ n))
    have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
      have : 1 / Real.log ((n + 1 : ℕ) : ℝ) ≤ 1 / Real.log (n : ℝ) :=
        one_div_le_one_div_of_le hu hv
      linarith
    have hAn : p1_ASum n ≤ Real.log (n : ℝ) + 2 := by
      rw [p1_ASum_eq]
      exact p1_mertens_first_ub n (by omega)
    exact mul_le_mul_of_nonneg_right hAn hdiff_nn
  have htele := p1_mertens_telescope_ub N (by omega)
  have hring : 2 * (1 / Real.log 2 - 1 / Real.log (N : ℝ)) =
      2 / Real.log 2 - 2 / Real.log (N : ℝ) := by ring
  linarith

theorem lemma_1a_mertens :
    ∃ K0 : ℝ, 0 < K0 ∧ ∀ z : ℝ, 3 ≤ z →
      |(Finset.sum ((Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime) (fun p => (1 : ℝ) / (p : ℝ)))
        - Real.log (Real.log z)| ≤ K0 := by
  set C_up : ℝ := 1 + 2 / Real.log 2 - Real.log (Real.log 2)
  set K0 : ℝ := max 4 (|C_up| + 2)
  refine ⟨K0, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left _ _), fun z hz => ?_⟩
  set N : ℕ := ⌊z⌋₊
  have hN3 : 3 ≤ N := Nat.le_floor hz
  have hset : (Finset.Icc 1 N).filter Nat.Prime = Nat.primesLE N :=
    (Nat.primesLE_eq_filter_Icc_one N).symm
  rw [hset]
  have hlow := p1_mertens_nat_lower N hN3
  have hup := p1_mertens_nat_upper N hN3
  have hNz : (N : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hz2N : z ≤ (N : ℝ) ^ 2 := by
    have h1 : z < (N : ℝ) + 1 := Nat.lt_floor_add_one z
    have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    nlinarith
  have hlogN1 : 1 < Real.log (N : ℝ) := by
    have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hexp : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hN3R
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  have hlogz_ge : Real.log (N : ℝ) ≤ Real.log z :=
    Real.log_le_log (by positivity) hNz
  have hlogz_le : Real.log z ≤ 2 * Real.log (N : ℝ) := by
    calc Real.log z ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by linarith) hz2N
      _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
  have hll_ge : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log z) :=
    Real.log_le_log (by linarith) hlogz_ge
  have hll_le : Real.log (Real.log z) ≤ Real.log (Real.log (N : ℝ)) + 1 := by
    calc Real.log (Real.log z)
        ≤ Real.log (2 * Real.log (N : ℝ)) := Real.log_le_log (by linarith) hlogz_le
      _ = Real.log 2 + Real.log (Real.log (N : ℝ)) :=
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith)
      _ ≤ 1 + Real.log (Real.log (N : ℝ)) := by linarith [Real.log_two_lt_d9]
      _ = Real.log (Real.log (N : ℝ)) + 1 := by ring
  have hCup_le : C_up ≤ |C_up| := le_abs_self C_up
  have hK4 : (4 : ℝ) ≤ K0 := le_max_left _ _
  have hKC : |C_up| + 2 ≤ K0 := le_max_right _ _
  rw [abs_le]
  constructor <;> linarith

private lemma p1_totient_inv_prod {n : ℕ} (hn : 1 ≤ n) :
    n.primeFactors.prod (fun p => (1 - (p : ℝ)⁻¹)⁻¹) = (n : ℝ) / (Nat.totient n : ℝ) := by
  have htot_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hR : (Nat.totient n : ℝ) = (n : ℝ) * n.primeFactors.prod (fun p => 1 - (p : ℝ)⁻¹) := by
    have hQ := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
    push_cast at hQ
    exact hQ
  have hprod_ne : n.primeFactors.prod (fun p => 1 - (p : ℝ)⁻¹) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hR
    linarith
  rw [Finset.prod_inv_distrib, inv_eq_one_div]
  rw [hR]
  field_simp

private def p1_sieveE (z d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun e => Squarefree e ∧ Nat.Coprime e d)

private lemma p1_mem_sieveE {z d e : ℕ} :
    e ∈ p1_sieveE z d ↔ (1 ≤ e ∧ e ≤ z) ∧ Squarefree e ∧ Nat.Coprime e d := by
  simp [p1_sieveE, Finset.mem_filter, Finset.mem_Icc]

private lemma p1_one_mem_sieveE {z d : ℕ} (hz : 1 ≤ z) : 1 ∈ p1_sieveE z d := by
  rw [p1_mem_sieveE]
  exact ⟨⟨le_rfl, hz⟩, squarefree_one, Nat.coprime_one_left d⟩

private lemma p1_sieveE_dvd_closed {z d e l : ℕ} (he : e ∈ p1_sieveE z d) (hle : l ∣ e) :
    l ∈ p1_sieveE z d := by
  rw [p1_mem_sieveE] at he ⊢
  have hl1 : 1 ≤ l := Nat.pos_of_dvd_of_pos hle he.1.1
  have hlz : l ≤ z := le_trans (Nat.le_of_dvd he.1.1 hle) he.1.2
  exact ⟨⟨hl1, hlz⟩, he.2.1.squarefree_of_dvd hle, he.2.2.coprime_dvd_left hle⟩

private noncomputable def p1_sieveG (z d : ℕ) : ℝ :=
  (p1_sieveE z d).sum (fun e => 1 / (Nat.totient e : ℝ))

private lemma p1_sieveG_pos {z d : ℕ} (hz : 1 ≤ z) : 0 < p1_sieveG z d := by
  unfold p1_sieveG
  have h1 : 1 ∈ p1_sieveE z d := p1_one_mem_sieveE hz
  have hle : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤
      (p1_sieveE z d).sum (fun e => 1 / (Nat.totient e : ℝ)) :=
    Finset.single_le_sum
      (f := fun e : ℕ => (1 : ℝ) / (Nat.totient e : ℝ))
      (fun e _ => div_nonneg zero_le_one (Nat.cast_nonneg (Nat.totient e))) h1
  simp only [Nat.totient_one, Nat.cast_one, div_one] at hle
  linarith

private def p1_rad (n : ℕ) : ℕ :=
  n.primeFactors.prod (fun p => p)

private lemma p1_sieveG_lower {z d : ℕ} (_hz : 1 ≤ z) (hd : 1 ≤ d) :
    ((Nat.totient d : ℝ) / (d : ℝ)) * Real.log ((z + 1 : ℕ) : ℝ) ≤ p1_sieveG z d := by
  set H : Finset ℕ := (Finset.Icc 1 z).filter (fun n => Nat.Coprime n d)
  have hrad_maps : ∀ n ∈ H, p1_rad n ∈ p1_sieveE z d := by
    intro n hn
    simp only [H, Finset.mem_filter, Finset.mem_Icc] at hn
    have hdvd : p1_rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hr1 : 1 ≤ p1_rad n := Nat.pos_of_dvd_of_pos hdvd hn.1.1
    have hrz : p1_rad n ≤ z := le_trans (Nat.le_of_dvd hn.1.1 hdvd) hn.1.2
    rw [p1_mem_sieveE]
    exact ⟨⟨hr1, hrz⟩, Nat.squarefree_prod_primeFactors n, hn.2.coprime_dvd_left hdvd⟩
  have hH_le_G : H.sum (fun n => (n : ℝ)⁻¹) ≤ p1_sieveG z d := by
    rw [← Finset.sum_fiberwise_of_maps_to hrad_maps]
    unfold p1_sieveG
    refine Finset.sum_le_sum (fun e he => ?_)
    have he1 : 1 ≤ e := (p1_mem_sieveE.mp he).1.1
    have heR_ne : (e : ℝ) ≠ 0 := by positivity
    set He : Finset ℕ := H.filter (fun n => p1_rad n = e)
    set Fe : Finset ℕ := He.image (fun n => n / e)
    have hedvd : ∀ n ∈ He, e ∣ n := by
      intro n hn
      simp only [He, Finset.mem_filter] at hn
      rw [← hn.2]
      exact Nat.prod_primeFactors_dvd n
    have hinj : Set.InjOn (fun n : ℕ => n / e) ↑He := by
      intro n1 hn1 n2 hn2 hq
      dsimp at hq
      have h1 : e * (n1 / e) = n1 := Nat.mul_div_cancel' (hedvd n1 hn1)
      have h2 : e * (n2 / e) = n2 := Nat.mul_div_cancel' (hedvd n2 hn2)
      rw [← h1, ← h2, hq]
    have hFe : ∀ m ∈ Fe, 1 ≤ m ∧ ∀ p, Nat.Prime p → p ∣ m → p ∈ e.primeFactors := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      have hn_mem : n ∈ H ∧ p1_rad n = e := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_mem.1).1).1
      have hdiv_e : e ∣ n := hedvd n hn
      have hm1 : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd hn1 hdiv_e) he1
      refine ⟨hm1, fun p hp hpm => ?_⟩
      have hpn : p ∣ n := dvd_trans hpm (Nat.div_dvd_of_dvd hdiv_e)
      have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
      have hpf_eq : e.primeFactors = n.primeFactors := by
        rw [← hn_mem.2]
        exact Nat.primeFactors_prod_primeFactors n
      rwa [hpf_eq]
    have hsum_He : He.sum (fun n => (n : ℝ)⁻¹) = (e : ℝ)⁻¹ * Fe.sum (fun m => (m : ℝ)⁻¹) := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have h1 : e * (n / e) = n := Nat.mul_div_cancel' (hedvd n hn)
      conv_lhs => rw [← h1]
      push_cast
      rw [mul_inv]
    rw [hsum_He]
    have hFe_le : Fe.sum (fun m => (m : ℝ)⁻¹) ≤ (e : ℝ) / (Nat.totient e : ℝ) := by
      calc Fe.sum (fun m => (m : ℝ)⁻¹)
          ≤ e.primeFactors.prod (fun p => (1 - (p : ℝ)⁻¹)⁻¹) :=
            p1_sum_inv_factored_le e.primeFactors
              (fun p hp => Nat.prime_of_mem_primeFactors hp) Fe hFe
        _ = (e : ℝ) / (Nat.totient e : ℝ) := p1_totient_inv_prod he1
    calc (e : ℝ)⁻¹ * Fe.sum (fun m => (m : ℝ)⁻¹)
        ≤ (e : ℝ)⁻¹ * ((e : ℝ) / (Nat.totient e : ℝ)) :=
          mul_le_mul_of_nonneg_left hFe_le (by positivity)
      _ = 1 / (Nat.totient e : ℝ) := by
          field_simp
  let uFn : ℕ → ℕ := fun k => d.primeFactors.prod (fun p => p ^ (k.factorization p))
  set Fu : Finset ℕ := (Finset.Icc 1 z).image uFn
  have hu_dvd : ∀ k : ℕ, uFn k ∣ k := by
    intro k
    exact p1_prod_pow_dvd_of_primes d.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun p => k.factorization p) k
      (fun p _ => Nat.ordProj_dvd k p)
  have hdvd_prod_primes : ∀ (s : Finset ℕ), (∀ q ∈ s, Nat.Prime q) →
      ∀ (e : ℕ → ℕ) (p : ℕ), Nat.Prime p → p ∣ s.prod (fun q => q ^ e q) → p ∈ s := by
    intro s hs e p hp
    induction s using Finset.induction_on with
    | empty =>
      simp [hp.not_dvd_one]
    | insert q s hq ih =>
      rw [Finset.prod_insert hq]
      intro hdvd_mul
      rcases hp.dvd_mul.mp hdvd_mul with hpq | hps
      · have hq_prime : Nat.Prime q := hs q (Finset.mem_insert_self q s)
        have hp_dvd_q : p ∣ q := hp.dvd_of_dvd_pow hpq
        have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hp_dvd_q
        exact Finset.mem_insert.mpr (Or.inl hp_eq_q)
      · exact Finset.mem_insert_of_mem
          (ih (fun r hr => hs r (Finset.mem_insert_of_mem hr)) hps)
  have hFu_fact : ∀ u ∈ Fu, 1 ≤ u ∧ ∀ p, Nat.Prime p → p ∣ u → p ∈ d.primeFactors := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    have hu1 : 1 ≤ uFn k := Nat.pos_of_dvd_of_pos (hu_dvd k) hk.1
    refine ⟨hu1, fun p hp hpu => ?_⟩
    exact hdvd_prod_primes d.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq)
      (fun q => k.factorization q) p hp hpu
  have hmap_Icc : ∀ k ∈ Finset.Icc 1 z, (uFn k, k / uFn k) ∈ Fu ×ˢ H := by
    intro k hk
    rw [Finset.mem_product]
    refine ⟨Finset.mem_image_of_mem _ hk, ?_⟩
    rw [Finset.mem_Icc] at hk
    have hdvd : uFn k ∣ k := hu_dvd k
    have hu1 : 1 ≤ uFn k := Nat.pos_of_dvd_of_pos hdvd hk.1
    have hn1 : 1 ≤ k / uFn k := Nat.div_pos (Nat.le_of_dvd hk.1 hdvd) hu1
    have hnz : k / uFn k ≤ z := le_trans (Nat.div_le_self k _) hk.2
    have hcop : Nat.Coprime (k / uFn k) d := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpn : p ∣ k / uFn k := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpd : p ∣ d := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
      have hpow_dvd_u : p ^ (k.factorization p) ∣ uFn k :=
        Finset.dvd_prod_of_mem (fun q => q ^ (k.factorization q)) hp_mem
      have hmul_dvd : p ^ (k.factorization p) * p ∣ k := by
        calc p ^ (k.factorization p) * p
            ∣ uFn k * (k / uFn k) := Nat.mul_dvd_mul hpow_dvd_u hpn
          _ = k := Nat.mul_div_cancel' hdvd
      obtain ⟨t, ht⟩ := hmul_dvd
      have hdiv_eq : k / p ^ (k.factorization p) = p * t := by
        have hk_eq : k = (p * t) * p ^ (k.factorization p) := by linarith
        conv_lhs =>
          arg 1
          rw [hk_eq]
        exact Nat.mul_div_left (p * t) (pow_pos hp.pos _)
      have hp_ord : p ∣ k / p ^ (k.factorization p) := ⟨t, hdiv_eq⟩
      exact Nat.not_dvd_ordCompl hp (by omega) hp_ord
    simp only [H, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hn1, hnz⟩, hcop⟩
  have hinj_Icc : Set.InjOn (fun k : ℕ => (uFn k, k / uFn k)) ↑(Finset.Icc 1 z) := by
    intro k1 _ k2 _ heq
    simp only [Prod.mk.injEq] at heq
    have h1 : uFn k1 * (k1 / uFn k1) = k1 := Nat.mul_div_cancel' (hu_dvd k1)
    have h2 : uFn k2 * (k2 / uFn k2) = k2 := Nat.mul_div_cancel' (hu_dvd k2)
    calc k1 = uFn k1 * (k1 / uFn k1) := h1.symm
      _ = uFn k2 * (k2 / uFn k2) := by rw [heq.2, heq.1]
      _ = k2 := h2
  have hharm_le : Real.log ((z + 1 : ℕ) : ℝ) ≤
      ((d : ℝ) / (Nat.totient d : ℝ)) * H.sum (fun n => (n : ℝ)⁻¹) := by
    have h1 : Real.log ((z + 1 : ℕ) : ℝ) ≤ (Finset.Icc 1 z).sum (fun k => (k : ℝ)⁻¹) := by
      have h := log_add_one_le_harmonic z
      simpa [harmonic_eq_sum_Icc] using h
    have h2 : (Finset.Icc 1 z).sum (fun k => (k : ℝ)⁻¹) ≤
        (Fu.sum (fun u => (u : ℝ)⁻¹)) * (H.sum (fun n => (n : ℝ)⁻¹)) := by
      let gPair : ℕ × ℕ → ℝ := fun p => (p.1 : ℝ)⁻¹ * (p.2 : ℝ)⁻¹
      let fMap : ℕ → ℕ × ℕ := fun k => (uFn k, k / uFn k)
      calc (Finset.Icc 1 z).sum (fun k => (k : ℝ)⁻¹)
          = (Finset.Icc 1 z).sum (fun k => gPair (fMap k)) := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              dsimp [gPair, fMap]
              have hk_eq : uFn k * (k / uFn k) = k := Nat.mul_div_cancel' (hu_dvd k)
              conv_lhs => rw [← hk_eq]
              push_cast
              rw [mul_inv]
        _ = ((Finset.Icc 1 z).image fMap).sum gPair := (Finset.sum_image hinj_Icc).symm
        _ ≤ (Fu ×ˢ H).sum gPair :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap_Icc)
              (fun p _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p.1))
                (inv_nonneg.mpr (Nat.cast_nonneg p.2)))
        _ = (Fu.sum (fun u => (u : ℝ)⁻¹)) * (H.sum (fun n => (n : ℝ)⁻¹)) := by
            dsimp [gPair]
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            dsimp
            exact (Finset.mul_sum _ _ _).symm
    have h3 : Fu.sum (fun u => (u : ℝ)⁻¹) ≤ (d : ℝ) / (Nat.totient d : ℝ) := by
      calc Fu.sum (fun u => (u : ℝ)⁻¹)
          ≤ d.primeFactors.prod (fun p => (1 - (p : ℝ)⁻¹)⁻¹) :=
            p1_sum_inv_factored_le d.primeFactors
              (fun p hp => Nat.prime_of_mem_primeFactors hp) Fu hFu_fact
        _ = (d : ℝ) / (Nat.totient d : ℝ) := p1_totient_inv_prod hd
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right h3 (by positivity)))
  have htot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hd)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  calc ((Nat.totient d : ℝ) / (d : ℝ)) * Real.log ((z + 1 : ℕ) : ℝ)
      ≤ ((Nat.totient d : ℝ) / (d : ℝ)) *
          (((d : ℝ) / (Nat.totient d : ℝ)) * H.sum (fun n => (n : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hharm_le (by positivity)
    _ = H.sum (fun n => (n : ℝ)⁻¹) := by
        field_simp
    _ ≤ p1_sieveG z d := hH_le_G

private lemma p1_sum_moebius_divisors (n : ℕ) :
    (Nat.divisors n).sum (fun h => (ArithmeticFunction.moebius (n / h) : ℤ)) =
      if n = 1 then 1 else 0 := by
  rw [Nat.sum_div_divisors n (fun x => (ArithmeticFunction.moebius x : ℤ)),
    ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

private noncomputable def p1_sieveY (z d l : ℕ) : ℝ :=
  if l ∈ p1_sieveE z d then
    ((ArithmeticFunction.moebius l : ℤ) : ℝ) / ((Nat.totient l : ℝ) * p1_sieveG z d)
  else 0

private noncomputable def p1_sieveLam (z d e : ℕ) : ℝ :=
  if e ∈ p1_sieveE z d then
    (e : ℝ) * ((p1_sieveE z d).filter (fun l => e ∣ l)).sum
      (fun l => ((ArithmeticFunction.moebius (l / e) : ℤ) : ℝ) * p1_sieveY z d l)
  else 0

private lemma p1_moebius_sq_real {l : ℕ} (hl : Squarefree l) :
    ((ArithmeticFunction.moebius l : ℤ) : ℝ) * ((ArithmeticFunction.moebius l : ℤ) : ℝ) = 1 := by
  have hsq : (ArithmeticFunction.moebius l : ℤ) ^ 2 = 1 :=
    ArithmeticFunction.moebius_sq_eq_one_of_squarefree hl
  have hR : (((ArithmeticFunction.moebius l : ℤ) ^ 2 : ℤ) : ℝ) = 1 := by exact_mod_cast hsq
  push_cast at hR
  linarith [sq ((ArithmeticFunction.moebius l : ℤ) : ℝ)]

private lemma p1_sieveLam_one {z d : ℕ} (hz : 1 ≤ z) : p1_sieveLam z d 1 = 1 := by
  have h1 : 1 ∈ p1_sieveE z d := p1_one_mem_sieveE hz
  have hG_pos : 0 < p1_sieveG z d := p1_sieveG_pos hz
  unfold p1_sieveLam
  simp only [h1, ↓reduceIte, Nat.cast_one, one_mul]
  have hfilt : (p1_sieveE z d).filter (fun l => 1 ∣ l) = p1_sieveE z d :=
    Finset.filter_true_of_mem (fun l _ => one_dvd l)
  rw [hfilt]
  have hcongr : (p1_sieveE z d).sum
      (fun l => ((ArithmeticFunction.moebius (l / 1) : ℤ) : ℝ) * p1_sieveY z d l) =
      (p1_sieveE z d).sum (fun l => (1 / (Nat.totient l : ℝ)) / p1_sieveG z d) := by
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [Nat.div_one]
    unfold p1_sieveY
    simp only [hl, ↓reduceIte]
    have hsq : Squarefree l := (p1_mem_sieveE.mp hl).2.1
    have hm2 := p1_moebius_sq_real hsq
    calc ((ArithmeticFunction.moebius l : ℤ) : ℝ) *
          (((ArithmeticFunction.moebius l : ℤ) : ℝ) / ((Nat.totient l : ℝ) * p1_sieveG z d))
        = (((ArithmeticFunction.moebius l : ℤ) : ℝ) *
            ((ArithmeticFunction.moebius l : ℤ) : ℝ)) /
          ((Nat.totient l : ℝ) * p1_sieveG z d) := by ring
      _ = 1 / ((Nat.totient l : ℝ) * p1_sieveG z d) := by rw [hm2]
      _ = (1 / (Nat.totient l : ℝ)) / p1_sieveG z d := by rw [div_div]
  rw [hcongr, ← Finset.sum_div]
  exact div_self hG_pos.ne'

private lemma p1_sieveLam_inv_y {z d k : ℕ} (hk : k ∈ p1_sieveE z d) :
    ((p1_sieveE z d).filter (fun e => k ∣ e)).sum (fun e => p1_sieveLam z d e / (e : ℝ)) =
      p1_sieveY z d k := by
  have hk1 : 1 ≤ k := (p1_mem_sieveE.mp hk).1.1
  have h1 : ((p1_sieveE z d).filter (fun e => k ∣ e)).sum (fun e => p1_sieveLam z d e / (e : ℝ)) =
      (p1_sieveE z d).sum (fun e => (p1_sieveE z d).sum (fun l =>
        if k ∣ e ∧ e ∣ l then
          ((ArithmeticFunction.moebius (l / e) : ℤ) : ℝ) * p1_sieveY z d l
        else 0)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e he => ?_)
    split_ifs with hke
    · unfold p1_sieveLam
      simp only [he, ↓reduceIte]
      have he_ne : (e : ℝ) ≠ 0 := by
        have := (p1_mem_sieveE.mp he).1.1
        positivity
      rw [mul_div_cancel_left₀ _ he_ne, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp [hke]
    · symm
      refine Finset.sum_eq_zero (fun l _ => ?_)
      simp [hke]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ l ∈ p1_sieveE z d,
      (p1_sieveE z d).sum (fun e =>
        if k ∣ e ∧ e ∣ l then
          ((ArithmeticFunction.moebius (l / e) : ℤ) : ℝ) * p1_sieveY z d l
        else 0) = if l = k then p1_sieveY z d k else 0 := by
    intro l hl
    have hl1 : 1 ≤ l := (p1_mem_sieveE.mp hl).1.1
    by_cases hkl : k ∣ l
    · have hfilt_eq : (p1_sieveE z d).filter (fun e => k ∣ e ∧ e ∣ l) =
          (Nat.divisors (l / k)).image (fun h => k * h) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
        constructor
        · rintro ⟨_, hke, hel⟩
          have hlk0 : l / k ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hl1 hkl) hk1).ne'
          obtain ⟨t, ht⟩ := hel
          have hdiv_lk : l / k = (e / k) * t := by
            have hl_eq : l = ((e / k) * t) * k := by
              calc l = e * t := ht
                _ = (k * (e / k)) * t := by rw [Nat.mul_div_cancel' hke]
                _ = ((e / k) * t) * k := by ring
            rw [hl_eq]
            exact Nat.mul_div_left ((e / k) * t) hk1
          exact ⟨e / k, ⟨⟨t, hdiv_lk⟩, hlk0⟩, Nat.mul_div_cancel' hke⟩
        · rintro ⟨h, ⟨h_dvd, _⟩, rfl⟩
          have hkh_dvd_l : k * h ∣ l := by
            calc k * h ∣ k * (l / k) := Nat.mul_dvd_mul_left k h_dvd
              _ = l := Nat.mul_div_cancel' hkl
          exact ⟨p1_sieveE_dvd_closed hl hkh_dvd_l, dvd_mul_right k h, hkh_dvd_l⟩
      have hinj : Set.InjOn (fun h : ℕ => k * h) ↑(Nat.divisors (l / k)) :=
        fun h1 _ h2 _ heq => Nat.eq_of_mul_eq_mul_left hk1 heq
      rw [← Finset.sum_filter, hfilt_eq, Finset.sum_image hinj, ← Finset.sum_mul]
      have hdiv_congr : (Nat.divisors (l / k)).sum
          (fun h => ((ArithmeticFunction.moebius (l / (k * h)) : ℤ) : ℝ)) =
          (((Nat.divisors (l / k)).sum
            (fun h => (ArithmeticFunction.moebius ((l / k) / h) : ℤ)) : ℤ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [Nat.div_div_eq_div_mul]
      rw [hdiv_congr, p1_sum_moebius_divisors (l / k)]
      have hlk_one : l / k = 1 ↔ l = k := by
        constructor
        · intro hq
          calc l = k * (l / k) := (Nat.mul_div_cancel' hkl).symm
            _ = k * 1 := by rw [hq]
            _ = k := mul_one k
        · rintro rfl
          exact Nat.div_self hk1
      split_ifs with hc1 hc2 hc2
      · rw [hlk_one.mp hc1]
        simp
      · exact False.elim (hc2 (hlk_one.mp hc1))
      · exact False.elim (hc1 (hlk_one.mpr hc2))
      · simp
    · have hne : l ≠ k := fun h => hkl (h ▸ dvd_rfl)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero (fun e _ => ?_)
      split_ifs with h
      · exact False.elim (hkl (dvd_trans h.1 h.2))
      · rfl
  rw [Finset.sum_congr rfl h2]
  simp [hk]

private lemma p1_sieve_quad_form {z d : ℕ} (hz : 1 ≤ z) :
    (p1_sieveE z d).sum (fun e => (p1_sieveE z d).sum
      (fun f => p1_sieveLam z d e * p1_sieveLam z d f / (Nat.lcm e f : ℝ))) =
      1 / p1_sieveG z d := by
  have hG_pos : 0 < p1_sieveG z d := p1_sieveG_pos hz
  have h1 : ∀ e ∈ p1_sieveE z d, ∀ f ∈ p1_sieveE z d,
      p1_sieveLam z d e * p1_sieveLam z d f / (Nat.lcm e f : ℝ) =
        (p1_sieveE z d).sum (fun k =>
          if k ∣ e ∧ k ∣ f then
            (Nat.totient k : ℝ) * (p1_sieveLam z d e / (e : ℝ)) *
              (p1_sieveLam z d f / (f : ℝ))
          else 0) := by
    intro e he f hf
    have he1 : 1 ≤ e := (p1_mem_sieveE.mp he).1.1
    have hf1 : 1 ≤ f := (p1_mem_sieveE.mp hf).1.1
    have he_ne : (e : ℝ) ≠ 0 := by positivity
    have hf_ne : (f : ℝ) ≠ 0 := by positivity
    have hlcm_pos : 0 < Nat.lcm e f := Nat.lcm_pos he1 hf1
    have hlcm_ne : (Nat.lcm e f : ℝ) ≠ 0 := by positivity
    have hgl : (Nat.gcd e f : ℝ) * (Nat.lcm e f : ℝ) = (e : ℝ) * (f : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm e f
    have hdiv_eq : Nat.divisors (Nat.gcd e f) =
        (p1_sieveE z d).filter (fun k => k ∣ e ∧ k ∣ f) := by
      ext k
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hke, hkf⟩, _⟩
        exact ⟨p1_sieveE_dvd_closed he hke, hke, hkf⟩
      · rintro ⟨_, hke, hkf⟩
        exact ⟨⟨hke, hkf⟩, (Nat.gcd_pos_of_pos_left f he1).ne'⟩
    have hgcd_sum : (Nat.gcd e f : ℝ) =
        (p1_sieveE z d).sum (fun k => if k ∣ e ∧ k ∣ f then (Nat.totient k : ℝ) else 0) := by
      have htot : (Nat.gcd e f : ℝ) =
          (Nat.divisors (Nat.gcd e f)).sum (fun k => (Nat.totient k : ℝ)) := by
        exact_mod_cast (Nat.sum_totient (Nat.gcd e f)).symm
      rw [htot, hdiv_eq, Finset.sum_filter]
    have hfrac : p1_sieveLam z d e * p1_sieveLam z d f / (Nat.lcm e f : ℝ) =
        (Nat.gcd e f : ℝ) * ((p1_sieveLam z d e / (e : ℝ)) *
          (p1_sieveLam z d f / (f : ℝ))) := by
      have hgcd_pos : (0 : ℝ) < (Nat.gcd e f : ℝ) := by
        exact_mod_cast (Nat.gcd_pos_of_pos_left f he1)
      have hlcm_eq : (Nat.lcm e f : ℝ) = ((e : ℝ) * (f : ℝ)) / (Nat.gcd e f : ℝ) := by
        rw [eq_div_iff hgcd_pos.ne', mul_comm, hgl]
      rw [hlcm_eq]
      field_simp
    rw [hfrac, hgcd_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs <;> ring
  have h2 : (p1_sieveE z d).sum (fun e => (p1_sieveE z d).sum
      (fun f => p1_sieveLam z d e * p1_sieveLam z d f / (Nat.lcm e f : ℝ))) =
      (p1_sieveE z d).sum (fun e => (p1_sieveE z d).sum (fun f =>
        (p1_sieveE z d).sum (fun k =>
          if k ∣ e ∧ k ∣ f then
            (Nat.totient k : ℝ) * (p1_sieveLam z d e / (e : ℝ)) *
              (p1_sieveLam z d f / (f : ℝ))
          else 0))) :=
    Finset.sum_congr rfl (fun e he => Finset.sum_congr rfl (fun f hf => h1 e he f hf))
  rw [h2]
  conv_lhs =>
    arg 2
    ext e
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have h3 : ∀ k ∈ p1_sieveE z d,
      (p1_sieveE z d).sum (fun e => (p1_sieveE z d).sum (fun f =>
        if k ∣ e ∧ k ∣ f then
          (Nat.totient k : ℝ) * (p1_sieveLam z d e / (e : ℝ)) *
            (p1_sieveLam z d f / (f : ℝ))
        else 0)) =
      (1 / (Nat.totient k : ℝ)) / ((p1_sieveG z d) ^ 2) := by
    intro k hk
    have hk_fact :
        (p1_sieveE z d).sum (fun e => (p1_sieveE z d).sum (fun f =>
          if k ∣ e ∧ k ∣ f then
            (Nat.totient k : ℝ) * (p1_sieveLam z d e / (e : ℝ)) *
              (p1_sieveLam z d f / (f : ℝ))
          else 0)) =
        (Nat.totient k : ℝ) *
          (((p1_sieveE z d).filter (fun e => k ∣ e)).sum
            (fun e => p1_sieveLam z d e / (e : ℝ))) ^ 2 := by
      rw [sq, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      by_cases hke : k ∣ e <;> by_cases hkf : k ∣ f <;> simp [hke, hkf, mul_assoc]
    rw [hk_fact, p1_sieveLam_inv_y hk]
    unfold p1_sieveY
    simp only [hk, ↓reduceIte]
    have hsq : Squarefree k := (p1_mem_sieveE.mp hk).2.1
    have hm2 := p1_moebius_sq_real hsq
    have htk_pos : (0 : ℝ) < (Nat.totient k : ℝ) := by
      exact_mod_cast (Nat.totient_pos.mpr (p1_mem_sieveE.mp hk).1.1)
    have htk_ne : (Nat.totient k : ℝ) ≠ 0 := htk_pos.ne'
    have hG_ne : p1_sieveG z d ≠ 0 := hG_pos.ne'
    rw [div_pow, sq ((ArithmeticFunction.moebius k : ℤ) : ℝ), hm2]
    field_simp
  rw [Finset.sum_congr rfl h3, ← Finset.sum_div]
  change p1_sieveG z d / ((p1_sieveG z d) ^ 2) = 1 / p1_sieveG z d
  have hG_ne : p1_sieveG z d ≠ 0 := hG_pos.ne'
  field_simp

private lemma p1_sieveLam_abs_sum {z d : ℕ} (hz : 1 ≤ z) :
    (p1_sieveE z d).sum (fun e => |p1_sieveLam z d e|) ≤ (z : ℝ) ^ 2 := by
  have hG_pos : 0 < p1_sieveG z d := p1_sieveG_pos hz
  have hterm : ∀ e ∈ p1_sieveE z d, |p1_sieveLam z d e| ≤ (z : ℝ) := by
    intro e he
    obtain ⟨⟨he1, hez⟩, _, _⟩ := p1_mem_sieveE.mp he
    have hte_pos : (0 : ℝ) < (Nat.totient e : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr he1)
    have hte_ge1 : (1 : ℝ) ≤ (Nat.totient e : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr he1)
    unfold p1_sieveLam
    simp only [he, ↓reduceIte]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (e : ℝ))]
    set Fe : Finset ℕ := (p1_sieveE z d).filter (fun l => e ∣ l)
    have hinj : Set.InjOn (fun l : ℕ => l / e) ↑Fe := by
      intro l1 hl1 l2 hl2 hq
      dsimp at hq
      have h1 : e * (l1 / e) = l1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hl1).2
      have h2 : e * (l2 / e) = l2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hl2).2
      rw [← h1, ← h2, hq]
    have hmap : ∀ l ∈ Fe, l / e ∈ p1_sieveE z d := by
      intro l hl
      obtain ⟨hlE, hel⟩ := Finset.mem_filter.mp hl
      exact p1_sieveE_dvd_closed hlE (Nat.div_dvd_of_dvd hel)
    have hsum_le :
        |Fe.sum (fun l => ((ArithmeticFunction.moebius (l / e) : ℤ) : ℝ) * p1_sieveY z d l)| ≤
          1 / (Nat.totient e : ℝ) := by
      calc |Fe.sum (fun l => ((ArithmeticFunction.moebius (l / e) : ℤ) : ℝ) * p1_sieveY z d l)|
          ≤ Fe.sum (fun l => |((ArithmeticFunction.moebius (l / e) : ℤ) : ℝ) * p1_sieveY z d l|) :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ Fe.sum (fun l => (1 / ((Nat.totient e : ℝ) * p1_sieveG z d)) *
              (1 / (Nat.totient (l / e) : ℝ))) := by
            refine Finset.sum_le_sum (fun l hl => ?_)
            obtain ⟨hlE, hel⟩ := Finset.mem_filter.mp hl
            unfold p1_sieveY
            simp only [hlE, ↓reduceIte]
            rw [abs_mul, abs_div,
              abs_of_pos (mul_pos (by exact_mod_cast (Nat.totient_pos.mpr (p1_mem_sieveE.mp hlE).1.1)) hG_pos)]
            have hsq_l : Squarefree l := (p1_mem_sieveE.mp hlE).2.1
            have hl_eq : e * (l / e) = l := Nat.mul_div_cancel' hel
            have hcop_et : Nat.Coprime e (l / e) := by
              rw [← hl_eq] at hsq_l
              exact Nat.coprime_of_squarefree_mul hsq_l
            have htot_mul : (Nat.totient l : ℝ) =
                (Nat.totient e : ℝ) * (Nat.totient (l / e) : ℝ) := by
              conv_lhs => rw [← hl_eq]
              exact_mod_cast Nat.totient_mul hcop_et
            have hm1 : |((ArithmeticFunction.moebius (l / e) : ℤ) : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := l / e)
            have hm2 : |((ArithmeticFunction.moebius l : ℤ) : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := l)
            have hm_prod :
                |((ArithmeticFunction.moebius (l / e) : ℤ) : ℝ)| *
                  |((ArithmeticFunction.moebius l : ℤ) : ℝ)| ≤ 1 := by
              calc |((ArithmeticFunction.moebius (l / e) : ℤ) : ℝ)| *
                    |((ArithmeticFunction.moebius l : ℤ) : ℝ)|
                  ≤ 1 * 1 := mul_le_mul hm1 hm2 (abs_nonneg _) zero_le_one
                _ = 1 := mul_one 1
            rw [mul_div_assoc', htot_mul]
            calc (|((ArithmeticFunction.moebius (l / e) : ℤ) : ℝ)| *
                    |((ArithmeticFunction.moebius l : ℤ) : ℝ)|) /
                  ((Nat.totient e : ℝ) * (Nat.totient (l / e) : ℝ) * p1_sieveG z d)
                ≤ 1 / ((Nat.totient e : ℝ) * (Nat.totient (l / e) : ℝ) * p1_sieveG z d) :=
                  div_le_div_of_nonneg_right hm_prod (by
                    have htle : (0 : ℝ) < (Nat.totient (l / e) : ℝ) := by
                      exact_mod_cast (Nat.totient_pos.mpr (p1_mem_sieveE.mp (hmap l hl)).1.1)
                    positivity)
              _ = (1 / ((Nat.totient e : ℝ) * p1_sieveG z d)) *
                    (1 / (Nat.totient (l / e) : ℝ)) := by ring
        _ = (1 / ((Nat.totient e : ℝ) * p1_sieveG z d)) *
              (Fe.image (fun l : ℕ => l / e)).sum (fun t => 1 / (Nat.totient t : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_image hinj]
        _ ≤ (1 / ((Nat.totient e : ℝ) * p1_sieveG z d)) * p1_sieveG z d := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr hmap)
              (fun t _ _ => div_nonneg zero_le_one (Nat.cast_nonneg (Nat.totient t)))
        _ = 1 / (Nat.totient e : ℝ) := by
            have hG_ne : p1_sieveG z d ≠ 0 := hG_pos.ne'
            field_simp
    calc (e : ℝ) * |Fe.sum (fun l => ((ArithmeticFunction.moebius (l / e) : ℤ) : ℝ) * p1_sieveY z d l)|
        ≤ (e : ℝ) * (1 / (Nat.totient e : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (e : ℝ) / (Nat.totient e : ℝ) := by ring
      _ ≤ (e : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hte_ge1
      _ = (e : ℝ) := div_one _
      _ ≤ (z : ℝ) := by exact_mod_cast hez
  have hcard : ((p1_sieveE z d).card : ℝ) ≤ (z : ℝ) := by
    have hle : (p1_sieveE z d).card ≤ (Finset.Icc 1 z).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
    exact_mod_cast hle
  calc (p1_sieveE z d).sum (fun e => |p1_sieveLam z d e|)
      ≤ (p1_sieveE z d).sum (fun _ => (z : ℝ)) := Finset.sum_le_sum hterm
    _ = ((p1_sieveE z d).card : ℝ) * (z : ℝ) := by simp
    _ ≤ (z : ℝ) * (z : ℝ) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (z : ℝ) ^ 2 := (sq (z : ℝ)).symm

private lemma p1_ap_mod_count_approx (P Q r : ℕ) (hQ : 1 ≤ Q) (hr : r < Q) :
    |((((Finset.Icc 1 P).filter (fun n => Nat.mod n Q = r)).card : ℕ) : ℝ) -
      (P : ℝ) / (Q : ℝ)| ≤ 1 := by
  set r' : ℕ := if r = 0 then Q - 1 else r - 1
  have hr'_lt : r' < Q := by
    dsimp [r']
    split_ifs <;> omega
  have hr'_succ_mod : Nat.mod (r' + 1) Q = r := by
    dsimp [r']
    split_ifs with hr0
    · subst hr0
      rw [Nat.sub_add_cancel hQ]
      exact (Nat.mod_self Q : Nat.mod Q Q = 0)
    · have hr1 : 1 ≤ r := by omega
      rw [Nat.sub_add_cancel hr1]
      exact (Nat.mod_eq_of_lt hr : Nat.mod r Q = r)
  have hr'_mod_self : Nat.mod r' Q = r' := (Nat.mod_eq_of_lt hr'_lt : Nat.mod r' Q = r')
  set S1 : Finset ℕ := (Finset.Icc 1 P).filter (fun n => Nat.mod n Q = r)
  set S0 : Finset ℕ := (Finset.range P).filter (fun j => Nat.mod j Q = r')
  have hcard_eq : S1.card = S0.card := by
    have himg : S0.image (fun j => j + 1) = S1 := by
      ext n
      simp only [S0, S1, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨j, ⟨hjP, hjmod⟩, rfl⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hm1 : j ≡ r' [MOD Q] := by
          change Nat.mod j Q = Nat.mod r' Q
          rw [hjmod, hr'_mod_self]
        have hm2 : Nat.mod (j + 1) Q = Nat.mod (r' + 1) Q := hm1.add_right 1
        rw [hm2, hr'_succ_mod]
      · rintro ⟨⟨hn1, hnP⟩, hnmod⟩
        refine ⟨n - 1, ⟨by omega, ?_⟩, by omega⟩
        have hm1 : (n - 1) + 1 ≡ r' + 1 [MOD Q] := by
          change Nat.mod ((n - 1) + 1) Q = Nat.mod (r' + 1) Q
          rw [Nat.sub_add_cancel hn1, hnmod, hr'_succ_mod]
        have hm2 : Nat.mod (n - 1) Q = Nat.mod r' Q := Nat.ModEq.add_right_cancel' 1 hm1
        rwa [hr'_mod_self] at hm2
    rw [← himg]
    exact Finset.card_image_of_injective _ (fun a b h => by omega)
  let fQ : ℕ → ℕ := fun q => Q * q + r'
  have hfQ_inj : Function.Injective fQ := by
    intro q1 q2 h
    dsimp [fQ] at h
    have hmul : Q * q1 = Q * q2 := by omega
    exact Nat.eq_of_mul_eq_mul_left hQ hmul
  have hsub_low : (Finset.range (P / Q)).image fQ ⊆ S0 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨q, hq, rfl⟩
    rw [Finset.mem_range] at hq
    simp only [S0, Finset.mem_filter, Finset.mem_range, fQ]
    refine ⟨?_, ?_⟩
    · have h1 : Q * (q + 1) ≤ P := by
        calc Q * (q + 1) ≤ Q * (P / Q) := Nat.mul_le_mul_left Q (by omega)
          _ ≤ P := Nat.mul_div_le P Q
      have h2 : Q * q + Q = Q * (q + 1) := by ring
      omega
    · have hm_step : Nat.mod (Q * q + r') Q = Nat.mod r' Q := Nat.mul_add_mod Q q r'
      rw [hm_step, hr'_mod_self]
  have hsub_high : S0 ⊆ (Finset.range (P / Q + 1)).image fQ := by
    intro j hj
    simp only [S0, Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_image]
    refine ⟨j / Q, ?_, ?_⟩
    · rw [Finset.mem_range]
      by_contra hge
      rw [not_lt] at hge
      have h1 : P < Q * (P / Q + 1) := by
        have hdiv := Nat.div_add_mod P Q
        have hmod := Nat.mod_lt P hQ
        have h2 : Q * (P / Q + 1) = Q * (P / Q) + Q := by ring
        omega
      have h3 : Q * (P / Q + 1) ≤ j := by
        calc Q * (P / Q + 1) ≤ Q * (j / Q) := Nat.mul_le_mul_left Q hge
          _ ≤ Q * (j / Q) + Nat.mod j Q := Nat.le_add_right _ _
          _ = j := Nat.div_add_mod j Q
      omega
    · dsimp [fQ]
      rw [← hj.2]
      exact Nat.div_add_mod j Q
  have hcard_low : P / Q ≤ S1.card := by
    rw [hcard_eq]
    calc P / Q = ((Finset.range (P / Q)).image fQ).card := by
          rw [Finset.card_image_of_injective _ hfQ_inj, Finset.card_range]
      _ ≤ S0.card := Finset.card_le_card hsub_low
  have hcard_high : S1.card ≤ P / Q + 1 := by
    rw [hcard_eq]
    calc S0.card ≤ ((Finset.range (P / Q + 1)).image fQ).card := Finset.card_le_card hsub_high
      _ = P / Q + 1 := by rw [Finset.card_image_of_injective _ hfQ_inj, Finset.card_range]
  have hR_low : ((P / Q : ℕ) : ℝ) ≤ (S1.card : ℝ) := by exact_mod_cast hcard_low
  have hR_high : (S1.card : ℝ) ≤ ((P / Q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_high
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hdiv_low : ((P / Q : ℕ) : ℝ) ≤ (P : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ hQ_pos]
    have h : (P / Q) * Q ≤ P := Nat.div_mul_le_self P Q
    exact_mod_cast h
  have hdiv_high : (P : ℝ) / (Q : ℝ) ≤ ((P / Q : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hQ_pos]
    have hdiv := Nat.div_add_mod P Q
    have hmod := Nat.mod_lt P hQ
    have h : P ≤ (P / Q + 1) * Q := by
      have : (P / Q + 1) * Q = Q * (P / Q) + Q := by ring
      omega
    exact_mod_cast h
  rw [abs_le]
  constructor <;> linarith

private lemma p1_ap_div_count_approx (P d a m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hmd : Nat.Coprime m d) :
    |((((Finset.Icc 1 P).filter (fun n => Nat.mod n d = Nat.mod a d ∧ m ∣ n)).card : ℕ) : ℝ) -
      (P : ℝ) / ((d : ℝ) * (m : ℝ))| ≤ 1 := by
  set cr := Nat.chineseRemainder hmd.symm a 0
  set Q : ℕ := d * m
  have hQ : 1 ≤ Q := Nat.mul_pos hd hm
  set r : ℕ := Nat.mod cr.1 Q
  have hr : r < Q := Nat.mod_lt cr.1 hQ
  have hfilt : (Finset.Icc 1 P).filter (fun n => Nat.mod n d = Nat.mod a d ∧ m ∣ n) =
      (Finset.Icc 1 P).filter (fun n => Nat.mod n Q = r) := by
    refine Finset.filter_congr (fun n _ => ?_)
    have hiff1 : Nat.mod n d = Nat.mod a d ↔ n ≡ cr.1 [MOD d] := by
      change (n ≡ a [MOD d]) ↔ (n ≡ cr.1 [MOD d])
      exact ⟨fun h => h.trans cr.2.1.symm, fun h => h.trans cr.2.1⟩
    have hiff2 : m ∣ n ↔ n ≡ cr.1 [MOD m] := by
      rw [← Nat.modEq_zero_iff_dvd]
      exact ⟨fun h => h.trans cr.2.2.symm, fun h => h.trans cr.2.2⟩
    rw [hiff1, hiff2, Nat.modEq_and_modEq_iff_modEq_mul hmd.symm]
    rfl
  rw [hfilt]
  have h := p1_ap_mod_count_approx P Q r hQ hr
  simpa [Q] using h

theorem lemma_3_selberg_ap :
    ∃ C_AP : ℝ, 0 < C_AP ∧ ∀ P d a : ℕ, 3 ≤ P → 1 ≤ d →
      (d : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) → Nat.Coprime a d →
      (((primeSet P).filter (fun p => Nat.mod p d = Nat.mod a d)).card : ℝ)
        ≤ C_AP * (P : ℝ) / ((Nat.totient d : ℝ) * Real.log (P : ℝ)) := by
  refine ⟨16, by norm_num, fun P d a hP hd hdP _ => ?_⟩
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 1 < P)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos hP1
  have htot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hd)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set z : ℕ := ⌊(P : ℝ) ^ (1 / 8 : ℝ)⌋₊
  have hP18_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ (1 / 8 : ℝ) :=
    Real.one_le_rpow hP1.le (by norm_num)
  have hz1 : 1 ≤ z := Nat.le_floor hP18_ge1
  have hz_le : (z : ℝ) ≤ (P : ℝ) ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
  have hz1_gt : (P : ℝ) ^ (1 / 8 : ℝ) < ((z + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  set S : Finset ℕ := (primeSet P).filter (fun p => Nat.mod p d = Nat.mod a d)
  set S_sm : Finset ℕ := S.filter (fun p => p ≤ z)
  set S_lg : Finset ℕ := S.filter (fun p => ¬ p ≤ z)
  have hsplit : S.card ≤ S_sm.card + S_lg.card := by
    have hsub : S ⊆ S_sm ∪ S_lg := by
      intro p hp
      rw [Finset.mem_union]
      by_cases hpz : p ≤ z
      · exact Or.inl (Finset.mem_filter.mpr ⟨hp, hpz⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hp, hpz⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le S_sm S_lg)
  have hsm_le : (S_sm.card : ℝ) ≤ (z : ℝ) := by
    have hsub : S_sm ⊆ Finset.Icc 1 z := by
      intro p hp
      simp only [S_sm, S, primeSet, Finset.mem_filter, Finset.mem_Icc] at hp
      exact Finset.mem_Icc.mpr ⟨hp.1.1.1.1, hp.2⟩
    have hc : S_sm.card ≤ (Finset.Icc 1 z).card := Finset.card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact_mod_cast hc
  set AP : Finset ℕ := (Finset.Icc 1 P).filter (fun n => Nat.mod n d = Nat.mod a d)
  set E : Finset ℕ := p1_sieveE z d
  let wFn : ℕ → ℝ := fun n => ((E.filter (fun e => e ∣ n)).sum (p1_sieveLam z d)) ^ 2
  have hlg_sub : S_lg ⊆ AP := by
    intro p hp
    simp only [S_lg, S, primeSet, AP, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1.1.1, hp.1.2⟩
  have hlg_one : ∀ p ∈ S_lg, wFn p = 1 := by
    intro p hp
    simp only [S_lg, S, primeSet, Finset.mem_filter] at hp
    have hp_prime : Nat.Prime p := hp.1.1.2
    have hp_gt : z < p := by omega
    have hfilt1 : E.filter (fun e => e ∣ p) = ({1} : Finset ℕ) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨heE, hep⟩
        rcases hp_prime.eq_one_or_self_of_dvd e hep with rfl | hep_eq
        · rfl
        · have hle : e ≤ z := (p1_mem_sieveE.mp heE).1.2
          omega
      · rintro rfl
        exact ⟨p1_one_mem_sieveE hz1, one_dvd p⟩
    dsimp [wFn]
    rw [hfilt1, Finset.sum_singleton, p1_sieveLam_one hz1, one_pow]
  have hlg_le_w : (S_lg.card : ℝ) ≤ AP.sum wFn := by
    calc (S_lg.card : ℝ)
        = S_lg.sum (fun _ => (1 : ℝ)) := by simp
      _ = S_lg.sum wFn := Finset.sum_congr rfl (fun p hp => (hlg_one p hp).symm)
      _ ≤ AP.sum wFn :=
          Finset.sum_le_sum_of_subset_of_nonneg hlg_sub (fun n _ _ => sq_nonneg _)
  let cntFn : ℕ → ℕ → ℕ := fun e f =>
    ((Finset.Icc 1 P).filter (fun n => Nat.mod n d = Nat.mod a d ∧ Nat.lcm e f ∣ n)).card
  have hw_expand : AP.sum wFn =
      E.sum (fun e => E.sum (fun f =>
        p1_sieveLam z d e * p1_sieveLam z d f * (cntFn e f : ℝ))) := by
    have h1 : ∀ n ∈ AP, wFn n =
        E.sum (fun e => E.sum (fun f =>
          if Nat.lcm e f ∣ n then p1_sieveLam z d e * p1_sieveLam z d f else 0)) := by
      intro n _
      dsimp [wFn]
      rw [sq, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      simp only [Nat.lcm_dvd_iff]
      by_cases he : e ∣ n <;> by_cases hf : f ∣ n <;> simp [he, hf]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    have hcnt : AP.sum (fun n =>
        if Nat.lcm e f ∣ n then p1_sieveLam z d e * p1_sieveLam z d f else 0) =
        (AP.filter (fun n => Nat.lcm e f ∣ n)).sum
          (fun _ => p1_sieveLam z d e * p1_sieveLam z d f) :=
      (Finset.sum_filter _ _).symm
    rw [hcnt, Finset.sum_const, nsmul_eq_mul, mul_comm ((AP.filter _).card : ℝ)]
    congr 2
    simp only [cntFn, AP, Finset.filter_filter]
  have hw_bound : AP.sum wFn ≤ (P : ℝ) / ((d : ℝ) * p1_sieveG z d) + (z : ℝ) ^ 4 := by
    rw [hw_expand]
    let mainFn : ℕ → ℕ → ℝ := fun e f =>
      p1_sieveLam z d e * p1_sieveLam z d f * ((P : ℝ) / ((d : ℝ) * (Nat.lcm e f : ℝ)))
    let errFn : ℕ → ℕ → ℝ := fun e f =>
      p1_sieveLam z d e * p1_sieveLam z d f *
        ((cntFn e f : ℝ) - (P : ℝ) / ((d : ℝ) * (Nat.lcm e f : ℝ)))
    have hdecomp : E.sum (fun e => E.sum (fun f =>
        p1_sieveLam z d e * p1_sieveLam z d f * (cntFn e f : ℝ))) =
        E.sum (fun e => E.sum (fun f => mainFn e f)) +
          E.sum (fun e => E.sum (fun f => errFn e f)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      dsimp [mainFn, errFn]
      ring
    have hmain : E.sum (fun e => E.sum (fun f => mainFn e f)) =
        (P : ℝ) / ((d : ℝ) * p1_sieveG z d) := by
      have hfactor : E.sum (fun e => E.sum (fun f => mainFn e f)) =
          ((P : ℝ) / (d : ℝ)) * E.sum (fun e => E.sum (fun f =>
            p1_sieveLam z d e * p1_sieveLam z d f / (Nat.lcm e f : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        dsimp [mainFn]
        ring
      rw [hfactor, p1_sieve_quad_form hz1]
      ring
    have herr : E.sum (fun e => E.sum (fun f => errFn e f)) ≤ (z : ℝ) ^ 4 := by
      calc E.sum (fun e => E.sum (fun f => errFn e f))
          ≤ E.sum (fun e => E.sum (fun f => |errFn e f|)) :=
            Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun f _ => le_abs_self _))
        _ ≤ E.sum (fun e => E.sum (fun f => |p1_sieveLam z d e| * |p1_sieveLam z d f|)) := by
            refine Finset.sum_le_sum (fun e he => Finset.sum_le_sum (fun f hf => ?_))
            dsimp [errFn]
            rw [abs_mul, abs_mul]
            have he_mem := p1_mem_sieveE.mp he
            have hf_mem := p1_mem_sieveE.mp hf
            have hlcm1 : 1 ≤ Nat.lcm e f := Nat.lcm_pos he_mem.1.1 hf_mem.1.1
            have hlcm_cop : Nat.Coprime (Nat.lcm e f) d :=
              (Nat.Coprime.mul_left he_mem.2.2 hf_mem.2.2).coprime_dvd_left
                (Nat.lcm_dvd (dvd_mul_right e f) (dvd_mul_left f e))
            have hcnt_err := p1_ap_div_count_approx P d a (Nat.lcm e f) hd hlcm1 hlcm_cop
            calc |p1_sieveLam z d e| * |p1_sieveLam z d f| *
                  |(cntFn e f : ℝ) - (P : ℝ) / ((d : ℝ) * (Nat.lcm e f : ℝ))|
                ≤ |p1_sieveLam z d e| * |p1_sieveLam z d f| * 1 :=
                  mul_le_mul_of_nonneg_left hcnt_err (by positivity)
              _ = |p1_sieveLam z d e| * |p1_sieveLam z d f| := mul_one _
        _ = (E.sum (fun e => |p1_sieveLam z d e|)) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun e _ => (Finset.mul_sum _ _ _).symm)
        _ ≤ ((z : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
              (p1_sieveLam_abs_sum hz1) 2
        _ = (z : ℝ) ^ 4 := by ring
    rw [hdecomp, hmain]
    linarith
  have hmain_le : (P : ℝ) / ((d : ℝ) * p1_sieveG z d) ≤
      8 * (P : ℝ) / ((Nat.totient d : ℝ) * Real.log (P : ℝ)) := by
    have hlog_z1 : (1 / 8 : ℝ) * Real.log (P : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) := by
      calc (1 / 8 : ℝ) * Real.log (P : ℝ)
          = Real.log ((P : ℝ) ^ (1 / 8 : ℝ)) := (Real.log_rpow hP_pos (1 / 8 : ℝ)).symm
        _ ≤ Real.log ((z + 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) hz1_gt.le
    have hG_lb := p1_sieveG_lower hz1 hd
    have hdG_lb : (1 / 8 : ℝ) * ((Nat.totient d : ℝ) * Real.log (P : ℝ)) ≤
        (d : ℝ) * p1_sieveG z d := by
      calc (1 / 8 : ℝ) * ((Nat.totient d : ℝ) * Real.log (P : ℝ))
          = (Nat.totient d : ℝ) * ((1 / 8 : ℝ) * Real.log (P : ℝ)) := by ring
        _ ≤ (Nat.totient d : ℝ) * Real.log ((z + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_z1 htot_pos.le
        _ = (d : ℝ) * (((Nat.totient d : ℝ) / (d : ℝ)) * Real.log ((z + 1 : ℕ) : ℝ)) := by
            field_simp
        _ ≤ (d : ℝ) * p1_sieveG z d := mul_le_mul_of_nonneg_left hG_lb hd_pos.le
    calc (P : ℝ) / ((d : ℝ) * p1_sieveG z d)
        ≤ (P : ℝ) / ((1 / 8 : ℝ) * ((Nat.totient d : ℝ) * Real.log (P : ℝ))) :=
          div_le_div_of_nonneg_left hP_pos.le (by positivity) hdG_lb
      _ = 8 * (P : ℝ) / ((Nat.totient d : ℝ) * Real.log (P : ℝ)) := by ring
  have herr_le : (z : ℝ) + (z : ℝ) ^ 4 ≤
      8 * (P : ℝ) / ((Nat.totient d : ℝ) * Real.log (P : ℝ)) := by
    have hz1R : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    have hz_le_z4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by
      calc (z : ℝ) = (z : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (z : ℝ) ^ 4 := pow_le_pow_right₀ hz1R (by omega)
    have hz4_le : (z : ℝ) ^ 4 ≤ (P : ℝ) ^ (1 / 2 : ℝ) := by
      calc (z : ℝ) ^ 4 ≤ ((P : ℝ) ^ (1 / 8 : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hz_le 4
        _ = (P : ℝ) ^ ((1 / 8 : ℝ) * ((4 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast ((P : ℝ) ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul hP_pos.le]
        _ = (P : ℝ) ^ (1 / 2 : ℝ) := by
            push_cast
            norm_num
    have hlog_P14 : Real.log (P : ℝ) ≤ 4 * (P : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log ((P : ℝ) ^ (1 / 4 : ℝ)) ≤ (P : ℝ) ^ (1 / 4 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_rpow hP_pos] at h1
      linarith
    have htot_le : (Nat.totient d : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) := by
      have htd : (Nat.totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
      exact le_trans htd hdP
    have hprod_P : (P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ (1 / 4 : ℝ) * (P : ℝ) ^ (1 / 4 : ℝ) =
        (P : ℝ) := by
      rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos,
        show (1 / 2 : ℝ) + (1 / 4 : ℝ) + (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hmul_le : ((z : ℝ) + (z : ℝ) ^ 4) * ((Nat.totient d : ℝ) * Real.log (P : ℝ)) ≤
        8 * (P : ℝ) := by
      calc ((z : ℝ) + (z : ℝ) ^ 4) * ((Nat.totient d : ℝ) * Real.log (P : ℝ))
          ≤ (2 * (P : ℝ) ^ (1 / 2 : ℝ)) *
              ((P : ℝ) ^ (1 / 4 : ℝ) * (4 * (P : ℝ) ^ (1 / 4 : ℝ))) := by
              refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
              exact mul_le_mul htot_le hlog_P14 hlogP_pos.le (by positivity)
        _ = 8 * ((P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ (1 / 4 : ℝ) * (P : ℝ) ^ (1 / 4 : ℝ)) := by
            ring
        _ = 8 * (P : ℝ) := by rw [hprod_P]
    exact (le_div_iff₀ (mul_pos htot_pos hlogP_pos)).mpr hmul_le
  have hS_cast : (S.card : ℝ) ≤ (S_sm.card : ℝ) + (S_lg.card : ℝ) := by exact_mod_cast hsplit
  have h16 : 8 * (P : ℝ) / ((Nat.totient d : ℝ) * Real.log (P : ℝ)) +
      8 * (P : ℝ) / ((Nat.totient d : ℝ) * Real.log (P : ℝ)) =
      16 * (P : ℝ) / ((Nat.totient d : ℝ) * Real.log (P : ℝ)) := by ring
  linarith

end Track1

section Track2
/- Section 1: Helpers for tauB, omegaCount, and Lemma 6 -/

private theorem p2_validKR_info {k r : ℕ} (hkr : ValidKR k r) :
    (k = 3 ∨ k = 4) ∧ 3 ≤ k ∧ k ≤ 4 ∧ 1 ≤ r ∧ r ≤ 3 ∧ 2 ≤ 2 ^ r ∧ 2 ^ r ≤ 8 := by
  rcases hkr with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;> decide

private theorem p2_div_add_mod (a b : ℕ) : b * (a / b) + Nat.mod a b = a :=
  Nat.div_add_mod a b

private theorem p2_units_val_pow {R : Type*} [Monoid R] (u : Rˣ) :
    ∀ n : ℕ, ((u ^ n : Rˣ) : R) = (u : R) ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, Units.val_mul, p2_units_val_pow u n, pow_succ]

private theorem p2_tauB_succ_all (b n : ℕ) :
    tauB (b + 1) n = (Nat.divisors n).sum (fun d => tauB b d) := by
  rcases b with _ | c
  · by_cases hn : n = 0
    · subst hn
      simp [tauB]
    · have h1 : 1 ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩
      change (if n = 0 then 0 else 1) = (Nat.divisors n).sum (fun d => if d = 1 then 1 else 0)
      simp [hn, h1]
  · rfl

private theorem p2_tauB_one (b : ℕ) : tauB b 1 = 1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [p2_tauB_succ_all, Nat.divisors_one, Finset.sum_singleton, ih]

private theorem p2_tauB_pos {b n : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) : 1 ≤ tauB b n := by
  rcases b with _ | c
  · omega
  · rw [p2_tauB_succ_all]
    have h1 : 1 ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
    calc 1 = tauB c 1 := (p2_tauB_one c).symm
      _ ≤ (Nat.divisors n).sum (fun d => tauB c d) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1

private theorem p2_tauB_prime (b : ℕ) {p : ℕ} (hp : Nat.Prime p) : tauB b p = b := by
  induction b with
  | zero =>
      change (if p = 1 then 1 else 0) = 0
      simp [hp.ne_one]
  | succ b ih =>
      rw [p2_tauB_succ_all, hp.divisors,
        Finset.sum_insert (by simp [hp.one_lt.ne]), Finset.sum_singleton,
        p2_tauB_one, ih]
      omega

private theorem p2_coprime_div_gcd {d m : ℕ} (hg : 0 < Nat.gcd d m) :
    Nat.Coprime (d / Nat.gcd d m) (m / Nat.gcd d m) := by
  set g := Nat.gcd d m
  rw [Nat.coprime_iff_gcd_eq_one]
  set k := Nat.gcd (d / g) (m / g)
  have hkd : g * k ∣ d := by
    have h1 : g * k ∣ g * (d / g) := mul_dvd_mul_left g (Nat.gcd_dvd_left (d / g) (m / g))
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)] at h1
  have hkm : g * k ∣ m := by
    have h1 : g * k ∣ g * (m / g) := mul_dvd_mul_left g (Nat.gcd_dvd_right (d / g) (m / g))
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)] at h1
  have hkg : g * k ∣ g * 1 := by
    rw [mul_one]
    exact Nat.dvd_gcd hkd hkm
  exact Nat.dvd_one.mp ((mul_dvd_mul_iff_left hg.ne').mp hkg)

private theorem p2_tauB_submul (b : ℕ) :
    ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → tauB b (m * n) ≤ tauB b m * tauB b n := by
  induction b with
  | zero =>
      intro m n hm hn
      change (if m * n = 1 then 1 else 0) ≤ (if m = 1 then 1 else 0) * (if n = 1 then 1 else 0)
      by_cases hm1 : m = 1
      · subst hm1; simp
      · have hm2 : 2 ≤ m := by omega
        have hne : m * n ≠ 1 := by nlinarith
        simp [hm1, hne]
  | succ b ih =>
      intro m n hm hn
      let φ : ℕ → ℕ × ℕ := fun d => (Nat.gcd d m, d / Nat.gcd d m)
      have hφ_mul : ∀ d : ℕ, (φ d).1 * (φ d).2 = d :=
        fun d => Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)
      have hφ_inj : Function.Injective φ := by
        intro d₁ d₂ h
        rw [← hφ_mul d₁, ← hφ_mul d₂, h]
      have hφ_mem : ∀ d ∈ Nat.divisors (m * n),
          1 ≤ (φ d).1 ∧ 1 ≤ (φ d).2 ∧ φ d ∈ Nat.divisors m ×ˢ Nat.divisors n := by
        intro d hd
        obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
        have hg_pos : 0 < Nat.gcd d m := Nat.gcd_pos_of_pos_right d (by omega)
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by positivity)
        have hd2_pos : 1 ≤ d / Nat.gcd d m := by
          rcases hq : d / Nat.gcd d m with _ | q
          · have hmul := hφ_mul d
            dsimp [φ] at hmul
            rw [hq, mul_zero] at hmul
            omega
          · omega
        have hd2_dvd : d / Nat.gcd d m ∣ n := by
          set g := Nat.gcd d m
          have hcop : Nat.Coprime (d / g) (m / g) := p2_coprime_div_gcd hg_pos
          have hmul_dvd : g * (d / g) ∣ g * ((m / g) * n) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d m),
              ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)]
            exact hd_dvd
          exact hcop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hg_pos.ne').mp hmul_dvd)
        refine ⟨hg_pos, hd2_pos, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d m, by omega⟩
        · exact Nat.mem_divisors.mpr ⟨hd2_dvd, by omega⟩
      let pairTerm : ℕ × ℕ → ℕ := fun p => tauB b p.1 * tauB b p.2
      calc tauB (b + 1) (m * n)
          = (Nat.divisors (m * n)).sum (fun d => tauB b d) := p2_tauB_succ_all b (m * n)
        _ ≤ (Nat.divisors (m * n)).sum (fun d => pairTerm (φ d)) := by
            apply Finset.sum_le_sum
            intro d hd
            obtain ⟨h1, h2, _⟩ := hφ_mem d hd
            calc tauB b d = tauB b ((φ d).1 * (φ d).2) := by rw [hφ_mul d]
              _ ≤ tauB b (φ d).1 * tauB b (φ d).2 := ih h1 h2
        _ = ((Nat.divisors (m * n)).image φ).sum pairTerm :=
            (Finset.sum_image (f := pairTerm) (fun _ _ _ _ h => hφ_inj h)).symm
        _ ≤ (Nat.divisors m ×ˢ Nat.divisors n).sum pairTerm := by
            apply Finset.sum_le_sum_of_subset
            intro p hp
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
            exact (hφ_mem d hd).2.2
        _ = ((Nat.divisors m).sum (fun d₁ => tauB b d₁)) *
              ((Nat.divisors n).sum (fun d₂ => tauB b d₂)) := by
            dsimp [pairTerm]
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun d₁ _ => ?_)
            rw [Finset.mul_sum]
        _ = tauB (b + 1) m * tauB (b + 1) n := by
            rw [← p2_tauB_succ_all, ← p2_tauB_succ_all]

private theorem p2_omegaCount_one : omegaCount 1 = 0 := by
  simp [omegaCount]

private theorem p2_omegaCount_prime {p : ℕ} (hp : Nat.Prime p) : omegaCount p = 1 := by
  simp [omegaCount, Nat.primeFactorsList_prime hp]

private theorem p2_omegaCount_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    omegaCount (m * n) = omegaCount m + omegaCount n := by
  unfold omegaCount
  have hperm := Nat.perm_primeFactorsList_mul hm hn
  simpa [List.length_append] using hperm.length_eq

private noncomputable def p2_weight (b : ℕ) (v : ℝ) (n : ℕ) : ℝ :=
  (tauB b n : ℝ) * v ^ (omegaCount n)

private theorem p2_weight_one (b : ℕ) (v : ℝ) : p2_weight b v 1 = 1 := by
  simp [p2_weight, p2_tauB_one, p2_omegaCount_one]

private theorem p2_weight_ge_one {b n : ℕ} {v : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hv : 1 ≤ v) :
    1 ≤ p2_weight b v n := by
  unfold p2_weight
  have h1 : (1 : ℝ) ≤ (tauB b n : ℝ) := by exact_mod_cast p2_tauB_pos hb hn
  have h2 : (1 : ℝ) ≤ v ^ (omegaCount n) := one_le_pow₀ hv
  nlinarith

private theorem p2_weight_prime (b : ℕ) (v : ℝ) {p : ℕ} (hp : Nat.Prime p) :
    p2_weight b v p = (b : ℝ) * v := by
  simp [p2_weight, p2_tauB_prime b hp, p2_omegaCount_prime hp]

private theorem p2_weight_submul {b m n : ℕ} {v : ℝ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hv : 0 ≤ v) :
    p2_weight b v (m * n) ≤ p2_weight b v m * p2_weight b v n := by
  unfold p2_weight
  rw [p2_omegaCount_mul (by omega) (by omega), pow_add]
  have htau : (tauB b (m * n) : ℝ) ≤ (tauB b m : ℝ) * (tauB b n : ℝ) := by
    exact_mod_cast p2_tauB_submul b hm hn
  have hvpow : 0 ≤ v ^ (omegaCount m) * v ^ (omegaCount n) := by positivity
  calc (tauB b (m * n) : ℝ) * (v ^ omegaCount m * v ^ omegaCount n)
      ≤ ((tauB b m : ℝ) * (tauB b n : ℝ)) * (v ^ omegaCount m * v ^ omegaCount n) :=
        mul_le_mul_of_nonneg_right htau hvpow
    _ = (tauB b m : ℝ) * v ^ omegaCount m * ((tauB b n : ℝ) * v ^ omegaCount n) := by ring

private theorem p2_list_prod_pos : ∀ {xs : List ℕ}, (∀ x ∈ xs, 1 ≤ x) → 1 ≤ xs.prod
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.prod_cons]
      have hx : 1 ≤ x := h x (by simp)
      have hxs : 1 ≤ xs.prod := p2_list_prod_pos (fun y hy => h y (by simp [hy]))
      exact Nat.mul_pos hx hxs

private theorem p2_weight_list_prod {b : ℕ} {v : ℝ} (hv : 0 ≤ v) :
    ∀ {xs : List ℕ}, (∀ x ∈ xs, 1 ≤ x) →
      p2_weight b v xs.prod ≤ (xs.map (p2_weight b v)).prod
  | [], _ => by simp [p2_weight_one]
  | x :: xs, h => by
      simp only [List.prod_cons, List.map_cons]
      have hx : 1 ≤ x := h x (by simp)
      have hxs_all : ∀ y ∈ xs, 1 ≤ y := fun y hy => h y (by simp [hy])
      have hxs_pos : 1 ≤ xs.prod := p2_list_prod_pos hxs_all
      have hw_x : 0 ≤ p2_weight b v x := by
        unfold p2_weight; positivity
      calc p2_weight b v (x * xs.prod)
          ≤ p2_weight b v x * p2_weight b v xs.prod := p2_weight_submul hx hxs_pos hv
        _ ≤ p2_weight b v x * (xs.map (p2_weight b v)).prod :=
            mul_le_mul_of_nonneg_left (p2_weight_list_prod hv hxs_all) hw_x

private theorem p2_list_filter_prod_split (pred : ℕ → Bool) :
    ∀ (xs : List ℕ), (xs.filter pred).prod * (xs.filter (fun x => !pred x)).prod = xs.prod
  | [] => by simp
  | x :: xs => by
      rcases hpx : pred x with _ | _
      · simp [List.filter, hpx, ← p2_list_filter_prod_split pred xs]
        ring
      · simp [List.filter, hpx, ← p2_list_filter_prod_split pred xs]
        ring

private theorem p2_list_prod_gt_pow {r : ℝ} (hr : 0 < r) :
    ∀ {xs : List ℕ}, xs ≠ [] → (∀ x ∈ xs, r < (x : ℝ)) → r ^ xs.length < (xs.prod : ℝ)
  | [], hne, _ => absurd rfl hne
  | [x], _, h => by
      simpa using h x (by simp)
  | x :: y :: xs, _, h => by
      have hx : r < (x : ℝ) := h x (by simp)
      have htail : r ^ (y :: xs).length < ((y :: xs).prod : ℝ) :=
        p2_list_prod_gt_pow hr (List.cons_ne_nil y xs)
          (fun z hz => h z (by simp [hz]))
      have hr_pow_pos : 0 < r ^ (y :: xs).length := pow_pos hr _
      have hx_pos : 0 < (x : ℝ) := lt_trans hr hx
      change r ^ ((y :: xs).length + 1) < (((x * (y :: xs).prod : ℕ) : ℝ))
      rw [Nat.cast_mul]
      calc r ^ ((y :: xs).length + 1)
          = r * r ^ (y :: xs).length := pow_succ' r _
        _ < (x : ℝ) * r ^ (y :: xs).length :=
            mul_lt_mul_of_pos_right hx hr_pow_pos
        _ < (x : ℝ) * ((y :: xs).prod : ℝ) :=
            mul_lt_mul_of_pos_left htail hx_pos

private noncomputable def p2_greedy (P : ℕ) (acc : ℕ) : List ℕ → List ℕ
  | [] => [acc]
  | q :: qs =>
      open Classical in
      if ((acc * q : ℕ) : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ) then
        p2_greedy P (acc * q) qs
      else
        acc :: p2_greedy P q qs

private theorem p2_greedy_spec {P : ℕ} (hP : 2 ≤ P) :
    ∀ (qs : List ℕ) (acc : ℕ),
      1 ≤ acc →
      (acc : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ) →
      (∀ q ∈ qs, Nat.Prime q ∧ (q : ℝ) ≤ (P : ℝ) ^ (1 / 32 : ℝ)) →
      let bs := p2_greedy P acc qs
      1 ≤ bs.length ∧
      bs.prod = acc * qs.prod ∧
      (∀ d ∈ bs, 1 ≤ d ∧ (d : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ)) ∧
      (((P : ℝ) ^ (1 / 32 : ℝ)) ^ (bs.length - 1) ≤ (bs.prod : ℝ)) ∧
      (2 ≤ bs.length → ((P : ℝ) ^ (1 / 32 : ℝ)) ^ (bs.length - 1) < (bs.prod : ℝ)) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
  have hr_pos : 0 < (P : ℝ) ^ (1 / 32 : ℝ) := Real.rpow_pos_of_pos hP_pos _
  have hr_sq : (P : ℝ) ^ (1 / 32 : ℝ) * (P : ℝ) ^ (1 / 32 : ℝ) = (P : ℝ) ^ (1 / 16 : ℝ) := by
    rw [← Real.rpow_add hP_pos]
    congr 1
    norm_num
  intro qs
  induction qs with
  | nil =>
      intro acc hacc1 hacc_hi _
      dsimp [p2_greedy]
      refine ⟨by simp, by simp, ?_, ?_, ?_⟩
      · intro d hd
        simp only [List.mem_singleton] at hd
        subst hd
        exact ⟨hacc1, hacc_hi⟩
      · simp
        exact_mod_cast hacc1
      · intro hlen
        simp at hlen
  | cons q qs ih =>
      intro acc hacc1 hacc_hi hqs
      obtain ⟨hq_pr, hq_le⟩ := hqs q (by simp)
      have hqs' : ∀ x ∈ qs, Nat.Prime x ∧ (x : ℝ) ≤ (P : ℝ) ^ (1 / 32 : ℝ) :=
        fun x hx => hqs x (by simp [hx])
      dsimp only [p2_greedy]
      classical
      split_ifs with hle
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ih (acc * q) (Nat.mul_pos hacc1 hq_pr.pos) hle hqs'
        refine ⟨h1, ?_, h3, h4, h5⟩
        rw [h2, List.prod_cons, mul_assoc]
      · have hq_hi : (q : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ) := by
          calc (q : ℝ) ≤ (P : ℝ) ^ (1 / 32 : ℝ) := hq_le
            _ ≤ (P : ℝ) ^ (1 / 16 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        obtain ⟨h1, h2, h3, h4, _⟩ := ih q hq_pr.pos hq_hi hqs'
        have hgt : (P : ℝ) ^ (1 / 16 : ℝ) < (acc : ℝ) * (q : ℝ) := by
          push_neg at hle
          simpa [Nat.cast_mul] using hle
        have hacc_gt : (P : ℝ) ^ (1 / 32 : ℝ) < (acc : ℝ) := by
          have hmul : (P : ℝ) ^ (1 / 32 : ℝ) * (P : ℝ) ^ (1 / 32 : ℝ) <
              (acc : ℝ) * (P : ℝ) ^ (1 / 32 : ℝ) := by
            calc (P : ℝ) ^ (1 / 32 : ℝ) * (P : ℝ) ^ (1 / 32 : ℝ)
                = (P : ℝ) ^ (1 / 16 : ℝ) := hr_sq
              _ < (acc : ℝ) * (q : ℝ) := hgt
              _ ≤ (acc : ℝ) * (P : ℝ) ^ (1 / 32 : ℝ) :=
                  mul_le_mul_of_nonneg_left hq_le (by positivity)
          exact lt_of_mul_lt_mul_right hmul hr_pos.le
        set tail := p2_greedy P q qs
        have hstrict : ((P : ℝ) ^ (1 / 32 : ℝ)) ^ ((acc :: tail).length - 1) <
            ((acc :: tail).prod : ℝ) := by
          have hlen_eq : (acc :: tail).length - 1 = (tail.length - 1) + 1 := by
            simp only [List.length_cons]
            omega
          rw [hlen_eq, List.prod_cons, Nat.cast_mul, pow_succ']
          have hpow_pos : 0 < ((P : ℝ) ^ (1 / 32 : ℝ)) ^ (tail.length - 1) := pow_pos hr_pos _
          have hacc_pos : 0 < (acc : ℝ) := lt_trans hr_pos hacc_gt
          calc (P : ℝ) ^ (1 / 32 : ℝ) * ((P : ℝ) ^ (1 / 32 : ℝ)) ^ (tail.length - 1)
              < (acc : ℝ) * ((P : ℝ) ^ (1 / 32 : ℝ)) ^ (tail.length - 1) :=
                mul_lt_mul_of_pos_right hacc_gt hpow_pos
            _ ≤ (acc : ℝ) * (tail.prod : ℝ) :=
                mul_le_mul_of_nonneg_left h4 hacc_pos.le
        refine ⟨by simp, ?_, ?_, hstrict.le, fun _ => hstrict⟩
        · simp only [List.prod_cons]
          rw [h2]
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hdt
          · exact ⟨hacc1, hacc_hi⟩
          · exact h3 d hdt

private theorem p2_list_exists_max {f : ℕ → ℝ} :
    ∀ {bs : List ℕ}, bs ≠ [] → ∃ d ∈ bs, ∀ x ∈ bs, f x ≤ f d
  | [], hne => absurd rfl hne
  | [a], _ => ⟨a, by simp, fun x hx => by
      rw [List.mem_singleton.mp hx]⟩
  | a :: b :: xs, _ => by
      obtain ⟨m, hm_mem, hm_max⟩ := p2_list_exists_max (f := f) (List.cons_ne_nil b xs)
      by_cases ham : f m ≤ f a
      · refine ⟨a, by simp, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact le_rfl
        · exact (hm_max x hxt).trans ham
      · refine ⟨m, by simp [hm_mem], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · linarith
        · exact hm_max x hxt

private theorem p2_list_map_prod_le_pow {f : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) :
    ∀ {bs : List ℕ}, (∀ x ∈ bs, 0 ≤ f x ∧ f x ≤ M) → (bs.map f).prod ≤ M ^ bs.length
  | [], _ => by simp
  | a :: xs, h => by
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      obtain ⟨_, haM⟩ := h a (by simp)
      have hxs_all : ∀ x ∈ xs, 0 ≤ f x ∧ f x ≤ M :=
        fun x hx => h x (by simp [hx])
      have hxs_nonneg : 0 ≤ (xs.map f).prod :=
        List.prod_nonneg (by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact (hxs_all x hx).1)
      exact mul_le_mul haM (p2_list_map_prod_le_pow hM hxs_all) hxs_nonneg hM

private theorem p2_list_mem_dvd_prod : ∀ {xs : List ℕ} {d : ℕ}, d ∈ xs → d ∣ xs.prod
  | [], _, hd => by simp at hd
  | x :: xs, d, hd => by
      simp only [List.prod_cons]
      rcases List.mem_cons.mp hd with rfl | hdt
      · exact dvd_mul_right d xs.prod
      · exact dvd_mul_of_dvd_right (p2_list_mem_dvd_prod hdt) x

theorem lemma_6_divisor_trunc :
    ∀ (P n b : ℕ) (v : ℝ), 8 ≤ P → 1 ≤ n → n ≤ P ^ 5 → 1 ≤ b → 1 ≤ v →
      (tauB b n : ℝ) * v ^ (omegaCount n) ≤
        (((b : ℝ) * v) ^ (162 : ℕ)) *
          Finset.sum ((Nat.divisors n).filter (fun d : ℕ => (d : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ)))
            (fun d => ((tauB b d : ℝ) ^ (162 : ℕ)) * v ^ (162 * omegaCount d)) := by
  intro P n b v hP hn hnP5 hb hv
  classical
  have hP2 : 2 ≤ P := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
  set r32 : ℝ := (P : ℝ) ^ (1 / 32 : ℝ)
  have hr32_ge1 : 1 ≤ r32 := Real.one_le_rpow hP1 (by norm_num)
  have hr32_pos : 0 < r32 := by linarith
  have hr32_160 : r32 ^ (160 : ℕ) = (P : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast r32 160, ← Real.rpow_mul hP_pos.le]
    have hmul : (1 / 32 : ℝ) * (160 : ℕ) = ((5 : ℕ) : ℝ) := by norm_num
    rw [hmul, Real.rpow_natCast]
  let pred : ℕ → Bool := fun p => decide (r32 < (p : ℝ))
  let large : List ℕ := n.primeFactorsList.filter pred
  let small : List ℕ := n.primeFactorsList.filter (fun p => !pred p)
  have hprod_n : large.prod * small.prod = n := by
    rw [p2_list_filter_prod_split pred, Nat.prod_primeFactorsList (by omega)]
  have hlarge_pr : ∀ p ∈ large, Nat.Prime p ∧ r32 < (p : ℝ) := by
    intro p hp
    obtain ⟨hmem, hdec⟩ := List.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactorsList hmem, of_decide_eq_true hdec⟩
  have hsmall_pr : ∀ q ∈ small, Nat.Prime q ∧ (q : ℝ) ≤ r32 := by
    intro q hq
    obtain ⟨hmem, hdec⟩ := List.mem_filter.mp hq
    have hnot : ¬ (r32 < (q : ℝ)) := by
      simpa [pred] using hdec
    exact ⟨Nat.prime_of_mem_primeFactorsList hmem, not_lt.mp hnot⟩
  have hlarge_pos_el : ∀ p ∈ large, 1 ≤ p := fun p hp => (hlarge_pr p hp).1.pos
  have hsmall_pos_el : ∀ q ∈ small, 1 ≤ q := fun q hq => (hsmall_pr q hq).1.pos
  have hlarge_prod_pos : 1 ≤ large.prod := p2_list_prod_pos hlarge_pos_el
  have hsmall_prod_pos : 1 ≤ small.prod := p2_list_prod_pos hsmall_pos_el
  have hlarge_le_n : large.prod ≤ n := by
    rw [← hprod_n]
    exact Nat.le_mul_of_pos_right _ hsmall_prod_pos
  have hsmall_le_n : small.prod ≤ n := by
    rw [← hprod_n]
    exact Nat.le_mul_of_pos_left _ hlarge_prod_pos
  have hlarge_len : large.length ≤ 162 := by
    by_contra hgt
    push_neg at hgt
    have hne : large ≠ [] := by
      intro he
      rw [he, List.length_nil] at hgt
      omega
    have hprod_gt : r32 ^ large.length < (large.prod : ℝ) :=
      p2_list_prod_gt_pow hr32_pos hne (fun p hp => (hlarge_pr p hp).2)
    have hpow_le : r32 ^ (160 : ℕ) ≤ r32 ^ large.length :=
      pow_le_pow_right₀ hr32_ge1 (by omega)
    have hprod_le : (large.prod : ℝ) ≤ (P : ℝ) ^ (5 : ℕ) := by
      exact_mod_cast (hlarge_le_n.trans hnP5)
    linarith [hr32_160]
  have h1_le_P16 : ((1 : ℕ) : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ) := by
    push_cast
    exact Real.one_le_rpow hP1 (by norm_num)
  obtain ⟨hbs_len1, hbs_prod_eq, hbs_mem_hi, _, hbs_strict⟩ :=
    p2_greedy_spec hP2 small 1 le_rfl h1_le_P16 hsmall_pr
  set bs := p2_greedy P 1 small
  have hbs_prod : bs.prod = small.prod := by
    rw [hbs_prod_eq, one_mul]
  have hbs_len : bs.length ≤ 162 := by
    by_contra hgt
    push_neg at hgt
    have hstrict : r32 ^ (bs.length - 1) < (bs.prod : ℝ) := hbs_strict (by omega)
    have hpow_le : r32 ^ (160 : ℕ) ≤ r32 ^ (bs.length - 1) :=
      pow_le_pow_right₀ hr32_ge1 (by omega)
    have hprod_le : (bs.prod : ℝ) ≤ (P : ℝ) ^ (5 : ℕ) := by
      rw [hbs_prod]
      exact_mod_cast (hsmall_le_n.trans hnP5)
    linarith [hr32_160]
  have hbv_ge1 : (1 : ℝ) ≤ (b : ℝ) * v := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    exact one_le_mul_of_one_le_of_one_le hb1 hv
  have hv0 : 0 ≤ v := by linarith
  have hW_large : p2_weight b v large.prod ≤ ((b : ℝ) * v) ^ (162 : ℕ) := by
    calc p2_weight b v large.prod
        ≤ (large.map (p2_weight b v)).prod := p2_weight_list_prod hv0 hlarge_pos_el
      _ ≤ ((b : ℝ) * v) ^ large.length := by
          refine p2_list_map_prod_le_pow (f := p2_weight b v) (bs := large) (by linarith) ?_
          intro p hp
          rw [p2_weight_prime b v (hlarge_pr p hp).1]
          exact ⟨by linarith, le_rfl⟩
      _ ≤ ((b : ℝ) * v) ^ (162 : ℕ) := pow_le_pow_right₀ hbv_ge1 hlarge_len
  have hbs_ne : bs ≠ [] := by
    intro he
    rw [he, List.length_nil] at hbs_len1
    omega
  obtain ⟨d0, hd0_mem, hd0_max⟩ := p2_list_exists_max (f := p2_weight b v) hbs_ne
  have hd0_pos : 1 ≤ d0 := (hbs_mem_hi d0 hd0_mem).1
  have hd0_hi : (d0 : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ) := (hbs_mem_hi d0 hd0_mem).2
  have hd0_ge1 : 1 ≤ p2_weight b v d0 := p2_weight_ge_one hb hd0_pos hv
  have hd0_dvd_n : d0 ∣ n := by
    have hd_bs : d0 ∣ bs.prod := p2_list_mem_dvd_prod hd0_mem
    rw [hbs_prod] at hd_bs
    rw [← hprod_n]
    exact dvd_mul_of_dvd_right hd_bs large.prod
  set S := (Nat.divisors n).filter (fun d : ℕ => (d : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ))
  have hd0_in_S : d0 ∈ S :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd0_dvd_n, by omega⟩, hd0_hi⟩
  have hW_d0_eq : (p2_weight b v d0) ^ (162 : ℕ) =
      ((tauB b d0 : ℝ) ^ (162 : ℕ)) * v ^ (162 * omegaCount d0) := by
    unfold p2_weight
    rw [mul_pow, ← pow_mul, mul_comm (omegaCount d0) 162]
  have hW_small : p2_weight b v small.prod ≤
      Finset.sum S (fun d => ((tauB b d : ℝ) ^ (162 : ℕ)) * v ^ (162 * omegaCount d)) := by
    rw [← hbs_prod]
    calc p2_weight b v bs.prod
        ≤ (bs.map (p2_weight b v)).prod :=
          p2_weight_list_prod hv0 (fun d hd => (hbs_mem_hi d hd).1)
      _ ≤ (p2_weight b v d0) ^ bs.length := by
          refine p2_list_map_prod_le_pow (f := p2_weight b v) (bs := bs) (by linarith) ?_
          intro d hd
          have hw1 : 1 ≤ p2_weight b v d := p2_weight_ge_one hb (hbs_mem_hi d hd).1 hv
          exact ⟨by linarith, hd0_max d hd⟩
      _ ≤ (p2_weight b v d0) ^ (162 : ℕ) := pow_le_pow_right₀ hd0_ge1 hbs_len
      _ = ((tauB b d0 : ℝ) ^ (162 : ℕ)) * v ^ (162 * omegaCount d0) := hW_d0_eq
      _ ≤ Finset.sum S (fun d => ((tauB b d : ℝ) ^ (162 : ℕ)) * v ^ (162 * omegaCount d)) := by
          apply Finset.single_le_sum (fun d _ => by positivity) hd0_in_S
  change p2_weight b v n ≤ _
  rw [← hprod_n]
  calc p2_weight b v (large.prod * small.prod)
      ≤ p2_weight b v large.prod * p2_weight b v small.prod :=
        p2_weight_submul hlarge_prod_pos hsmall_prod_pos hv0
    _ ≤ (((b : ℝ) * v) ^ (162 : ℕ)) *
          Finset.sum S (fun d => ((tauB b d : ℝ) ^ (162 : ℕ)) * v ^ (162 * omegaCount d)) := by
        apply mul_le_mul hW_large hW_small
        · unfold p2_weight; positivity
        · positivity

/- Section 2: Lemma 4 elementary properties -/

private def p2_polySum {R : Type*} [CommRing R] (k r : ℕ) (x : Fin (2 ^ r) → R) : R :=
  Finset.sum Finset.univ (fun i : Fin (2 ^ r) =>
    if i.1 < 2 ^ (r - 1) then x i ^ k else -(x i ^ k))

private theorem p2_map_polySum {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (k r : ℕ) (x : Fin (2 ^ r) → R) :
    f (p2_polySum k r x) = p2_polySum k r (fun i => f (x i)) := by
  unfold p2_polySum
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp

theorem lemma_4_rho_one :
    ∀ k r : ℕ, rhoFull k r 1 = 1 ∧ rhoUnits k r 1 = 1 := by
  intro k r
  have hzero1 : ∀ z : ZMod 1, z = 0 := fun z => Subsingleton.elim z 0
  have hunit1 : ∀ z : ZMod 1, IsUnit z := by
    intro z
    rw [Subsingleton.elim z (1 : ZMod 1)]
    exact isUnit_one
  constructor
  · unfold rhoFull
    simp only [one_ne_zero, ↓reduceDIte, Nat.cast_one, one_pow, div_one]
    have hfilt : (Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod 1 =>
        Finset.sum Finset.univ (fun i : Fin (2 ^ r) =>
          if i.1 < 2 ^ (r - 1) then x i ^ k else -(x i ^ k)) = 0)) = Finset.univ := by
      ext x
      simp [hzero1]
    rw [hfilt, Finset.card_univ, Fintype.card_fun, ZMod.card, one_pow, Nat.cast_one]
  · unfold rhoUnits
    simp only [one_ne_zero, ↓reduceDIte, Nat.totient_one, Nat.cast_one, one_pow, div_one]
    have hfilt : (Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod 1 =>
        (∀ i, IsUnit (x i)) ∧
        Finset.sum Finset.univ (fun i : Fin (2 ^ r) =>
          if i.1 < 2 ^ (r - 1) then x i ^ k else -(x i ^ k)) = 0)) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun i => hunit1 (x i), by simp [hzero1]⟩
    rw [hfilt, Finset.card_univ, Fintype.card_fun, ZMod.card, one_pow, Nat.cast_one]

theorem lemma_4_rho_nonneg :
    ∀ k r d : ℕ, 0 ≤ rhoFull k r d ∧ 0 ≤ rhoUnits k r d := by
  intro k r d
  constructor
  · unfold rhoFull
    split_ifs
    · exact le_rfl
    · positivity
  · unfold rhoUnits
    split_ifs
    · exact le_rfl
    · positivity

theorem lemma_4_rho_mul :
    ∀ k r m n : ℕ, ValidKR k r → 1 ≤ m → 1 ≤ n → Nat.Coprime m n →
      rhoFull k r (m * n) = rhoFull k r m * rhoFull k r n ∧
      rhoUnits k r (m * n) = rhoUnits k r m * rhoUnits k r n := by
  intro k r m n _ hm hn hcop
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  letI : NeZero m := ⟨hm0⟩
  letI : NeZero n := ⟨hn0⟩
  letI : NeZero (m * n) := ⟨hmn0⟩
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  let f1 : ZMod (m * n) →+* ZMod m := (RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom
  let f2 : ZMod (m * n) →+* ZMod n := (RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom
  let E : (Fin (2 ^ r) → ZMod (m * n)) ≃ (Fin (2 ^ r) → ZMod m) × (Fin (2 ^ r) → ZMod n) :=
    { toFun := fun x => (fun i => (e (x i)).1, fun i => (e (x i)).2)
      invFun := fun yz i => e.symm (yz.1 i, yz.2 i)
      left_inv := fun x => by
        ext i
        simp
      right_inv := fun ⟨y, z⟩ => by
        ext i <;> simp }
  have hsum_iff : ∀ x : Fin (2 ^ r) → ZMod (m * n),
      p2_polySum k r x = 0 ↔
        p2_polySum k r (E x).1 = 0 ∧ p2_polySum k r (E x).2 = 0 := by
    intro x
    have hf1 : p2_polySum k r (E x).1 = (e (p2_polySum k r x)).1 :=
      (p2_map_polySum f1 k r x).symm
    have hf2 : p2_polySum k r (E x).2 = (e (p2_polySum k r x)).2 :=
      (p2_map_polySum f2 k r x).symm
    rw [hf1, hf2]
    change p2_polySum k r x = 0 ↔
      (e (p2_polySum k r x)).1 = (0 : ZMod m × ZMod n).1 ∧
      (e (p2_polySum k r x)).2 = (0 : ZMod m × ZMod n).2
    rw [← Prod.ext_iff]
    exact ⟨fun h => by rw [h, map_zero], fun h => e.injective (by rw [h, map_zero])⟩
  have hunit_iff : ∀ x : Fin (2 ^ r) → ZMod (m * n),
      (∀ i, IsUnit (x i)) ↔ (∀ i, IsUnit ((E x).1 i)) ∧ (∀ i, IsUnit ((E x).2 i)) := by
    intro x
    have hi : ∀ i, IsUnit (x i) ↔ IsUnit ((e (x i)).1) ∧ IsUnit ((e (x i)).2) := by
      intro i
      have heu : IsUnit (x i) ↔ IsUnit (e (x i)) :=
        ⟨fun hu => hu.map e.toRingHom.toMonoidHom,
         fun hu => by simpa using hu.map e.symm.toRingHom.toMonoidHom⟩
      rw [heu, Prod.isUnit_iff]
    exact ⟨fun h => ⟨fun i => ((hi i).mp (h i)).1, fun i => ((hi i).mp (h i)).2⟩,
      fun ⟨h1, h2⟩ i => (hi i).mpr ⟨h1 i, h2 i⟩⟩
  constructor
  · unfold rhoFull
    simp only [hm0, hn0, hmn0, ↓reduceDIte]
    change (((Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod (m * n) => p2_polySum k r x = 0)).card : ℝ) /
        (((m * n : ℕ) : ℝ) ^ (2 ^ r))) =
      (((Finset.univ.filter (fun y : Fin (2 ^ r) → ZMod m => p2_polySum k r y = 0)).card : ℝ) /
        ((m : ℝ) ^ (2 ^ r))) *
      (((Finset.univ.filter (fun z : Fin (2 ^ r) → ZMod n => p2_polySum k r z = 0)).card : ℝ) /
        ((n : ℝ) ^ (2 ^ r)))
    set Sm := Finset.univ.filter (fun y : Fin (2 ^ r) → ZMod m => p2_polySum k r y = 0)
    set Sn := Finset.univ.filter (fun z : Fin (2 ^ r) → ZMod n => p2_polySum k r z = 0)
    set Smn := Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod (m * n) => p2_polySum k r x = 0)
    have hcard : Smn.card = Sm.card * Sn.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun x _ => E x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        have hs := (hsum_iff x).mp hx.2
        exact ⟨⟨Finset.mem_univ _, hs.1⟩, ⟨Finset.mem_univ _, hs.2⟩⟩
      · intro x₁ _ x₂ _ h
        exact E.injective h
      · intro yz hyz
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hyz
        refine ⟨E.symm yz, ?_, E.apply_symm_apply yz⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (hsum_iff (E.symm yz)).mpr ?_⟩
        rw [E.apply_symm_apply]
        exact ⟨hyz.1.2, hyz.2.2⟩
    rw [hcard, Nat.cast_mul, Nat.cast_mul, mul_pow, mul_div_mul_comm]
  · unfold rhoUnits
    simp only [hm0, hn0, hmn0, ↓reduceDIte]
    change (((Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod (m * n) =>
        (∀ i, IsUnit (x i)) ∧ p2_polySum k r x = 0)).card : ℝ) /
        ((Nat.totient (m * n) : ℝ) ^ (2 ^ r))) =
      (((Finset.univ.filter (fun y : Fin (2 ^ r) → ZMod m =>
        (∀ i, IsUnit (y i)) ∧ p2_polySum k r y = 0)).card : ℝ) /
        ((Nat.totient m : ℝ) ^ (2 ^ r))) *
      (((Finset.univ.filter (fun z : Fin (2 ^ r) → ZMod n =>
        (∀ i, IsUnit (z i)) ∧ p2_polySum k r z = 0)).card : ℝ) /
        ((Nat.totient n : ℝ) ^ (2 ^ r)))
    set Um := Finset.univ.filter (fun y : Fin (2 ^ r) → ZMod m => (∀ i, IsUnit (y i)) ∧ p2_polySum k r y = 0)
    set Un := Finset.univ.filter (fun z : Fin (2 ^ r) → ZMod n => (∀ i, IsUnit (z i)) ∧ p2_polySum k r z = 0)
    set Umn := Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod (m * n) => (∀ i, IsUnit (x i)) ∧ p2_polySum k r x = 0)
    have hcard : Umn.card = Um.card * Un.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun x _ => E x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        have hu := (hunit_iff x).mp hx.2.1
        have hs := (hsum_iff x).mp hx.2.2
        exact ⟨⟨Finset.mem_univ _, hu.1, hs.1⟩, ⟨Finset.mem_univ _, hu.2, hs.2⟩⟩
      · intro x₁ _ x₂ _ h
        exact E.injective h
      · intro yz hyz
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hyz
        refine ⟨E.symm yz, ?_, E.apply_symm_apply yz⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [hunit_iff, E.apply_symm_apply]
          exact ⟨hyz.1.2.1, hyz.2.2.1⟩
        · rw [hsum_iff, E.apply_symm_apply]
          exact ⟨hyz.1.2.2, hyz.2.2.2⟩
    rw [hcard, Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul, mul_pow, mul_div_mul_comm]

/- Section 3: Fiber counting helper and prime-field / Gauss-sum bounds for Lemma 4 -/

private theorem p2_card_units_filter (d : ℕ) [NeZero d] :
    (Finset.univ.filter (fun z : ZMod d => IsUnit z)).card = Nat.totient d := by
  rw [← ZMod.card_units_eq_totient d, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (u : (ZMod d)ˣ) _ => (u : ZMod d)) ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
  · intro u₁ _ u₂ _ h
    exact Units.ext h
  · intro z hz
    obtain ⟨_, hu⟩ := Finset.mem_filter.mp hz
    exact ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩

private theorem p2_card_fun_fiber_le {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (i₀ : ι) (P : α → Prop) [DecidablePred P]
    (Q : (ι → α) → Prop) [DecidablePred Q] (B : ℕ)
    (hP : ∀ x : ι → α, Q x → ∀ i : ι, i ≠ i₀ → P (x i))
    (hB : ∀ y : {i : ι // i ≠ i₀} → {a : α // P a},
      (Finset.univ.filter (fun a₀ : α =>
        Q (fun i => if h : i = i₀ then a₀ else (y ⟨i, h⟩).1))).card ≤ B) :
    (Finset.univ.filter Q).card ≤ B * (Finset.univ.filter P).card ^ (Fintype.card ι - 1) := by
  let SP := Finset.univ.filter P
  let Rest := {i : ι // i ≠ i₀} → {a : α // a ∈ SP}
  let upd : Rest → α → (ι → α) :=
    fun y a₀ i => if h : i = i₀ then a₀ else (y ⟨i, h⟩).1
  have hsub : Finset.univ.filter Q ⊆
      Finset.univ.biUnion (fun y : Rest =>
        (Finset.univ.filter (fun a₀ : α => Q (upd y a₀))).image (upd y)) := by
    intro x hx
    obtain ⟨_, hQx⟩ := Finset.mem_filter.mp hx
    let y : Rest := fun j => ⟨x j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP x hQx j.1 j.2⟩⟩
    have hupd : upd y (x i₀) = x := by
      ext i
      dsimp [upd, y]
      split_ifs with h
      · rw [h]
      · rfl
    rw [Finset.mem_biUnion]
    refine ⟨y, Finset.mem_univ _, Finset.mem_image.mpr ⟨x i₀, ?_, hupd⟩⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rwa [hupd]⟩
  have hcard_rest : Fintype.card Rest = SP.card ^ (Fintype.card ι - 1) := by
    rw [Fintype.card_fun, Fintype.card_coe]
    congr 1
    change Fintype.card {i : ι // ¬ (i = i₀)} = Fintype.card ι - 1
    have h1 : Fintype.card {i : ι // i = i₀} = 1 :=
      @Fintype.card_unique {i : ι // i = i₀} _ _
    rw [Fintype.card_subtype_compl, h1]
  calc (Finset.univ.filter Q).card
      ≤ (Finset.univ.biUnion (fun y : Rest =>
          (Finset.univ.filter (fun a₀ : α => Q (upd y a₀))).image (upd y))).card :=
        Finset.card_le_card hsub
    _ ≤ Finset.sum Finset.univ (fun y : Rest =>
          ((Finset.univ.filter (fun a₀ : α => Q (upd y a₀))).image (upd y)).card) :=
        Finset.card_biUnion_le
    _ ≤ Finset.sum Finset.univ (fun y : Rest =>
          (Finset.univ.filter (fun a₀ : α => Q (upd y a₀))).card) :=
        Finset.sum_le_sum (fun y _ => Finset.card_image_le)
    _ ≤ Finset.sum (Finset.univ : Finset Rest) (fun _ => B) := by
        apply Finset.sum_le_sum
        intro y _
        let y' : {i : ι // i ≠ i₀} → {a : α // P a} :=
          fun j => ⟨(y j).1, (Finset.mem_filter.mp (y j).2).2⟩
        exact hB y'
    _ = B * SP.card ^ (Fintype.card ι - 1) := by
        rw [Finset.sum_const, Finset.card_univ, hcard_rest, smul_eq_mul, mul_comm]

private theorem p2_card_kth_roots_field {p k : ℕ} [NeZero p] (hp : Nat.Prime p) (hk : 1 ≤ k) (c : ZMod p) :
    (Finset.univ.filter (fun z : ZMod p => z ^ k = c)).card ≤ k := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let f : Polynomial (ZMod p) := Polynomial.X ^ k - Polynomial.C c
  have hf_ne : f ≠ 0 := by
    intro h0
    have hc : f.coeff k = 0 := by rw [h0, Polynomial.coeff_zero]
    have hk0 : k ≠ 0 := by omega
    simp [f, Polynomial.coeff_X_pow, Polynomial.coeff_C, hk0] at hc
  have hf_deg : f.natDegree ≤ k := by
    calc f.natDegree
        ≤ max (Polynomial.X ^ k : Polynomial (ZMod p)).natDegree (Polynomial.C c).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ max k 0 := max_le_max (by simp) (Polynomial.natDegree_C c).le
      _ = k := Nat.max_zero k
  have hsub : Finset.univ.filter (fun z : ZMod p => z ^ k = c) ⊆ f.roots.toFinset := by
    intro z hz
    obtain ⟨_, hzk⟩ := Finset.mem_filter.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot]
    simp [f, hzk]
  calc (Finset.univ.filter (fun z : ZMod p => z ^ k = c)).card
      ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ k := hf_deg

private theorem p2_polySum_split_at {R : Type*} [CommRing R] (k r : ℕ)
    (i₀ : Fin (2 ^ r)) (x : Fin (2 ^ r) → R) :
    p2_polySum k r x =
      (if i₀.1 < 2 ^ (r - 1) then x i₀ ^ k else -(x i₀ ^ k)) +
      Finset.sum (Finset.univ.erase i₀) (fun i =>
        if i.1 < 2 ^ (r - 1) then x i ^ k else -(x i ^ k)) := by
  unfold p2_polySum
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]

private theorem p2_rhoUnits_prime_r1 {k p : ℕ} (hk : 1 ≤ k) (hp : Nat.Prime p) :
    rhoUnits k 1 p ≤ (k : ℝ) / ((p : ℝ) - 1) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  letI : NeZero p := ⟨hp0⟩
  unfold rhoUnits
  simp only [hp0, ↓reduceDIte]
  change (((Finset.univ.filter (fun x : Fin (2 ^ 1) → ZMod p =>
      (∀ i, IsUnit (x i)) ∧ p2_polySum k 1 x = 0)).card : ℝ) /
      ((Nat.totient p : ℝ) ^ (2 ^ 1))) ≤ (k : ℝ) / ((p : ℝ) - 1)
  let i₀ : Fin (2 ^ 1) := ⟨0, by decide⟩
  have hcard : (Finset.univ.filter (fun x : Fin (2 ^ 1) → ZMod p =>
      (∀ i, IsUnit (x i)) ∧ p2_polySum k 1 x = 0)).card ≤
      k * (p - 1) := by
    have hcard0 := p2_card_fun_fiber_le i₀ IsUnit
      (fun x : Fin (2 ^ 1) → ZMod p => (∀ i, IsUnit (x i)) ∧ p2_polySum k 1 x = 0)
      k (fun x hx i _ => hx.1 i) (fun y => by
        let rest : ZMod p := Finset.sum (Finset.univ.erase i₀) (fun i =>
          if h : i = i₀ then 0 else
            if i.1 < 2 ^ (1 - 1) then ((y ⟨i, h⟩).1) ^ k else -(((y ⟨i, h⟩).1) ^ k))
        have hsub : Finset.univ.filter (fun a₀ : ZMod p =>
            (∀ i, IsUnit (if h : i = i₀ then a₀ else (y ⟨i, h⟩).1)) ∧
            p2_polySum k 1 (fun i => if h : i = i₀ then a₀ else (y ⟨i, h⟩).1) = 0) ⊆
            Finset.univ.filter (fun a₀ : ZMod p => a₀ ^ k = -rest) := by
          intro a₀ ha₀
          obtain ⟨_, _, hsum⟩ := Finset.mem_filter.mp ha₀
          rw [p2_polySum_split_at k 1 i₀] at hsum
          have hi0 : i₀.1 < 2 ^ (1 - 1) := by decide
          have hrest_eq : Finset.sum (Finset.univ.erase i₀) (fun i =>
              if i.1 < 2 ^ (1 - 1) then
                (if h : i = i₀ then a₀ else (y ⟨i, h⟩).1) ^ k
              else -((if h : i = i₀ then a₀ else (y ⟨i, h⟩).1) ^ k)) = rest := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            simp [hne]
          simp only [↓reduceDIte, hi0, ↓reduceIte, hrest_eq] at hsum
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq_neg_of_add_eq_zero_left hsum⟩
        exact (Finset.card_le_card hsub).trans (p2_card_kth_roots_field hp hk (-rest)))
    rw [p2_card_units_filter p, Fintype.card_fin, Nat.totient_prime hp] at hcard0
    simpa using hcard0
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub hp.one_lt.le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  rw [Nat.totient_prime hp, hp1_cast]
  have hcardR : (((Finset.univ.filter (fun x : Fin (2 ^ 1) → ZMod p =>
      (∀ i, IsUnit (x i)) ∧ p2_polySum k 1 x = 0)).card : ℝ)) ≤
      (k : ℝ) * ((p : ℝ) - 1) := by
    calc (((Finset.univ.filter (fun x : Fin (2 ^ 1) → ZMod p =>
          (∀ i, IsUnit (x i)) ∧ p2_polySum k 1 x = 0)).card : ℝ))
        ≤ ((k * (p - 1) : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (k : ℝ) * ((p : ℝ) - 1) := by rw [Nat.cast_mul, hp1_cast]
  calc (((Finset.univ.filter (fun x : Fin (2 ^ 1) → ZMod p =>
        (∀ i, IsUnit (x i)) ∧ p2_polySum k 1 x = 0)).card : ℝ)) / (((p : ℝ) - 1) ^ (2 ^ 1))
      ≤ ((k : ℝ) * ((p : ℝ) - 1)) / (((p : ℝ) - 1) ^ 2) :=
        div_le_div_of_nonneg_right hcardR (by positivity)
    _ = (k : ℝ) / ((p : ℝ) - 1) := by
        field_simp [hp1_pos.ne']

/- ePhase and finite-field character / Gauss-sum helpers -/

private theorem p2_ePhase_zero : ePhase 0 = 1 := by
  unfold ePhase
  simp

private theorem p2_ePhase_add (s t : ℝ) : ePhase (s + t) = ePhase s * ePhase t := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem p2_ePhase_one : ePhase 1 = 1 := by
  unfold ePhase
  have h : ((2 * Real.pi * (1 : ℝ) : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private theorem p2_ePhase_nat (n : ℕ) : ePhase (n : ℝ) = 1 := by
  induction n with
  | zero => simp [p2_ePhase_zero]
  | succ n ih =>
      push_cast
      rw [p2_ePhase_add, ih, p2_ePhase_one, mul_one]

private theorem p2_ePhase_int (m : ℤ) : ePhase (m : ℝ) = 1 := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact_mod_cast p2_ePhase_nat n
  · have hmul : ePhase (-(n : ℝ)) * ePhase (n : ℝ) = 1 := by
      rw [← p2_ePhase_add, neg_add_cancel, p2_ePhase_zero]
    rw [p2_ePhase_nat, mul_one] at hmul
    simpa using hmul

private theorem p2_ePhase_add_int (t : ℝ) (m : ℤ) : ePhase (t + (m : ℝ)) = ePhase t := by
  rw [p2_ePhase_add, p2_ePhase_int, mul_one]

private theorem p2_ePhase_norm (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  exact Complex.norm_exp_ofReal_mul_I _

private theorem p2_ePhase_mul_conj (t : ℝ) : ePhase t * star (ePhase t) = 1 := by
  change ePhase t * (starRingEnd ℂ) (ePhase t) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, p2_ePhase_norm]
  norm_num

private theorem p2_ePhase_neg (t : ℝ) : ePhase (-t) = star (ePhase t) := by
  have h1 : ePhase t * ePhase (-t) = 1 := by
    rw [← p2_ePhase_add, add_neg_cancel, p2_ePhase_zero]
  have h2 : ePhase t * star (ePhase t) = 1 := p2_ePhase_mul_conj t
  have hne : ePhase t ≠ 0 := by
    intro h0
    have := p2_ePhase_norm t
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private theorem p2_ePhase_ne_one_of_Ioo {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ePhase t ≠ 1 := by
  have hsmall : ∀ {s : ℝ}, 0 < s → s < 1 / 2 → ePhase s ≠ 1 := by
    intro s hs0 hs1 heq
    have hpi : 0 < Real.pi := Real.pi_pos
    have him : (ePhase s).im = Real.sin (2 * Real.pi * s) := by
      unfold ePhase
      exact Complex.exp_ofReal_mul_I_im (2 * Real.pi * s)
    have hsin_pos : 0 < Real.sin (2 * Real.pi * s) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
    rw [heq, Complex.one_im] at him
    linarith
  rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
  · exact hsmall h0 hlt
  · intro heq
    have hre : (ePhase (1 / 2 : ℝ)).re = Real.cos Real.pi := by
      unfold ePhase
      have h : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
      rw [h]
      exact Complex.exp_ofReal_mul_I_re Real.pi
    rw [heq, Complex.one_re, Real.cos_pi] at hre
    norm_num at hre
  · intro heq
    have h1t : ePhase (1 - t) = 1 := by
      calc ePhase (1 - t) = ePhase (1 - t) * 1 := (mul_one _).symm
        _ = ePhase (1 - t) * ePhase t := by rw [heq]
        _ = ePhase ((1 - t) + t) := (p2_ePhase_add _ _).symm
        _ = ePhase 1 := by ring_nf
        _ = 1 := p2_ePhase_one
    exact hsmall (by linarith) (by linarith) h1t

private noncomputable def p2_psi (p : ℕ) (z : ZMod p) : ℂ :=
  ePhase ((z.val : ℝ) / (p : ℝ))

private theorem p2_psi_zero {p : ℕ} [NeZero p] : p2_psi p 0 = 1 := by
  unfold p2_psi
  rw [ZMod.val_zero, Nat.cast_zero, zero_div, p2_ePhase_zero]

private theorem p2_psi_add {p : ℕ} (hp : Nat.Prime p) (x y : ZMod p) :
    p2_psi p (x + y) = p2_psi p x * p2_psi p y := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdvd : ((p : ℤ)) ∣ (((x.val + y.val : ℕ) : ℤ) - ((x + y).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  obtain ⟨m, hm⟩ := hdvd
  have hreal : ((x.val : ℝ) + (y.val : ℝ)) - ((x + y).val : ℝ) = (p : ℝ) * (m : ℝ) := by
    exact_mod_cast hm
  have hdiv : (x.val : ℝ) / (p : ℝ) + (y.val : ℝ) / (p : ℝ) =
      ((x + y).val : ℝ) / (p : ℝ) + (m : ℝ) := by
    field_simp [hpR]
    linarith
  unfold p2_psi
  rw [← p2_ePhase_add, hdiv, p2_ePhase_add_int]

private theorem p2_psi_neg {p : ℕ} (hp : Nat.Prime p) (x : ZMod p) :
    p2_psi p (-x) = star (p2_psi p x) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have h1 : p2_psi p x * p2_psi p (-x) = 1 := by
    rw [← p2_psi_add hp, add_neg_cancel, p2_psi_zero]
  have h2 : p2_psi p x * star (p2_psi p x) = 1 := p2_ePhase_mul_conj _
  have hne : p2_psi p x ≠ 0 := by
    intro h0
    have := p2_ePhase_norm ((x.val : ℝ) / (p : ℝ))
    change ‖p2_psi p x‖ = 1 at this
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private theorem p2_psi_sum_univ {p : ℕ} [NeZero p] (hp : Nat.Prime p) (z : ZMod p) :
    Finset.sum Finset.univ (fun a : ZMod p => p2_psi p (a * z)) =
      if z = 0 then (p : ℂ) else 0 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  split_ifs with hz
  · subst hz
    simp [p2_psi_zero, ZMod.card]
  · have hval_pos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hz ((ZMod.val_eq_zero z).mp h0))
    have hval_lt : z.val < p := ZMod.val_lt z
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hne1 : p2_psi p z ≠ 1 := by
      apply p2_ePhase_ne_one_of_Ioo
      · exact div_pos (by exact_mod_cast hval_pos) hp_pos
      · rw [div_lt_one hp_pos]
        exact_mod_cast hval_lt
    set S := Finset.sum Finset.univ (fun a : ZMod p => p2_psi p (a * z))
    have hshift : p2_psi p z * S = S := by
      dsimp [S]
      rw [Finset.mul_sum]
      have hbij : Finset.sum Finset.univ (fun a : ZMod p => p2_psi p z * p2_psi p (a * z)) =
          Finset.sum Finset.univ (fun a : ZMod p => p2_psi p ((a + 1) * z)) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← p2_psi_add hp]
        congr 1
        ring
      rw [hbij]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p))
        (fun a => p2_psi p ((a + 1) * z)) (fun b => p2_psi p (b * z)) (fun _ => rfl)
    have hmul0 : (p2_psi p z - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

private theorem p2_psi_sum_units {p : ℕ} [NeZero p] (hp : Nat.Prime p) (z : ZMod p) :
    Finset.sum Finset.univ (fun u : (ZMod p)ˣ => p2_psi p (z * (u : ZMod p))) =
      if z = 0 then ((p : ℂ) - 1) else -1 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have huniv : Finset.sum Finset.univ (fun x : ZMod p => p2_psi p (z * x)) =
      p2_psi p (z * 0) + Finset.sum (Finset.univ.erase (0 : ZMod p))
        (fun x => p2_psi p (z * x)) :=
    (Finset.add_sum_erase Finset.univ (fun x : ZMod p => p2_psi p (z * x))
      (Finset.mem_univ (0 : ZMod p))).symm
  have herase : Finset.sum Finset.univ (fun u : (ZMod p)ˣ => p2_psi p (z * (u : ZMod p))) =
      Finset.sum (Finset.univ.erase (0 : ZMod p)) (fun x => p2_psi p (z * x)) := by
    refine Finset.sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p)) ?_ ?_ ?_ ?_
    · intro u _
      exact Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h
      exact Units.ext h
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  have hcomm : Finset.sum Finset.univ (fun x : ZMod p => p2_psi p (z * x)) =
      Finset.sum Finset.univ (fun x : ZMod p => p2_psi p (x * z)) :=
    Finset.sum_congr rfl (fun x _ => by rw [mul_comm])
  rw [hcomm, p2_psi_sum_univ hp z, mul_zero, p2_psi_zero, ← herase] at huniv
  split_ifs at huniv ⊢
  · linear_combination -huniv
  · linear_combination -huniv

private theorem p2_gauss_bound {p k : ℕ} [NeZero p] (hp : Nat.Prime p) (hk : 1 ≤ k)
    (a : ZMod p) (ha : a ≠ 0) :
    ‖Finset.sum Finset.univ (fun u : (ZMod p)ˣ => p2_psi p (a * ((u : ZMod p) ^ k)))‖ ≤
      (k : ℝ) * Real.sqrt (p : ℝ) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_pos : 0 < p - 1 := by omega
  have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  obtain ⟨u₀, hu₀⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hu₀_pow : u₀ ^ (p - 1) = 1 := by
    rw [← hcard_units]
    exact pow_card_eq_one
  let fU : Fin (p - 1) → (ZMod p)ˣ := fun v => u₀ ^ v.1
  have hfU_surj : Function.Surjective fU := by
    intro u
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hu₀ u)
    have hnat_pow : ∀ n : ℕ, ∃ v : Fin (p - 1), fU v = u₀ ^ n := by
      intro n
      refine ⟨⟨Nat.mod n (p - 1), Nat.mod_lt n hp1_pos⟩, ?_⟩
      dsimp [fU]
      conv_rhs => rw [← p2_div_add_mod n (p - 1)]
      rw [pow_add, pow_mul, hu₀_pow, one_pow, one_mul]
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast]
      exact hnat_pow n
    · obtain ⟨v0, hv0⟩ := hnat_pow n
      dsimp [fU] at hv0
      by_cases hvz : v0.1 = 0
      · refine ⟨⟨0, hp1_pos⟩, ?_⟩
        dsimp [fU]
        rw [zpow_neg, zpow_natCast, ← hv0, hvz, pow_zero, inv_one]
      · refine ⟨⟨(p - 1) - v0.1, by have := v0.2; omega⟩, ?_⟩
        dsimp [fU]
        rw [zpow_neg, zpow_natCast, ← hv0]
        apply mul_left_cancel (a := u₀ ^ v0.1)
        rw [← pow_add, show v0.1 + ((p - 1) - v0.1) = p - 1 by have := v0.2; omega,
          hu₀_pow, mul_inv_cancel]
  have hfU_bij : Function.Bijective fU :=
    (Fintype.bijective_iff_surjective_and_card fU).mpr
      ⟨hfU_surj, by rw [Fintype.card_fin, hcard_units]⟩
  let eU : Fin (p - 1) ≃ (ZMod p)ˣ := Equiv.ofBijective fU hfU_bij
  have heU_apply : ∀ v : Fin (p - 1), eU v = u₀ ^ v.1 := fun _ => rfl
  have heU_pow : ∀ n : ℕ, u₀ ^ n = eU ⟨Nat.mod n (p - 1), Nat.mod_lt n hp1_pos⟩ := by
    intro n
    rw [heU_apply]
    conv_lhs => rw [← p2_div_add_mod n (p - 1)]
    rw [pow_add, pow_mul, hu₀_pow, one_pow, one_mul]
  have heU_one : (eU.symm 1).1 = 0 := by
    have h0 : eU ⟨0, hp1_pos⟩ = 1 := by rw [heU_apply, pow_zero]
    rw [← h0, eU.symm_apply_apply]
  have heU_mul : ∀ u₁ u₂ : (ZMod p)ˣ,
      (eU.symm (u₁ * u₂)).1 = Nat.mod ((eU.symm u₁).1 + (eU.symm u₂).1) (p - 1) := by
    intro u₁ u₂
    have hmul : u₁ * u₂ =
        eU ⟨Nat.mod ((eU.symm u₁).1 + (eU.symm u₂).1) (p - 1), Nat.mod_lt _ hp1_pos⟩ := by
      conv_lhs => rw [← eU.apply_symm_apply u₁, ← eU.apply_symm_apply u₂]
      rw [heU_apply, heU_apply, ← pow_add, heU_pow]
    rw [hmul, eU.symm_apply_apply]
  set g : ℕ := Nat.gcd k (p - 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (p - 1) (by omega)
  have hg_le_k : g ≤ k := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k (p - 1))
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k (p - 1)
  have hg_dvd_p1 : g ∣ p - 1 := Nat.gcd_dvd_right k (p - 1)
  let chi : Fin g → (ZMod p)ˣ → ℂ :=
    fun j u => ePhase (((j.1 : ℝ) * ((eU.symm u).1 : ℝ)) / (g : ℝ))
  have hchi_one : ∀ j : Fin g, chi j 1 = 1 := by
    intro j
    dsimp [chi]
    rw [heU_one, Nat.cast_zero, mul_zero, zero_div, p2_ePhase_zero]
  have hchi_zero_idx : ∀ u : (ZMod p)ˣ, chi ⟨0, hg_pos⟩ u = 1 := by
    intro u
    dsimp [chi]
    rw [Nat.cast_zero, zero_mul, zero_div, p2_ePhase_zero]
  have hchi_mul : ∀ (j : Fin g) (u₁ u₂ : (ZMod p)ˣ),
      chi j (u₁ * u₂) = chi j u₁ * chi j u₂ := by
    intro j u₁ u₂
    dsimp [chi]
    rw [heU_mul u₁ u₂, ← p2_ePhase_add]
    obtain ⟨qg, hqg⟩ := hg_dvd_p1
    set s := (eU.symm u₁).1 + (eU.symm u₂).1
    have hdiv := Nat.div_add_mod s (p - 1)
    have hs_eq : (s : ℝ) = ((Nat.mod s (p - 1) : ℕ) : ℝ) +
        (g : ℝ) * (((qg * (s / (p - 1)) : ℕ) : ℤ) : ℝ) := by
      have hnat : s = Nat.mod s (p - 1) + g * (qg * (s / (p - 1))) := by
        calc s = (p - 1) * (s / (p - 1)) + Nat.mod s (p - 1) := hdiv.symm
          _ = Nat.mod s (p - 1) + g * (qg * (s / (p - 1))) := by rw [hqg]; ring
      exact_mod_cast hnat
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have harg : (j.1 : ℝ) * ((eU.symm u₁).1 : ℝ) / (g : ℝ) +
        (j.1 : ℝ) * ((eU.symm u₂).1 : ℝ) / (g : ℝ) =
        (j.1 : ℝ) * ((Nat.mod s (p - 1) : ℕ) : ℝ) / (g : ℝ) +
        (((j.1 * (qg * (s / (p - 1))) : ℕ) : ℤ) : ℝ) := by
      have hs_cast : ((eU.symm u₁).1 : ℝ) + ((eU.symm u₂).1 : ℝ) = (s : ℝ) := by
        dsimp [s]; push_cast; rfl
      calc (j.1 : ℝ) * ((eU.symm u₁).1 : ℝ) / (g : ℝ) +
            (j.1 : ℝ) * ((eU.symm u₂).1 : ℝ) / (g : ℝ)
          = (j.1 : ℝ) * (((eU.symm u₁).1 : ℝ) + ((eU.symm u₂).1 : ℝ)) / (g : ℝ) := by ring
        _ = (j.1 : ℝ) * (s : ℝ) / (g : ℝ) := by rw [hs_cast]
        _ = (j.1 : ℝ) * ((Nat.mod s (p - 1) : ℕ) : ℝ) / (g : ℝ) +
            (((j.1 * (qg * (s / (p - 1))) : ℕ) : ℤ) : ℝ) := by
            rw [hs_eq]
            push_cast
            field_simp [hgR]
    rw [harg, p2_ePhase_add_int]
  have hchi_mul_conj : ∀ (j : Fin g) (u : (ZMod p)ˣ), chi j u * star (chi j u) = 1 :=
    fun j u => p2_ePhase_mul_conj _
  have hchi_sum_det : ∀ t : (ZMod p)ˣ,
      Finset.sum Finset.univ (fun j : Fin g => chi j t) =
        ((Finset.univ.filter (fun u : (ZMod p)ˣ => u ^ k = t)).card : ℂ) := by
    set m : ℕ := (p - 1) / g
    have hm_mul : g * m = p - 1 := Nat.mul_div_cancel' hg_dvd_p1
    have hm_pos : 0 < m := by
      rcases eq_or_ne m 0 with hm0 | hm0
      · rw [hm0, mul_zero] at hm_mul; omega
      · exact Nat.pos_of_ne_zero hm0
    let Kset := Finset.univ.filter (fun u : (ZMod p)ˣ => u ^ k = 1)
    have hK_card : Kset.card = g := by
      rw [← Fintype.card_fin g, ← Finset.card_univ]
      symm
      refine Finset.card_bij (fun (j : Fin g) _ => eU ⟨j.1 * m, by
          calc j.1 * m < g * m := Nat.mul_lt_mul_of_pos_right j.2 hm_pos
            _ = p - 1 := hm_mul⟩) ?_ ?_ ?_
      · intro j _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [heU_apply, ← pow_mul]
        obtain ⟨kq, hkq⟩ := hg_dvd_k
        have hmul_eq : j.1 * m * k = (p - 1) * (j.1 * kq) := by
          calc j.1 * m * k = (g * m) * (j.1 * kq) := by rw [hkq]; ring
            _ = (p - 1) * (j.1 * kq) := by rw [hm_mul]
        rw [hmul_eq, pow_mul, hu₀_pow, one_pow]
      · intro j₁ _ j₂ _ heq
        have hv := Fin.mk.inj (eU.injective heq)
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm_pos hv)
      · intro u hu
        obtain ⟨_, huk⟩ := Finset.mem_filter.mp hu
        set v := eU.symm u
        have huv : u = u₀ ^ v.1 := by
          conv_lhs => rw [← eU.apply_symm_apply u]
          rfl
        have hmod0 : Nat.mod (v.1 * k) (p - 1) = 0 := by
          have h1 : eU ⟨Nat.mod (v.1 * k) (p - 1), Nat.mod_lt _ hp1_pos⟩ = eU ⟨0, hp1_pos⟩ := by
            rw [← heU_pow, pow_mul, ← huv, huk, heU_apply, pow_zero]
          exact Fin.mk.inj (eU.injective h1)
        have hdvd_vk : p - 1 ∣ v.1 * k := Nat.dvd_of_mod_eq_zero hmod0
        have hcop_mk : Nat.Coprime m (k / g) := by
          dsimp [m, g]
          exact (p2_coprime_div_gcd hg_pos).symm
        have hmul_dvd : g * m ∣ g * ((k / g) * v.1) := by
          rw [hm_mul]
          have hk_eq : g * (k / g) = k := Nat.mul_div_cancel' hg_dvd_k
          have : g * ((k / g) * v.1) = v.1 * k := by
            calc g * ((k / g) * v.1) = (g * (k / g)) * v.1 := by ring
              _ = k * v.1 := by rw [hk_eq]
              _ = v.1 * k := mul_comm _ _
          rwa [this]
        have hm_dvd_v : m ∣ v.1 :=
          hcop_mk.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hg_pos.ne').mp hmul_dvd)
        obtain ⟨j0, hj0⟩ := hm_dvd_v
        have hj0_lt : j0 < g := by
          by_contra hge
          push_neg at hge
          have : p - 1 ≤ v.1 := by
            calc p - 1 = g * m := hm_mul.symm
              _ ≤ j0 * m := Nat.mul_le_mul_right m hge
              _ = v.1 := by rw [hj0]; ring
          exact absurd v.2 (not_lt.mpr this)
        refine ⟨⟨j0, hj0_lt⟩, Finset.mem_univ _, ?_⟩
        conv_rhs => rw [← eU.apply_symm_apply u]
        congr 1
        ext
        dsimp [v]
        rw [hj0]
        ring
    let Hset := Finset.univ.image (fun u : (ZMod p)ˣ => u ^ k)
    have hfiber_card : ∀ t ∈ Hset,
        (Finset.univ.filter (fun u : (ZMod p)ˣ => u ^ k = t)).card = g := by
      intro t ht
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp ht
      rw [← hK_card]
      refine Finset.card_bij (fun u _ => u * u₁⁻¹) ?_ ?_ ?_
      · intro u hu
        obtain ⟨_, huk⟩ := Finset.mem_filter.mp hu
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [mul_pow, huk, inv_pow, mul_inv_cancel]
      · intro a₁ _ a₂ _ h
        exact mul_right_cancel h
      · intro z hz
        obtain ⟨_, hzk⟩ := Finset.mem_filter.mp hz
        refine ⟨z * u₁, ?_, mul_inv_cancel_right z u₁⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [mul_pow, hzk, one_mul]⟩
    have hH_card : Hset.card = m := by
      have hsum_all : Finset.sum Hset
          (fun t => (Finset.univ.filter (fun u : (ZMod p)ˣ => u ^ k = t)).card) = p - 1 := by
        rw [← hcard_units, ← Finset.card_univ]
        exact (Finset.card_eq_sum_card_image (fun u : (ZMod p)ˣ => u ^ k) Finset.univ).symm
      rw [Finset.sum_congr rfl (fun t ht => hfiber_card t ht), Finset.sum_const, smul_eq_mul] at hsum_all
      have : Hset.card * g = m * g := by rw [hsum_all, ← hm_mul, mul_comm]
      exact Nat.eq_of_mul_eq_mul_right hg_pos this
    let Gdiv := Finset.univ.filter (fun t : (ZMod p)ˣ => g ∣ (eU.symm t).1)
    have hH_sub_G : Hset ⊆ Gdiv := by
      intro t ht
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hu_eq : u ^ k = eU ⟨Nat.mod ((eU.symm u).1 * k) (p - 1), Nat.mod_lt _ hp1_pos⟩ := by
        conv_lhs => rw [← eU.apply_symm_apply u]
        rw [heU_apply, ← pow_mul, heU_pow]
      rw [hu_eq, eU.symm_apply_apply]
      dsimp
      have hdiv := p2_div_add_mod ((eU.symm u).1 * k) (p - 1)
      have hd1 : g ∣ (eU.symm u).1 * k := dvd_mul_of_dvd_right hg_dvd_k _
      have hd2 : g ∣ (p - 1) * (((eU.symm u).1 * k) / (p - 1)) :=
        dvd_mul_of_dvd_left hg_dvd_p1 _
      exact (Nat.dvd_add_right hd2).mp (by rwa [hdiv])
    have hG_card : Gdiv.card = m := by
      rw [← Fintype.card_fin m, ← Finset.card_univ]
      symm
      refine Finset.card_bij (fun (q : Fin m) _ => eU ⟨g * q.1, by
          calc g * q.1 < g * m := Nat.mul_lt_mul_of_pos_left q.2 hg_pos
            _ = p - 1 := hm_mul⟩) ?_ ?_ ?_
      · intro q _
        rw [Finset.mem_filter, eU.symm_apply_apply]
        exact ⟨Finset.mem_univ _, dvd_mul_right g q.1⟩
      · intro q₁ _ q₂ _ heq
        have hv := Fin.mk.inj (eU.injective heq)
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hg_pos hv)
      · intro t ht
        obtain ⟨_, hgd⟩ := Finset.mem_filter.mp ht
        obtain ⟨q0, hq0⟩ := hgd
        have hq0_lt : q0 < m := by
          by_contra hge
          push_neg at hge
          have : p - 1 ≤ (eU.symm t).1 := by
            calc p - 1 = g * m := hm_mul.symm
              _ ≤ g * q0 := Nat.mul_le_mul_left g hge
              _ = (eU.symm t).1 := hq0.symm
          exact absurd (eU.symm t).2 (not_lt.mpr this)
        refine ⟨⟨q0, hq0_lt⟩, Finset.mem_univ _, ?_⟩
        conv_rhs => rw [← eU.apply_symm_apply t]
        congr 1
        ext
        dsimp
        exact hq0.symm
    have hHG_eq : Hset = Gdiv :=
      Finset.eq_of_subset_of_card_le hH_sub_G (by rw [hH_card, hG_card])
    intro t
    by_cases hgd : g ∣ (eU.symm t).1
    · have htH : t ∈ Hset := by
        rw [hHG_eq, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hgd⟩
      rw [hfiber_card t htH]
      obtain ⟨q0, hq0⟩ := hgd
      have hterm1 : ∀ j : Fin g, chi j t = 1 := by
        intro j
        dsimp [chi]
        rw [hq0]
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
        have harg : (j.1 : ℝ) * (((g * q0 : ℕ) : ℝ)) / (g : ℝ) = (((j.1 * q0 : ℕ) : ℤ) : ℝ) := by
          push_cast
          field_simp [hgR]
        rw [harg, p2_ePhase_int]
      simp [hterm1]
    · have ht_notH : t ∉ Hset := by
        rw [hHG_eq, Finset.mem_filter]
        intro h
        exact hgd h.2
      have hfib0 : (Finset.univ.filter (fun u : (ZMod p)ˣ => u ^ k = t)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ huk
        exact ht_notH (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, huk⟩)
      rw [hfib0, Nat.cast_zero]
      set w := (eU.symm t).1
      let zeta : ℂ := ePhase (((Nat.mod w g : ℕ) : ℝ) / (g : ℝ))
      have hzeta_ne1 : zeta ≠ 1 := by
        have hmod_pos : 0 < Nat.mod w g :=
          Nat.pos_of_ne_zero (fun h0 => hgd (Nat.dvd_of_mod_eq_zero h0))
        have hmod_lt : Nat.mod w g < g := Nat.mod_lt w hg_pos
        have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
        apply p2_ePhase_ne_one_of_Ioo
        · exact div_pos (by exact_mod_cast hmod_pos) hg_posR
        · rw [div_lt_one hg_posR]
          exact_mod_cast hmod_lt
      have hchi_pow : ∀ j : Fin g, chi j t = zeta ^ j.1 := by
        intro j
        dsimp [chi, zeta]
        have hzeta_j : (ePhase (((Nat.mod w g : ℕ) : ℝ) / (g : ℝ))) ^ j.1 =
            ePhase ((j.1 : ℝ) * ((Nat.mod w g : ℕ) : ℝ) / (g : ℝ)) := by
          induction j.1 with
          | zero => simp [p2_ePhase_zero]
          | succ n ih =>
              rw [pow_succ, ih, ← p2_ePhase_add]
              congr 1
              push_cast
              ring
        rw [hzeta_j]
        set q_wg : ℕ := w / g
        set r_wg : ℕ := Nat.mod w g
        have hdiv_wg : g * q_wg + r_wg = w := p2_div_add_mod w g
        have hw_cast : (w : ℝ) = (r_wg : ℝ) + (g : ℝ) * (q_wg : ℝ) := by
          have : w = r_wg + g * q_wg := by omega
          exact_mod_cast this
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
        have harg : (j.1 : ℝ) * (w : ℝ) / (g : ℝ) =
            (j.1 : ℝ) * (r_wg : ℝ) / (g : ℝ) + (((j.1 * q_wg : ℕ) : ℤ) : ℝ) := by
          rw [hw_cast]
          push_cast
          field_simp [hgR]
        change ePhase ((j.1 : ℝ) * (w : ℝ) / (g : ℝ)) = ePhase ((j.1 : ℝ) * (r_wg : ℝ) / (g : ℝ))
        rw [harg, p2_ePhase_add_int]
      have hfin_range : Finset.sum Finset.univ (fun j : Fin g => chi j t) =
          Finset.sum (Finset.range g) (fun n => zeta ^ n) := by
        rw [← Fin.sum_univ_eq_sum_range (fun n => zeta ^ n)]
        exact Finset.sum_congr rfl (fun j _ => hchi_pow j)
      rw [hfin_range]
      have hzeta_g : zeta ^ g = 1 := by
        have hpow : ∀ n : ℕ, zeta ^ n = ePhase ((n : ℝ) * ((Nat.mod w g : ℕ) : ℝ) / (g : ℝ)) := by
          intro n
          induction n with
          | zero => simp [p2_ePhase_zero]
          | succ n ih =>
              rw [pow_succ, ih, ← p2_ePhase_add]
              congr 1; push_cast; ring
        rw [hpow g]
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
        have hcancel : (g : ℝ) * ((Nat.mod w g : ℕ) : ℝ) / (g : ℝ) =
            (((Nat.mod w g : ℕ) : ℤ) : ℝ) := by
          push_cast; field_simp [hgR]
        rw [hcancel, p2_ePhase_int]
      have hgeom := geom_sum_mul zeta g
      rw [hzeta_g, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hzeta_ne1)
  let G : Fin g → ℂ :=
    fun j => Finset.sum Finset.univ (fun t : (ZMod p)ˣ => chi j t * p2_psi p (a * (t : ZMod p)))
  have hU_eq : Finset.sum Finset.univ (fun u : (ZMod p)ˣ => p2_psi p (a * ((u : ZMod p) ^ k))) =
      Finset.sum Finset.univ G := by
    have h1 : Finset.sum Finset.univ (fun j : Fin g => G j) =
        Finset.sum Finset.univ (fun t : (ZMod p)ˣ =>
          (Finset.sum Finset.univ (fun j : Fin g => chi j t)) * p2_psi p (a * (t : ZMod p))) := by
      dsimp [G]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.sum_mul]
    rw [h1]
    simp_rw [hchi_sum_det]
    symm
    have hpart : Finset.sum Finset.univ (fun u : (ZMod p)ˣ => p2_psi p (a * ((u : ZMod p) ^ k))) =
        Finset.sum Finset.univ (fun t : (ZMod p)ˣ =>
          Finset.sum (Finset.univ.filter (fun u : (ZMod p)ˣ => u ^ k = t))
            (fun u => p2_psi p (a * ((u : ZMod p) ^ k)))) := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext u
        simp
      · intro t₁ _ t₂ _ hne s hs1 hs2 u hu
        have h1 := (Finset.mem_filter.mp (hs1 hu)).2
        have h2 := (Finset.mem_filter.mp (hs2 hu)).2
        exact absurd (h1.symm.trans h2) hne
    rw [hpart]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have hconst : Finset.sum (Finset.univ.filter (fun u : (ZMod p)ˣ => u ^ k = t))
        (fun u => p2_psi p (a * ((u : ZMod p) ^ k))) =
        Finset.sum (Finset.univ.filter (fun u : (ZMod p)ˣ => u ^ k = t))
          (fun _ => p2_psi p (a * (t : ZMod p))) := by
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have huk : u ^ k = t := (Finset.mem_filter.mp hu).2
      have hcast : ((u : ZMod p) ^ k) = ((u ^ k : (ZMod p)ˣ) : ZMod p) :=
        (p2_units_val_pow u k).symm
      rw [hcast, huk]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hG_norm : ∀ j : Fin g, ‖G j‖ ≤ Real.sqrt (p : ℝ) := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hjeq : j = ⟨0, hg_pos⟩ := Fin.ext hj0
      rw [hjeq]
      have hG0 : G ⟨0, hg_pos⟩ = -1 := by
        dsimp [G]
        simp_rw [hchi_zero_idx, one_mul]
        rw [p2_psi_sum_units hp a]
        simp [ha]
      rw [hG0, norm_neg, norm_one]
      have h1p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
      simpa using Real.sqrt_le_sqrt h1p
    · have hp1_gt1 : 1 < p - 1 := by
        have : g ≤ p - 1 := Nat.le_of_dvd hp1_pos hg_dvd_p1
        have : 1 < g := by
          have := j.2
          omega
        omega
      have hchi_sum0 : Finset.sum Finset.univ (fun w : (ZMod p)ˣ => chi j w) = 0 := by
        let u1 : (ZMod p)ˣ := eU ⟨1, hp1_gt1⟩
        have hchi_u1 : chi j u1 ≠ 1 := by
          dsimp [chi, u1]
          rw [eU.symm_apply_apply]
          dsimp
          rw [Nat.cast_one, mul_one]
          have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
          have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
          apply p2_ePhase_ne_one_of_Ioo
          · exact div_pos (by exact_mod_cast hj_pos) hg_posR
          · rw [div_lt_one hg_posR]
            exact_mod_cast j.2
        set Sc := Finset.sum Finset.univ (fun w : (ZMod p)ˣ => chi j w)
        have hshift : chi j u1 * Sc = Sc := by
          dsimp [Sc]
          rw [Finset.mul_sum]
          simp_rw [← hchi_mul]
          exact Fintype.sum_equiv (Equiv.mulLeft u1)
            (fun w => chi j (u1 * w)) (fun w => chi j w) (fun _ => rfl)
        have hmul0 : (chi j u1 - 1) * Sc = 0 := by
          rw [sub_mul, one_mul, hshift, sub_self]
        exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hchi_u1)
      have hG_sq_C : G j * (starRingEnd ℂ) (G j) = (p : ℂ) := by
        dsimp [G]
        rw [map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, map_mul]
        have hsub_t : ∀ v : (ZMod p)ˣ,
            Finset.sum Finset.univ (fun t : (ZMod p)ˣ =>
              (chi j t * p2_psi p (a * (t : ZMod p))) *
              ((starRingEnd ℂ) (chi j v) * (starRingEnd ℂ) (p2_psi p (a * (v : ZMod p))))) =
            Finset.sum Finset.univ (fun w : (ZMod p)ˣ =>
              chi j w * p2_psi p (a * ((w : ZMod p) - 1) * (v : ZMod p))) := by
          intro v
          rw [← Fintype.sum_equiv (Equiv.mulRight v)
            (fun w => (chi j (w * v) * p2_psi p (a * ((w * v : (ZMod p)ˣ) : ZMod p))) *
              ((starRingEnd ℂ) (chi j v) * (starRingEnd ℂ) (p2_psi p (a * (v : ZMod p)))))
            (fun t => (chi j t * p2_psi p (a * (t : ZMod p))) *
              ((starRingEnd ℂ) (chi j v) * (starRingEnd ℂ) (p2_psi p (a * (v : ZMod p)))))
            (fun _ => rfl)]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          have hc1 : chi j (w * v) * (starRingEnd ℂ) (chi j v) = chi j w := by
            rw [hchi_mul, mul_assoc]
            change chi j w * (chi j v * star (chi j v)) = chi j w
            rw [hchi_mul_conj, mul_one]
          have hp1 : p2_psi p (a * ((w * v : (ZMod p)ˣ) : ZMod p)) *
              (starRingEnd ℂ) (p2_psi p (a * (v : ZMod p))) =
              p2_psi p (a * ((w : ZMod p) - 1) * (v : ZMod p)) := by
            change p2_psi p (a * ((w * v : (ZMod p)ˣ) : ZMod p)) *
              star (p2_psi p (a * (v : ZMod p))) = _
            rw [← p2_psi_neg hp, ← p2_psi_add hp, Units.val_mul]
            congr 1
            ring
          calc (chi j (w * v) * p2_psi p (a * ((w * v : (ZMod p)ˣ) : ZMod p))) *
                ((starRingEnd ℂ) (chi j v) * (starRingEnd ℂ) (p2_psi p (a * (v : ZMod p))))
              = (chi j (w * v) * (starRingEnd ℂ) (chi j v)) *
                (p2_psi p (a * ((w * v : (ZMod p)ˣ) : ZMod p)) *
                  (starRingEnd ℂ) (p2_psi p (a * (v : ZMod p)))) := by ring
            _ = chi j w * p2_psi p (a * ((w : ZMod p) - 1) * (v : ZMod p)) := by rw [hc1, hp1]
        rw [Finset.sum_comm]
        simp_rw [hsub_t]
        rw [Finset.sum_comm]
        have hinner : ∀ w : (ZMod p)ˣ,
            Finset.sum Finset.univ (fun v : (ZMod p)ˣ =>
              chi j w * p2_psi p (a * ((w : ZMod p) - 1) * (v : ZMod p))) =
            if w = 1 then ((p : ℂ) - 1) else -chi j w := by
          intro w
          rw [← Finset.mul_sum, p2_psi_sum_units hp (a * ((w : ZMod p) - 1))]
          by_cases hw1 : w = 1
          · subst hw1
            simp [hchi_one]
          · have hne0 : a * ((w : ZMod p) - 1) ≠ 0 := by
              refine mul_ne_zero ha (sub_ne_zero.mpr (fun hc => hw1 (Units.ext ?_)))
              simpa using hc
            simp [hw1, hne0]
        simp_rw [hinner]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : (ZMod p)ˣ))]
        have herase_sum : Finset.sum (Finset.univ.erase (1 : (ZMod p)ˣ))
            (fun w : (ZMod p)ˣ => if w = 1 then ((p : ℂ) - 1) else -chi j w) =
            -Finset.sum (Finset.univ.erase (1 : (ZMod p)ˣ)) (fun w => chi j w) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun w hw => ?_)
          simp [Finset.ne_of_mem_erase hw]
        have hchi_erase : Finset.sum (Finset.univ.erase (1 : (ZMod p)ˣ)) (fun w => chi j w) = -1 := by
          have hall := Finset.add_sum_erase Finset.univ (fun w => chi j w) (Finset.mem_univ (1 : (ZMod p)ˣ))
          rw [hchi_sum0, hchi_one] at hall
          linear_combination hall
        simp only [↓reduceIte, herase_sum, hchi_erase]
        ring
      have hG_sq_R : ‖G j‖ ^ 2 = (p : ℝ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hG_sq_C
        exact Complex.ofReal_injective (by simpa using hG_sq_C)
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
      exact le_of_eq (calc ‖G j‖ = Real.sqrt (‖G j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt (p : ℝ) := by rw [hG_sq_R])
  rw [hU_eq]
  calc ‖Finset.sum Finset.univ G‖
      ≤ Finset.sum Finset.univ (fun j : Fin g => ‖G j‖) := norm_sum_le _ _
    _ ≤ Finset.sum (Finset.univ : Finset (Fin g)) (fun _ => Real.sqrt (p : ℝ)) :=
        Finset.sum_le_sum (fun j _ => hG_norm j)
    _ = (g : ℝ) * Real.sqrt (p : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (k : ℝ) * Real.sqrt (p : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hg_le_k) (Real.sqrt_nonneg _)

private theorem p2_rhoUnits_prime_ge2 {k r p : ℕ}
    (hkr : ValidKR k r) (hp : Nat.Prime p) (hr2 : 2 ≤ r) :
    rhoUnits k r p ≤ 1 / (p : ℝ) + ((8 : ℝ) ^ (8 : ℕ)) / ((p : ℝ) ^ 2) := by
  obtain ⟨_, hk3, hk4, _, hr3, _, hJ8⟩ := p2_validKR_info hkr
  have hp0 : p ≠ 0 := hp.ne_zero
  letI : NeZero p := ⟨hp0⟩
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let U : ZMod p → ℂ :=
    fun a => Finset.sum Finset.univ (fun u : (ZMod p)ˣ => p2_psi p (a * ((u : ZMod p) ^ k)))
  set Nsol : ℕ := (Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod p =>
      (∀ i, IsUnit (x i)) ∧ p2_polySum k r x = 0)).card
  have hN_units : Nsol = (Finset.univ.filter (fun u : Fin (2 ^ r) → (ZMod p)ˣ =>
      p2_polySum k r (fun i => (u i : ZMod p)) = 0)).card := by
    symm
    refine Finset.card_bij
      (fun (u : Fin (2 ^ r) → (ZMod p)ˣ) _ => fun i => (u i : ZMod p)) ?_ ?_ ?_
    · intro u hu
      obtain ⟨_, hs⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (u i).isUnit, hs⟩
    · intro u₁ _ u₂ _ h
      ext i
      exact congr_fun h i
    · intro x hx
      obtain ⟨_, hu, hs⟩ := Finset.mem_filter.mp hx
      refine ⟨fun i => (hu i).unit, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        convert hs using 2
        ext i
        exact (hu i).unit_spec
      · ext i
        exact (hu i).unit_spec
  have hhalf_cards :
      (Finset.univ.filter (fun i : Fin (2 ^ r) => i.1 < 2 ^ (r - 1))).card = 2 ^ (r - 1) ∧
      (Finset.univ.filter (fun i : Fin (2 ^ r) => ¬ (i.1 < 2 ^ (r - 1)))).card = 2 ^ (r - 1) := by
    rcases r with _ | _ | r'
    · omega
    · omega
    · rcases r' with _ | _ | r''
      · decide
      · decide
      · omega
  have hprod_factor : ∀ a : ZMod p,
      Finset.sum Finset.univ (fun u : Fin (2 ^ r) → (ZMod p)ˣ =>
        p2_psi p (a * p2_polySum k r (fun i => (u i : ZMod p)))) =
      ((‖U a‖ ^ (2 ^ r) : ℝ) : ℂ) := by
    intro a
    let fk : Fin (2 ^ r) → (ZMod p)ˣ → ℂ :=
      fun i v => p2_psi p (a * (if i.1 < 2 ^ (r - 1) then (v : ZMod p) ^ k else -((v : ZMod p) ^ k)))
    have hterm : ∀ u : Fin (2 ^ r) → (ZMod p)ˣ,
        p2_psi p (a * p2_polySum k r (fun i => (u i : ZMod p))) =
        Finset.prod Finset.univ (fun i : Fin (2 ^ r) => fk i (u i)) := by
      intro u
      unfold p2_polySum
      rw [Finset.mul_sum]
      induction (Finset.univ : Finset (Fin (2 ^ r))) using Finset.cons_induction with
      | empty => simp [p2_psi_zero]
      | cons i s hi ih =>
          rw [Finset.sum_cons, Finset.prod_cons, p2_psi_add hp, ih]
    simp_rw [hterm]
    rw [← Fintype.prod_sum fk]
    have hcoord : ∀ i : Fin (2 ^ r),
        Finset.sum Finset.univ (fun u : (ZMod p)ˣ => fk i u) =
        if i.1 < 2 ^ (r - 1) then U a else (starRingEnd ℂ) (U a) := by
      intro i
      dsimp [fk]
      split_ifs with hi
      · rfl
      · dsimp [U]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [mul_neg, p2_psi_neg hp]
        rfl
    simp_rw [hcoord]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (2 ^ r) => i.1 < 2 ^ (r - 1))]
    have hp_pos : Finset.prod (Finset.univ.filter (fun i : Fin (2 ^ r) => i.1 < 2 ^ (r - 1)))
        (fun i => if i.1 < 2 ^ (r - 1) then U a else (starRingEnd ℂ) (U a)) =
        (U a) ^ (2 ^ (r - 1)) := by
      calc Finset.prod (Finset.univ.filter (fun i : Fin (2 ^ r) => i.1 < 2 ^ (r - 1)))
            (fun i => if i.1 < 2 ^ (r - 1) then U a else (starRingEnd ℂ) (U a))
          = Finset.prod (Finset.univ.filter (fun i : Fin (2 ^ r) => i.1 < 2 ^ (r - 1)))
              (fun _ => U a) := Finset.prod_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
        _ = (U a) ^ (2 ^ (r - 1)) := by rw [Finset.prod_const, hhalf_cards.1]
    have hp_neg : Finset.prod (Finset.univ.filter (fun i : Fin (2 ^ r) => ¬ (i.1 < 2 ^ (r - 1))))
        (fun i => if i.1 < 2 ^ (r - 1) then U a else (starRingEnd ℂ) (U a)) =
        ((starRingEnd ℂ) (U a)) ^ (2 ^ (r - 1)) := by
      calc Finset.prod (Finset.univ.filter (fun i : Fin (2 ^ r) => ¬ (i.1 < 2 ^ (r - 1))))
            (fun i => if i.1 < 2 ^ (r - 1) then U a else (starRingEnd ℂ) (U a))
          = Finset.prod (Finset.univ.filter (fun i : Fin (2 ^ r) => ¬ (i.1 < 2 ^ (r - 1))))
              (fun _ => (starRingEnd ℂ) (U a)) :=
            Finset.prod_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
        _ = ((starRingEnd ℂ) (U a)) ^ (2 ^ (r - 1)) := by rw [Finset.prod_const, hhalf_cards.2]
    rw [hp_pos, hp_neg, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rw [← pow_mul]
    have h2r : 2 * 2 ^ (r - 1) = 2 ^ r := by
      rcases r with _ | r'
      · omega
      · simp [pow_succ']
    rw [h2r]
  have hident_C : ((p : ℂ) * (Nsol : ℂ)) =
      ((Finset.sum Finset.univ (fun a : ZMod p => ‖U a‖ ^ (2 ^ r)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [← hprod_factor]
    rw [Finset.sum_comm]
    simp_rw [p2_psi_sum_univ hp]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hN_units]
    ring
  have hident_R : (p : ℝ) * (Nsol : ℝ) =
      Finset.sum Finset.univ (fun a : ZMod p => ‖U a‖ ^ (2 ^ r)) :=
    Complex.ofReal_injective (by simpa using hident_C)
  have hp2 : 2 ≤ p := hp.two_le
  have hpR_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hpR_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp1_cast : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hU0 : ‖U 0‖ = (p : ℝ) - 1 := by
    have h0 : U 0 = (((p - 1 : ℕ) : ℝ) : ℂ) := by
      dsimp [U]
      simp_rw [zero_mul, p2_psi_zero]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
        Nat.totient_prime hp, nsmul_eq_mul, mul_one]
    rw [h0, Complex.norm_real, Real.norm_of_nonneg (by positivity), Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hsplit_sum : Finset.sum Finset.univ (fun a : ZMod p => ‖U a‖ ^ (2 ^ r)) =
      ((p : ℝ) - 1) ^ (2 ^ r) +
      Finset.sum (Finset.univ.erase (0 : ZMod p)) (fun a => ‖U a‖ ^ (2 ^ r)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), hU0]
  unfold rhoUnits
  simp only [hp0, ↓reduceDIte]
  change (Nsol : ℝ) / ((Nat.totient p : ℝ) ^ (2 ^ r)) ≤ _
  rw [hp1_cast]
  have hN_eq : (Nsol : ℝ) / (((p : ℝ) - 1) ^ (2 ^ r)) =
      1 / (p : ℝ) +
      (Finset.sum (Finset.univ.erase (0 : ZMod p)) (fun a => (‖U a‖ / ((p : ℝ) - 1)) ^ (2 ^ r))) / (p : ℝ) := by
    have hdiv_p : (Nsol : ℝ) =
        (((p : ℝ) - 1) ^ (2 ^ r) +
          Finset.sum (Finset.univ.erase (0 : ZMod p)) (fun a => ‖U a‖ ^ (2 ^ r))) / (p : ℝ) := by
      rw [← hsplit_sum, ← hident_R, mul_div_cancel_left₀ _ hpR_pos.ne']
    rw [hdiv_p]
    have hsum_div : (Finset.sum (Finset.univ.erase (0 : ZMod p)) (fun a => ‖U a‖ ^ (2 ^ r))) /
        (((p : ℝ) - 1) ^ (2 ^ r)) =
        Finset.sum (Finset.univ.erase (0 : ZMod p)) (fun a => (‖U a‖ / ((p : ℝ) - 1)) ^ (2 ^ r)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => (div_pow _ _ _).symm)
    have hden_ne : (((p : ℝ) - 1) ^ (2 ^ r)) ≠ 0 := pow_ne_zero _ hp1_pos.ne'
    calc ((((p : ℝ) - 1) ^ (2 ^ r) +
            Finset.sum (Finset.univ.erase (0 : ZMod p)) (fun a => ‖U a‖ ^ (2 ^ r))) / (p : ℝ)) /
          (((p : ℝ) - 1) ^ (2 ^ r))
        = (((p : ℝ) - 1) ^ (2 ^ r) / (((p : ℝ) - 1) ^ (2 ^ r))) / (p : ℝ) +
          ((Finset.sum (Finset.univ.erase (0 : ZMod p)) (fun a => ‖U a‖ ^ (2 ^ r))) /
            (((p : ℝ) - 1) ^ (2 ^ r))) / (p : ℝ) := by
          field_simp [hpR_pos.ne', hden_ne]
      _ = 1 / (p : ℝ) +
          (Finset.sum (Finset.univ.erase (0 : ZMod p))
            (fun a => (‖U a‖ / ((p : ℝ) - 1)) ^ (2 ^ r))) / (p : ℝ) := by
          rw [div_self hden_ne, hsum_div]
  rw [hN_eq]
  suffices hrem :
      (Finset.sum (Finset.univ.erase (0 : ZMod p))
        (fun a => (‖U a‖ / ((p : ℝ) - 1)) ^ (2 ^ r))) / (p : ℝ) ≤
      ((8 : ℝ) ^ (8 : ℕ)) / ((p : ℝ) ^ 2) by linarith
  have hterm_le : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
      (‖U a‖ / ((p : ℝ) - 1)) ^ (2 ^ r) ≤ ((8 : ℝ) ^ (8 : ℕ)) / ((p : ℝ) ^ 2) := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have hUa : ‖U a‖ ≤ (k : ℝ) * Real.sqrt (p : ℝ) := p2_gauss_bound hp (by omega) a ha0
    have hp_half : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hk_le4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
    have hquot : ‖U a‖ / ((p : ℝ) - 1) ≤ 8 / Real.sqrt (p : ℝ) := by
      have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hpR_pos
      calc ‖U a‖ / ((p : ℝ) - 1)
          ≤ ((k : ℝ) * Real.sqrt (p : ℝ)) / ((p : ℝ) / 2) :=
            div_le_div₀ (by positivity) hUa (by positivity) hp_half
        _ ≤ (4 * Real.sqrt (p : ℝ)) / ((p : ℝ) / 2) := by
            gcongr
        _ = 8 / Real.sqrt (p : ℝ) := by
            have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hpR_pos.le
            field_simp [hpR_pos.ne', hsq_pos.ne']
            linarith
    have hpow_le : (‖U a‖ / ((p : ℝ) - 1)) ^ (2 ^ r) ≤ ((8 : ℝ) ^ (2 ^ r)) / ((p : ℝ) ^ (2 ^ (r - 1))) := by
      calc (‖U a‖ / ((p : ℝ) - 1)) ^ (2 ^ r)
          ≤ (8 / Real.sqrt (p : ℝ)) ^ (2 ^ r) :=
            pow_le_pow_left₀ (by positivity) hquot _
        _ = ((8 : ℝ) ^ (2 ^ r)) / ((Real.sqrt (p : ℝ)) ^ (2 ^ r)) := div_pow _ _ _
        _ = ((8 : ℝ) ^ (2 ^ r)) / ((p : ℝ) ^ (2 ^ (r - 1))) := by
            congr 1
            have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
              rcases r with _ | r'
              · omega
              · simp [pow_succ']
            rw [h2r, pow_mul, Real.sq_sqrt hpR_pos.le]
    have h8_le : (8 : ℝ) ^ (2 ^ r) ≤ (8 : ℝ) ^ (8 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) hJ8
    have hp_pow_ge : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (2 ^ (r - 1)) := by
      have h2_le : 2 ≤ 2 ^ (r - 1) := by
        rcases r with _ | _ | r'
        · omega
        · omega
        · have : 1 ≤ 2 ^ r' := Nat.one_le_two_pow
          simp [pow_succ']
          omega
      exact pow_le_pow_right₀ (by linarith) h2_le
    exact hpow_le.trans (div_le_div₀ (by positivity) h8_le (by positivity) hp_pow_ge)
  have herase_card : (Finset.univ.erase (0 : ZMod p)).card ≤ p := by
    calc (Finset.univ.erase (0 : ZMod p)).card
        ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_card (Finset.erase_subset _ _)
      _ = p := ZMod.card p
  calc (Finset.sum (Finset.univ.erase (0 : ZMod p))
          (fun a => (‖U a‖ / ((p : ℝ) - 1)) ^ (2 ^ r))) / (p : ℝ)
      ≤ (Finset.sum (Finset.univ.erase (0 : ZMod p))
          (fun _ => ((8 : ℝ) ^ (8 : ℕ)) / ((p : ℝ) ^ 2))) / (p : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hterm_le) hpR_pos.le
    _ = ((Finset.univ.erase (0 : ZMod p)).card : ℝ) * (((8 : ℝ) ^ (8 : ℕ)) / ((p : ℝ) ^ 2)) / (p : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((p : ℝ) * (((8 : ℝ) ^ (8 : ℕ)) / ((p : ℝ) ^ 2))) / (p : ℝ) := by
        have hcardR : ((Finset.univ.erase (0 : ZMod p)).card : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast herase_card
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcardR (by positivity)) hpR_pos.le
    _ = ((8 : ℝ) ^ (8 : ℕ)) / ((p : ℝ) ^ 2) := mul_div_cancel_left₀ _ hpR_pos.ne'

theorem lemma_4_rho_units_prime :
    ∃ C4 : ℝ, 0 < C4 ∧ ∀ k r p : ℕ, ValidKR k r → Nat.Prime p →
      (r = 1 → rhoUnits k r p ≤ (k : ℝ) / ((p : ℝ) - 1)) ∧
      (2 ≤ r → rhoUnits k r p ≤ 1 / (p : ℝ) + C4 / ((p : ℝ) ^ 2)) := by
  refine ⟨(8 : ℝ) ^ (8 : ℕ), by positivity, fun k r p hkr hp => ⟨?_, ?_⟩⟩
  · intro hr1
    subst hr1
    obtain ⟨_, hk3, _⟩ := p2_validKR_info hkr
    exact p2_rhoUnits_prime_r1 (by omega) hp
  · intro hr2
    exact p2_rhoUnits_prime_ge2 hkr hp hr2

/- Section 4: Prime-power unit root bounds and Lemma 5 -/

private theorem p2_isUnit_zmod_prime_pow_iff {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (x : ZMod (p ^ e)) : IsUnit x ↔ ¬ (p ∣ x.val) := by
  have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  letI : NeZero (p ^ e) := ⟨hpe0⟩
  have hval : (x.val : ZMod (p ^ e)) = x := ZMod.natCast_zmod_val x
  conv_lhs => rw [← hval, ZMod.isUnit_iff_coprime]
  constructor
  · intro h hpv
    have hcp : Nat.Coprime x.val p :=
      h.coprime_dvd_right (dvd_pow_self p (by omega : e ≠ 0))
    have hd1 : p ∣ 1 := by
      rw [← hcp.gcd_eq_one]
      exact Nat.dvd_gcd hpv dvd_rfl
    exact hp.not_dvd_one hd1
  · intro hndvd
    exact ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right e

private theorem p2_int_dvd_of_nat_coprime {m q : ℕ} {d : ℤ}
    (hcop : Nat.Coprime m q) (hdvd : (m : ℤ) ∣ d * (q : ℤ)) : (m : ℤ) ∣ d := by
  have hbez := Nat.gcd_eq_gcd_ab m q
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hid : d = (m : ℤ) * (d * Nat.gcdA m q) + (d * (q : ℤ)) * Nat.gcdB m q := by
    calc d = d * 1 := (mul_one d).symm
      _ = d * ((m : ℤ) * Nat.gcdA m q + (q : ℤ) * Nat.gcdB m q) := by rw [hbez]
      _ = (m : ℤ) * (d * Nat.gcdA m q) + (d * (q : ℤ)) * Nat.gcdB m q := by ring
  rw [hid]
  exact dvd_add (dvd_mul_right (m : ℤ) _) (dvd_mul_of_dvd_left hdvd _)

private theorem p2_unit_roots_one_le_eight {k p : ℕ} (hk : k = 3 ∨ k = 4) (hp : Nat.Prime p) :
    ∀ (e : ℕ) [NeZero (p ^ e)], 1 ≤ e →
      (Finset.univ.filter (fun x : ZMod (p ^ e) => IsUnit x ∧ x ^ k = 1)).card ≤ 8 := by
  rcases hk with rfl | rfl
  · by_cases hp3 : p = 3
    · subst hp3
      intro e _ he
      by_cases he1 : e = 1
      · subst he1
        calc (Finset.univ.filter (fun x : ZMod (3 ^ 1) => IsUnit x ∧ x ^ 3 = 1)).card
            ≤ (Finset.univ : Finset (ZMod 3)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 3 := ZMod.card 3
          _ ≤ 8 := by decide
      · have he2 : 2 ≤ e := by omega
        letI : NeZero (3 ^ e) := ⟨pow_ne_zero e (by decide)⟩
        let img := (Finset.range 3).image (fun j : ℕ => (((3 ^ (e - 1) * j + 1 : ℕ) : ZMod (3 ^ e))))
        have hsub : Finset.univ.filter (fun x : ZMod (3 ^ e) => IsUnit x ∧ x ^ 3 = 1) ⊆ img := by
          intro x hx
          obtain ⟨_, hux, hx3⟩ := Finset.mem_filter.mp hx
          set b := x.val
          have hb_lt : b < 3 ^ e := ZMod.val_lt x
          have h3_ndvd : ¬ (3 ∣ b) := (p2_isUnit_zmod_prime_pow_iff Nat.prime_three he x).mp hux
          have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => h3_ndvd (by rw [h0]; exact dvd_zero 3))
          have hb3_ge1 : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b hb_pos
          have hdvd_pe : 3 ^ e ∣ b ^ 3 - 1 := by
            rw [← ZMod.natCast_eq_zero_iff]
            rw [Nat.cast_sub hb3_ge1, Nat.cast_pow, Nat.cast_one, ZMod.natCast_zmod_val, hx3, sub_self]
          have hb_mod3 : Nat.mod b 3 = 1 := by
            let f3 : ZMod (3 ^ e) →+* ZMod 3 :=
              ZMod.castHom (dvd_pow_self 3 (by omega : e ≠ 0)) (ZMod 3)
            have hz3 : (f3 x) ^ 3 = 1 := by
              rw [← map_pow f3, hx3, map_one]
            have hz1 : f3 x = 1 := by
              have hdec : ∀ w : ZMod 3, w ^ 3 = 1 → w = 1 := by decide
              exact hdec (f3 x) hz3
            have hzb : f3 x = ((b : ℕ) : ZMod 3) := by
              dsimp [b]
              rw [← map_natCast f3, ZMod.natCast_zmod_val]
            rw [hzb] at hz1
            have hval := congr_arg ZMod.val hz1
            rw [ZMod.val_natCast] at hval
            exact hval
          set v := b / 3
          have hb_eq : b = 3 * v + 1 := by
            have := p2_div_add_mod b 3
            omega
          have hfact : b ^ 3 - 1 = 3 * (3 * v) * (1 + 3 * v + 3 * v ^ 2) := by
            have hpoly : (3 * v + 1) ^ 3 = 3 * (3 * v) * (1 + 3 * v + 3 * v ^ 2) + 1 := by ring
            rw [hb_eq, hpoly, Nat.add_sub_cancel]
          have hpe_split : 3 ^ e = 3 * 3 ^ (e - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
          rw [hfact, hpe_split, mul_assoc] at hdvd_pe
          have hdvd_e1 : 3 ^ (e - 1) ∣ (3 * v) * (1 + 3 * v + 3 * v ^ 2) :=
            (mul_dvd_mul_iff_left (by decide : (3 : ℕ) ≠ 0)).mp hdvd_pe
          have hcop3 : Nat.Coprime (3 ^ (e - 1)) (1 + 3 * v + 3 * v ^ 2) :=
            ((Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).pow_left (e - 1))
          have hdvd_bm1 : 3 ^ (e - 1) ∣ 3 * v := hcop3.dvd_of_dvd_mul_right hdvd_e1
          obtain ⟨j, hj⟩ := hdvd_bm1
          have hj_lt : j < 3 := by
            by_contra hge
            push_neg at hge
            have : 3 ^ e ≤ 3 * v := by
              calc 3 ^ e = 3 ^ (e - 1) * 3 := by rw [hpe_split, mul_comm]
                _ ≤ 3 ^ (e - 1) * j := Nat.mul_le_mul_left _ hge
                _ = 3 * v := hj.symm
            omega
          rw [Finset.mem_image]
          refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
          rw [← hj, ← hb_eq, ZMod.natCast_zmod_val]
        calc (Finset.univ.filter (fun x : ZMod (3 ^ e) => IsUnit x ∧ x ^ 3 = 1)).card
            ≤ img.card := Finset.card_le_card hsub
          _ ≤ (Finset.range 3).card := Finset.card_image_le
          _ ≤ 8 := by decide
    · intro e hnez he
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
      clear he
      revert hnez
      induction m with
      | zero =>
          rw [Nat.add_zero, pow_one]
          intro hnez0
          exact ((Finset.card_le_card (show Finset.univ.filter (fun x : ZMod p => IsUnit x ∧ x ^ 3 = 1) ⊆
              Finset.univ.filter (fun x : ZMod p => x ^ 3 = 1) from
              fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩)).trans
              (p2_card_kth_roots_field hp (by decide) 1)).trans (by decide : 3 ≤ 8)
      | succ m ih =>
          intro hnez1
          set e' := 1 + m
          letI : NeZero (p ^ e') := ⟨pow_ne_zero _ hp.ne_zero⟩
          have ih' : (Finset.univ.filter (fun y : ZMod (p ^ e') => IsUnit y ∧ y ^ 3 = 1)).card ≤ 8 :=
            @ih ⟨pow_ne_zero _ hp.ne_zero⟩
          have he' : 1 ≤ e' := by omega
          let proj : ZMod (p ^ (e' + 1)) →+* ZMod (p ^ e') := ZMod.castHom (pow_dvd_pow p (Nat.le_succ e')) (ZMod (p ^ e'))
          let S1 := Finset.univ.filter (fun x : ZMod (p ^ (e' + 1)) => IsUnit x ∧ x ^ 3 = 1)
          let S0 := Finset.univ.filter (fun y : ZMod (p ^ e') => IsUnit y ∧ y ^ 3 = 1)
          have hmaps : Set.MapsTo proj (S1 : Set (ZMod (p ^ (e' + 1)))) (S0 : Set (ZMod (p ^ e'))) := by
            intro x hx
            rw [Finset.mem_coe] at hx ⊢
            obtain ⟨_, hux, hx3⟩ := Finset.mem_filter.mp hx
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hux.map proj.toMonoidHom, by rw [← map_pow, hx3, map_one]⟩
          have hinj : Set.InjOn proj (S1 : Set (ZMod (p ^ (e' + 1)))) := by
            intro x₁ hx₁ x₂ hx₂ heq
            rw [Finset.mem_coe] at hx₁ hx₂
            obtain ⟨_, hux₁, hx₁3⟩ := Finset.mem_filter.mp hx₁
            obtain ⟨_, _, hx₂3⟩ := Finset.mem_filter.mp hx₂
            set a : ℤ := (x₁.val : ℤ)
            set b : ℤ := (x₂.val : ℤ)
            have hproj_eq : ((b - a : ℤ) : ZMod (p ^ e')) = 0 := by
              dsimp [a, b]
              push_cast
              have h1 : ((x₁.val : ℕ) : ZMod (p ^ e')) = proj x₁ := by
                rw [← map_natCast proj, ZMod.natCast_zmod_val]
              have h2 : ((x₂.val : ℕ) : ZMod (p ^ e')) = proj x₂ := by
                rw [← map_natCast proj, ZMod.natCast_zmod_val]
              rw [h1, h2, heq, sub_self]
            have hdvd_e : ((p ^ e' : ℕ) : ℤ) ∣ b - a :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd (b - a) (p ^ e')).mp hproj_eq
            have hdvd_p_ba : (p : ℤ) ∣ b - a :=
              dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : e' ≠ 0)) hdvd_e
            have hdvd_cube : ((p ^ (e' + 1) : ℕ) : ℤ) ∣ b ^ 3 - a ^ 3 := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              dsimp [a, b]
              push_cast
              rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hx₁3, hx₂3, sub_self]
            have hfact : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) := by ring
            rw [hfact] at hdvd_cube
            have hp_ndvd_quad : ¬ ((p : ℤ) ∣ (b ^ 2 + b * a + a ^ 2)) := by
              intro hdiv
              have hdiff_q : (b ^ 2 + b * a + a ^ 2) - 3 * a ^ 2 = (b - a) * (b + 2 * a) := by ring
              have hd_diff : (p : ℤ) ∣ (b ^ 2 + b * a + a ^ 2) - 3 * a ^ 2 := by
                rw [hdiff_q]; exact dvd_mul_of_dvd_left hdvd_p_ba _
              have hd_3a2 : (p : ℤ) ∣ 3 * a ^ 2 := by
                have := dvd_sub hdiv hd_diff
                simpa using this
              have hd_nat : p ∣ 3 * x₁.val ^ 2 := by
                have : ((p : ℤ)) ∣ (((3 * x₁.val ^ 2 : ℕ) : ℤ)) := by
                  dsimp [a] at hd_3a2
                  push_cast
                  exact hd_3a2
                exact Int.ofNat_dvd.mp this
              rcases hp.prime.dvd_mul.mp hd_nat with hp_dvd3 | hp_dvda2
              · rcases (Nat.dvd_prime Nat.prime_three).mp hp_dvd3 with h1 | h3
                · exact hp.ne_one h1
                · exact hp3 h3
              · have hp_dvda : p ∣ x₁.val := hp.prime.dvd_of_dvd_pow hp_dvda2
                exact ((p2_isUnit_zmod_prime_pow_iff hp (by omega) x₁).mp hux₁) hp_dvda
            set Qnat : ℕ := x₂.val ^ 2 + x₂.val * x₁.val + x₁.val ^ 2
            have hQcast : (Qnat : ℤ) = b ^ 2 + b * a + a ^ 2 := by
              simp [Qnat, a, b]
            have hcop_quad : Nat.Coprime (p ^ (e' + 1)) Qnat := by
              refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left (e' + 1)
              intro hd_nat
              exact hp_ndvd_quad (by rw [← hQcast]; exact_mod_cast hd_nat)
            have hdvd_e1 : ((p ^ (e' + 1) : ℕ) : ℤ) ∣ b - a :=
              p2_int_dvd_of_nat_coprime hcop_quad (by rwa [hQcast])
            have hzero_e1 : ((b - a : ℤ) : ZMod (p ^ (e' + 1))) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_e1
            dsimp [a, b] at hzero_e1
            push_cast at hzero_e1
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hzero_e1
            exact (sub_eq_zero.mp hzero_e1).symm
          exact (Finset.card_le_card_of_injOn proj hmaps hinj).trans ih'
  · by_cases hp2 : p = 2
    · subst hp2
      intro e _ he
      by_cases he3 : e ≤ 3
      · calc (Finset.univ.filter (fun x : ZMod (2 ^ e) => IsUnit x ∧ x ^ 4 = 1)).card
            ≤ (Finset.univ : Finset (ZMod (2 ^ e))).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ e := ZMod.card (2 ^ e)
          _ ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) he3
          _ = 8 := by decide
      · have he4 : 4 ≤ e := by omega
        letI : NeZero (2 ^ e) := ⟨pow_ne_zero e (by decide)⟩
        set M := 2 ^ (e - 3)
        have hM_pos : 1 ≤ M := Nat.one_le_two_pow
        let img0 := (Finset.range 4).image (fun j : ℕ => (((2 * (M * j) + 1 : ℕ) : ZMod (2 ^ e))))
        let img1 := (Finset.range 4).image (fun j : ℕ => (((2 * (M * (j + 1) - 1) + 1 : ℕ) : ZMod (2 ^ e))))
        have hsub : Finset.univ.filter (fun x : ZMod (2 ^ e) => IsUnit x ∧ x ^ 4 = 1) ⊆ img0 ∪ img1 := by
          intro x hx
          obtain ⟨_, hux, hx4⟩ := Finset.mem_filter.mp hx
          set b := x.val
          have hb_lt : b < 2 ^ e := ZMod.val_lt x
          have h2_ndvd : ¬ (2 ∣ b) := (p2_isUnit_zmod_prime_pow_iff Nat.prime_two he x).mp hux
          have hb_mod2 : Nat.mod b 2 = 1 := by
            have hlt2 : Nat.mod b 2 < 2 := Nat.mod_lt b (by decide : 0 < 2)
            have hne0 : Nat.mod b 2 ≠ 0 := fun h0 => h2_ndvd (Nat.dvd_of_mod_eq_zero h0)
            omega
          set v := b / 2
          have hb_eq : b = 2 * v + 1 := by
            have := p2_div_add_mod b 2
            omega
          have hv_lt : v < 4 * M := by
            have h2e : 2 ^ e = 2 * (4 * M) := by
              dsimp [M]
              have : e = (e - 3) + 3 := by omega
              conv_lhs => rw [this, pow_add]
              ring
            omega
          have hb4_ge1 : 1 ≤ b ^ 4 := Nat.one_le_pow 4 b (by omega)
          have hdvd_pe : 2 ^ e ∣ b ^ 4 - 1 := by
            rw [← ZMod.natCast_eq_zero_iff]
            rw [Nat.cast_sub hb4_ge1, Nat.cast_pow, Nat.cast_one, ZMod.natCast_zmod_val, hx4, sub_self]
          have hfact : b ^ 4 - 1 = 8 * (v * (v + 1)) * (2 * v ^ 2 + 2 * v + 1) := by
            have hpoly : (2 * v + 1) ^ 4 = 8 * (v * (v + 1)) * (2 * v ^ 2 + 2 * v + 1) + 1 := by ring
            rw [hb_eq, hpoly, Nat.add_sub_cancel]
          have hpe_split : 2 ^ e = 8 * M := by
            dsimp [M]
            have : e = (e - 3) + 3 := by omega
            conv_lhs => rw [this, pow_add]
            ring
          rw [hfact, hpe_split, mul_assoc] at hdvd_pe
          have hdvd_M : M ∣ (v * (v + 1)) * (2 * v ^ 2 + 2 * v + 1) :=
            (mul_dvd_mul_iff_left (by decide : (8 : ℕ) ≠ 0)).mp hdvd_pe
          have hcop_odd : Nat.Coprime M (2 * v ^ 2 + 2 * v + 1) :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left (e - 3)
          have hdvd_vv1 : M ∣ v * (v + 1) := hcop_odd.dvd_of_dvd_mul_right hdvd_M
          rw [Finset.mem_union]
          by_cases hv_even : 2 ∣ v
          · left
            obtain ⟨w, hw⟩ := hv_even
            have hcop_v1 : Nat.Coprime M (v + 1) :=
              (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left (e - 3)
            have hdvd_v : M ∣ v := hcop_v1.dvd_of_dvd_mul_right hdvd_vv1
            obtain ⟨j, hj⟩ := hdvd_v
            have hj_lt : j < 4 := by
              by_contra hge
              push_neg at hge
              have : 4 * M ≤ v := by
                calc 4 * M = M * 4 := mul_comm _ _
                  _ ≤ M * j := Nat.mul_le_mul_left M hge
                  _ = v := hj.symm
              omega
            rw [Finset.mem_image]
            refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
            rw [← hj, ← hb_eq, ZMod.natCast_zmod_val]
          · right
            have hcop_v : Nat.Coprime M v :=
              (Nat.prime_two.coprime_iff_not_dvd.mpr hv_even).pow_left (e - 3)
            have hdvd_v1 : M ∣ v + 1 := hcop_v.dvd_of_dvd_mul_left hdvd_vv1
            obtain ⟨k0, hk0⟩ := hdvd_v1
            have hk0_pos : 1 ≤ k0 := by
              rcases k0 with _ | k'
              · rw [mul_zero] at hk0; omega
              · omega
            set j := k0 - 1
            have hk0_eq : k0 = j + 1 := by omega
            have hj_lt : j < 4 := by
              by_contra hge
              push_neg at hge
              have : 4 * M + 1 ≤ v + 1 := by
                have : 5 * M ≤ M * (j + 1) := by nlinarith
                rw [← hk0_eq, ← hk0] at this
                nlinarith
              omega
            rw [Finset.mem_image]
            refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
            have hv_eq : M * (j + 1) - 1 = v := by
              rw [← hk0_eq, ← hk0]
              omega
            rw [hv_eq, ← hb_eq, ZMod.natCast_zmod_val]
        calc (Finset.univ.filter (fun x : ZMod (2 ^ e) => IsUnit x ∧ x ^ 4 = 1)).card
            ≤ (img0 ∪ img1).card := Finset.card_le_card hsub
          _ ≤ img0.card + img1.card := Finset.card_union_le _ _
          _ ≤ (Finset.range 4).card + (Finset.range 4).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 8 := by decide
    · intro e hnez he
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
      clear he
      revert hnez
      induction m with
      | zero =>
          rw [Nat.add_zero, pow_one]
          intro hnez0
          exact ((Finset.card_le_card (show Finset.univ.filter (fun x : ZMod p => IsUnit x ∧ x ^ 4 = 1) ⊆
              Finset.univ.filter (fun x : ZMod p => x ^ 4 = 1) from
              fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩)).trans
              (p2_card_kth_roots_field hp (by decide) 1)).trans (by decide : 4 ≤ 8)
      | succ m ih =>
          intro hnez1
          set e' := 1 + m
          letI : NeZero (p ^ e') := ⟨pow_ne_zero _ hp.ne_zero⟩
          have ih' : (Finset.univ.filter (fun y : ZMod (p ^ e') => IsUnit y ∧ y ^ 4 = 1)).card ≤ 8 :=
            @ih ⟨pow_ne_zero _ hp.ne_zero⟩
          let proj : ZMod (p ^ (e' + 1)) →+* ZMod (p ^ e') :=
            ZMod.castHom (pow_dvd_pow p (Nat.le_succ e')) (ZMod (p ^ e'))
          let S1 := Finset.univ.filter (fun x : ZMod (p ^ (e' + 1)) => IsUnit x ∧ x ^ 4 = 1)
          let S0 := Finset.univ.filter (fun y : ZMod (p ^ e') => IsUnit y ∧ y ^ 4 = 1)
          have hmaps : Set.MapsTo proj (S1 : Set (ZMod (p ^ (e' + 1)))) (S0 : Set (ZMod (p ^ e'))) := by
            intro x hx
            rw [Finset.mem_coe] at hx ⊢
            obtain ⟨_, hux, hx4⟩ := Finset.mem_filter.mp hx
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hux.map proj.toMonoidHom, by rw [← map_pow, hx4, map_one]⟩
          have hinj : Set.InjOn proj (S1 : Set (ZMod (p ^ (e' + 1)))) := by
            intro x₁ hx₁ x₂ hx₂ heq
            rw [Finset.mem_coe] at hx₁ hx₂
            obtain ⟨_, hux₁, hx₁4⟩ := Finset.mem_filter.mp hx₁
            obtain ⟨_, _, hx₂4⟩ := Finset.mem_filter.mp hx₂
            set a : ℤ := (x₁.val : ℤ)
            set b : ℤ := (x₂.val : ℤ)
            have hproj_eq : ((b - a : ℤ) : ZMod (p ^ e')) = 0 := by
              dsimp [a, b]
              push_cast
              have h1 : ((x₁.val : ℕ) : ZMod (p ^ e')) = proj x₁ := by
                rw [← map_natCast proj, ZMod.natCast_zmod_val]
              have h2 : ((x₂.val : ℕ) : ZMod (p ^ e')) = proj x₂ := by
                rw [← map_natCast proj, ZMod.natCast_zmod_val]
              rw [h1, h2, heq, sub_self]
            have hdvd_e : ((p ^ e' : ℕ) : ℤ) ∣ b - a :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd (b - a) (p ^ e')).mp hproj_eq
            have hdvd_p_ba : (p : ℤ) ∣ b - a :=
              dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : e' ≠ 0)) hdvd_e
            have hdvd_pow4 : ((p ^ (e' + 1) : ℕ) : ℤ) ∣ b ^ 4 - a ^ 4 := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              dsimp [a, b]
              push_cast
              rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hx₁4, hx₂4, sub_self]
            have hfact : b ^ 4 - a ^ 4 = (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by ring
            rw [hfact] at hdvd_pow4
            have hp_ndvd_cub : ¬ ((p : ℤ) ∣ (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3)) := by
              intro hdiv
              have hdiff_c : (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) - 4 * a ^ 3 =
                  (b - a) * (b ^ 2 + 2 * b * a + 3 * a ^ 2) := by ring
              have hd_diff : (p : ℤ) ∣ (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) - 4 * a ^ 3 := by
                rw [hdiff_c]; exact dvd_mul_of_dvd_left hdvd_p_ba _
              have hd_4a3 : (p : ℤ) ∣ 4 * a ^ 3 := by
                have := dvd_sub hdiv hd_diff
                simpa using this
              have hd_nat : p ∣ (2 ^ 2) * x₁.val ^ 3 := by
                have : ((p : ℤ)) ∣ (((4 * x₁.val ^ 3 : ℕ) : ℤ)) := by
                  dsimp [a] at hd_4a3
                  push_cast
                  exact hd_4a3
                simpa using Int.ofNat_dvd.mp this
              rcases hp.prime.dvd_mul.mp hd_nat with hp_dvd4 | hp_dvda3
              · have hp_dvd2 : p ∣ 2 := hp.prime.dvd_of_dvd_pow hp_dvd4
                rcases (Nat.dvd_prime Nat.prime_two).mp hp_dvd2 with h1 | h2
                · exact hp.ne_one h1
                · exact hp2 h2
              · have hp_dvda : p ∣ x₁.val := hp.prime.dvd_of_dvd_pow hp_dvda3
                exact ((p2_isUnit_zmod_prime_pow_iff hp (by omega) x₁).mp hux₁) hp_dvda
            set Qnat : ℕ := x₂.val ^ 3 + x₂.val ^ 2 * x₁.val + x₂.val * x₁.val ^ 2 + x₁.val ^ 3
            have hQcast : (Qnat : ℤ) = b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 := by
              simp [Qnat, a, b]
            have hcop_cub : Nat.Coprime (p ^ (e' + 1)) Qnat := by
              refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left (e' + 1)
              intro hd_nat
              exact hp_ndvd_cub (by rw [← hQcast]; exact_mod_cast hd_nat)
            have hdvd_e1 : ((p ^ (e' + 1) : ℕ) : ℤ) ∣ b - a :=
              p2_int_dvd_of_nat_coprime hcop_cub (by rwa [hQcast])
            have hzero_e1 : ((b - a : ℤ) : ZMod (p ^ (e' + 1))) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_e1
            dsimp [a, b] at hzero_e1
            push_cast at hzero_e1
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hzero_e1
            exact (sub_eq_zero.mp hzero_e1).symm
          exact (Finset.card_le_card_of_injOn proj hmaps hinj).trans ih'

private theorem p2_card_unit_kth_roots_le_eight {k p e : ℕ} [NeZero (p ^ e)]
    (hk : k = 3 ∨ k = 4) (hp : Nat.Prime p) (he : 1 ≤ e) (c : ZMod (p ^ e)) :
    (Finset.univ.filter (fun x : ZMod (p ^ e) => IsUnit x ∧ x ^ k = c)).card ≤ 8 := by
  set S := Finset.univ.filter (fun x : ZMod (p ^ e) => IsUnit x ∧ x ^ k = c)
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨_, hux₀, hx₀k⟩ := Finset.mem_filter.mp hx₀
    let u₀ : (ZMod (p ^ e))ˣ := hux₀.unit
    have hu₀_val : (u₀ : ZMod (p ^ e)) = x₀ := hux₀.unit_spec
    let S1 := Finset.univ.filter (fun y : ZMod (p ^ e) => IsUnit y ∧ y ^ k = 1)
    have hbij : S.card ≤ S1.card := by
      refine Finset.card_le_card_of_injOn (fun x => x * (↑(u₀⁻¹) : ZMod (p ^ e))) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe] at hx ⊢
        obtain ⟨_, hux, hxk⟩ := Finset.mem_filter.mp hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hux.mul (u₀⁻¹).isUnit, ?_⟩
        rw [mul_pow, hxk, ← hx₀k, ← hu₀_val, ← p2_units_val_pow, ← p2_units_val_pow,
          ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
      · intro x₁ _ x₂ _ h
        have hmul := congr_arg (· * (u₀ : ZMod (p ^ e))) h
        dsimp at hmul
        rw [mul_assoc, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          mul_one, mul_one] at hmul
        exact hmul
    exact hbij.trans (p2_unit_roots_one_le_eight hk hp e he)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    decide

private theorem p2_rhoFull_prime_pow_step {k r p e : ℕ}
    (hkr : ValidKR k r) (hp : Nat.Prime p) (he : 1 ≤ e) :
    (e ≤ k → rhoFull k r (p ^ e) ≤
      8 * ((2 ^ r : ℕ) : ℝ) * ((p : ℝ) ^ (-(e : ℝ))) + ((p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ)))) ∧
    (k < e → rhoFull k r (p ^ e) ≤
      8 * ((2 ^ r : ℕ) : ℝ) * ((p : ℝ) ^ (-(e : ℝ))) +
      ((p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ))) * rhoFull k r (p ^ (e - k))) := by
  obtain ⟨hk34, hk3, _, hr1, _, hJ2, _⟩ := p2_validKR_info hkr
  have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  letI : NeZero (p ^ e) := ⟨hpe0⟩
  set AllSol := Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod (p ^ e) => p2_polySum k r x = 0)
  set Sunit := AllSol.filter (fun x => ∃ i : Fin (2 ^ r), IsUnit (x i))
  set Smult := AllSol.filter (fun x => ∀ i : Fin (2 ^ r), p ∣ (x i).val)
  have hcover : AllSol ⊆ Sunit ∪ Smult := by
    intro x hx
    rw [Finset.mem_union]
    by_cases hu : ∃ i : Fin (2 ^ r), IsUnit (x i)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hu⟩)
    · push_neg at hu
      refine Or.inr (Finset.mem_filter.mpr ⟨hx, fun i => ?_⟩)
      have := (p2_isUnit_zmod_prime_pow_iff hp he (x i)).not.mp (hu i)
      push_neg at this
      exact this
  have hSunit_card : Sunit.card ≤ 2 ^ r * (8 * (p ^ e) ^ (2 ^ r - 1)) := by
    have hbi : Sunit ⊆ Finset.univ.biUnion (fun i₀ : Fin (2 ^ r) =>
        Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod (p ^ e) =>
          IsUnit (x i₀) ∧ p2_polySum k r x = 0)) := by
      intro x hx
      obtain ⟨hxA, i₀, hi₀⟩ := Finset.mem_filter.mp hx
      have hsum0 := (Finset.mem_filter.mp hxA).2
      rw [Finset.mem_biUnion]
      exact ⟨i₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀, hsum0⟩⟩
    have hi_card : ∀ i₀ : Fin (2 ^ r),
        (Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod (p ^ e) =>
          IsUnit (x i₀) ∧ p2_polySum k r x = 0)).card ≤ 8 * (p ^ e) ^ (2 ^ r - 1) := by
      intro i₀
      have htrue_card : (Finset.univ.filter (fun _ : ZMod (p ^ e) => True)).card = p ^ e := by
        simp [ZMod.card]
      have hcard0 := p2_card_fun_fiber_le i₀ (fun _ : ZMod (p ^ e) => True)
        (fun x : Fin (2 ^ r) → ZMod (p ^ e) => IsUnit (x i₀) ∧ p2_polySum k r x = 0)
        8 (fun _ _ _ _ => trivial) (fun y => by
          let rest : ZMod (p ^ e) := Finset.sum (Finset.univ.erase i₀) (fun i =>
            if h : i = i₀ then 0 else
              if i.1 < 2 ^ (r - 1) then ((y ⟨i, h⟩).1) ^ k else -(((y ⟨i, h⟩).1) ^ k))
          let target : ZMod (p ^ e) := if i₀.1 < 2 ^ (r - 1) then -rest else rest
          have hsub_f : Finset.univ.filter (fun a₀ : ZMod (p ^ e) =>
              IsUnit ((fun i => if h : i = i₀ then a₀ else (y ⟨i, h⟩).1) i₀) ∧
              p2_polySum k r (fun i => if h : i = i₀ then a₀ else (y ⟨i, h⟩).1) = 0) ⊆
              Finset.univ.filter (fun a₀ : ZMod (p ^ e) => IsUnit a₀ ∧ a₀ ^ k = target) := by
            intro a₀ ha₀
            obtain ⟨_, hua, hsum⟩ := Finset.mem_filter.mp ha₀
            simp only [↓reduceDIte] at hua
            rw [p2_polySum_split_at k r i₀] at hsum
            have hrest_eq : Finset.sum (Finset.univ.erase i₀) (fun i =>
                if i.1 < 2 ^ (r - 1) then
                  (if h : i = i₀ then a₀ else (y ⟨i, h⟩).1) ^ k
                else -((if h : i = i₀ then a₀ else (y ⟨i, h⟩).1) ^ k)) = rest := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              simp [Finset.ne_of_mem_erase hi]
            simp only [↓reduceDIte, hrest_eq] at hsum
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, hua, ?_⟩
            dsimp [target]
            split_ifs at hsum ⊢
            · exact eq_neg_of_add_eq_zero_left hsum
            · linear_combination -hsum
          exact (Finset.card_le_card hsub_f).trans (p2_card_unit_kth_roots_le_eight hk34 hp he target))
      rw [htrue_card, Fintype.card_fin] at hcard0
      exact hcard0
    calc Sunit.card
        ≤ (Finset.univ.biUnion (fun i₀ : Fin (2 ^ r) =>
            Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod (p ^ e) =>
              IsUnit (x i₀) ∧ p2_polySum k r x = 0))).card := Finset.card_le_card hbi
      _ ≤ Finset.sum Finset.univ (fun i₀ : Fin (2 ^ r) =>
            (Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod (p ^ e) =>
              IsUnit (x i₀) ∧ p2_polySum k r x = 0)).card) := Finset.card_biUnion_le
      _ ≤ Finset.sum (Finset.univ : Finset (Fin (2 ^ r))) (fun _ => 8 * (p ^ e) ^ (2 ^ r - 1)) :=
          Finset.sum_le_sum (fun i₀ _ => hi_card i₀)
      _ = 2 ^ r * (8 * (p ^ e) ^ (2 ^ r - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpe_pow_J : ((p ^ e : ℕ) : ℝ) ^ (2 ^ r) =
      ((p : ℝ) ^ e) * (((p ^ e : ℕ) : ℝ) ^ (2 ^ r - 1)) := by
    have hJ_eq : 2 ^ r = (2 ^ r - 1) + 1 := by omega
    conv_lhs => rw [hJ_eq, pow_succ']
    push_cast
    rfl
  have hSunit_div : (Sunit.card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r)) ≤
      8 * ((2 ^ r : ℕ) : ℝ) * ((p : ℝ) ^ (-(e : ℝ))) := by
    have hcardR : (Sunit.card : ℝ) ≤
        8 * ((2 ^ r : ℕ) : ℝ) * (((p ^ e : ℕ) : ℝ) ^ (2 ^ r - 1)) := by
      calc (Sunit.card : ℝ)
          ≤ ((2 ^ r * (8 * (p ^ e) ^ (2 ^ r - 1)) : ℕ) : ℝ) := by exact_mod_cast hSunit_card
        _ = 8 * ((2 ^ r : ℕ) : ℝ) * (((p ^ e : ℕ) : ℝ) ^ (2 ^ r - 1)) := by push_cast; ring
    calc (Sunit.card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r))
        ≤ (8 * ((2 ^ r : ℕ) : ℝ) * (((p ^ e : ℕ) : ℝ) ^ (2 ^ r - 1))) /
            (((p : ℝ) ^ e) * (((p ^ e : ℕ) : ℝ) ^ (2 ^ r - 1))) := by
          rw [hpe_pow_J]
          exact div_le_div_of_nonneg_right hcardR (by positivity)
      _ = 8 * ((2 ^ r : ℕ) : ℝ) / ((p : ℝ) ^ e) := by
          have hne : (((p ^ e : ℕ) : ℝ) ^ (2 ^ r - 1)) ≠ 0 := by positivity
          field_simp [hne, (pow_ne_zero e hp_pos.ne')]
      _ = 8 * ((2 ^ r : ℕ) : ℝ) * ((p : ℝ) ^ (-(e : ℝ))) := by
          rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast, div_eq_mul_inv]
  have hall_le : (AllSol.card : ℝ) ≤ (Sunit.card : ℝ) + (Smult.card : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hcover).trans (Finset.card_union_le _ _))
  constructor
  · intro hek
    have hSmult_le : Smult.card ≤ (p ^ (e - 1)) ^ (2 ^ r) := by
      let Quot := Fin (2 ^ r) → Fin (p ^ (e - 1))
      have hp_pe1 : p * p ^ (e - 1) = p ^ e := by
        conv_rhs => rw [← Nat.sub_add_cancel he, pow_succ']
      have hpe1_pos : 0 < p ^ (e - 1) := pow_pos hp.pos _
      have hinj : Smult.card ≤ Fintype.card Quot := by
        rw [← Finset.card_univ]
        refine Finset.card_le_card_of_injOn
          (fun x (i : Fin (2 ^ r)) => ⟨(x i).val / p, by
            have hlt : (x i).val < p * p ^ (e - 1) := by rw [hp_pe1]; exact ZMod.val_lt (x i)
            exact Nat.div_lt_of_lt_mul hlt⟩)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
        intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_coe] at hx₁ hx₂
        obtain ⟨_, hm1⟩ := Finset.mem_filter.mp hx₁
        obtain ⟨_, hm2⟩ := Finset.mem_filter.mp hx₂
        ext i
        have hq := Fin.mk.inj (congr_fun heq i)
        have hv : (x₁ i).val = (x₂ i).val := by
          rw [← Nat.mul_div_cancel' (hm1 i), ← Nat.mul_div_cancel' (hm2 i), hq]
        rw [← ZMod.natCast_zmod_val (x₁ i), ← ZMod.natCast_zmod_val (x₂ i), hv]
      simpa [Quot, Fintype.card_fun, Fintype.card_fin] using hinj
    unfold rhoFull
    simp only [hpe0, ↓reduceDIte]
    change (AllSol.card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r)) ≤ _
    have hSmult_div : (Smult.card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r)) ≤
        (p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ)) := by
      have hcR : (Smult.card : ℝ) ≤ (((p ^ (e - 1) : ℕ) : ℝ) ^ (2 ^ r)) := by
        exact_mod_cast hSmult_le
      have hpe_splitR : ((p ^ e : ℕ) : ℝ) = (p : ℝ) * ((p ^ (e - 1) : ℕ) : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
        push_cast; rfl
      calc (Smult.card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r))
          ≤ (((p ^ (e - 1) : ℕ) : ℝ) ^ (2 ^ r)) /
              (((p : ℝ) ^ (2 ^ r)) * (((p ^ (e - 1) : ℕ) : ℝ) ^ (2 ^ r))) := by
            rw [hpe_splitR, mul_pow]
            exact div_le_div_of_nonneg_right hcR (by positivity)
        _ = 1 / ((p : ℝ) ^ (2 ^ r)) := by
            have hne : (((p ^ (e - 1) : ℕ) : ℝ) ^ (2 ^ r)) ≠ 0 :=
              pow_ne_zero _ (by exact_mod_cast (pow_ne_zero (e - 1) hp.ne_zero))
            field_simp [hne, (pow_ne_zero (2 ^ r) hp_pos.ne')]
        _ = (p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ)) := by
            rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast, one_div]
    calc (AllSol.card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r))
        ≤ ((Sunit.card : ℝ) + (Smult.card : ℝ)) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r)) :=
          div_le_div_of_nonneg_right hall_le (by positivity)
      _ = (Sunit.card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r)) +
          (Smult.card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r)) := add_div _ _ _
      _ ≤ 8 * ((2 ^ r : ℕ) : ℝ) * ((p : ℝ) ^ (-(e : ℝ))) +
          ((p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ))) := by linarith
  · intro hke
    have hek_pos : 1 ≤ e - k := by omega
    have hpek0 : p ^ (e - k) ≠ 0 := pow_ne_zero _ hp.ne_zero
    letI : NeZero (p ^ (e - k)) := ⟨hpek0⟩
    set LowSol := Finset.univ.filter (fun z : Fin (2 ^ r) → ZMod (p ^ (e - k)) => p2_polySum k r z = 0)
    let LiftQ := Fin (2 ^ r) → Fin (p ^ (k - 1))
    have hpe1_eq : p ^ (e - k) * p ^ (k - 1) = p ^ (e - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hp_pe1 : p * p ^ (e - 1) = p ^ e := by
      conv_rhs => rw [← Nat.sub_add_cancel he, pow_succ']
    have hSmult_le : Smult.card ≤ LowSol.card * ((p ^ (k - 1)) ^ (2 ^ r)) := by
      have hcard_prod : (LowSol ×ˢ (Finset.univ : Finset LiftQ)).card =
          LowSol.card * ((p ^ (k - 1)) ^ (2 ^ r)) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [← hcard_prod]
      let phi : (Fin (2 ^ r) → ZMod (p ^ e)) →
          (Fin (2 ^ r) → ZMod (p ^ (e - k))) × LiftQ :=
        fun x =>
          (fun i => (((x i).val / p : ℕ) : ZMod (p ^ (e - k))),
           fun i => ⟨((x i).val / p) / (p ^ (e - k)), by
             have hlt1 : (x i).val < p * p ^ (e - 1) := by rw [hp_pe1]; exact ZMod.val_lt (x i)
             have hlt2 : (x i).val / p < p ^ (e - k) * p ^ (k - 1) := by
               rw [hpe1_eq]; exact Nat.div_lt_of_lt_mul hlt1
             exact Nat.div_lt_of_lt_mul hlt2⟩)
      refine Finset.card_le_card_of_injOn phi ?_ ?_
      · intro x hx
        rw [Finset.mem_coe] at hx ⊢
        obtain ⟨hxA, hmult⟩ := Finset.mem_filter.mp hx
        have hx_sum : p2_polySum k r x = 0 := (Finset.mem_filter.mp hxA).2
        rw [Finset.mem_product]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        let y : Fin (2 ^ r) → ℤ := fun i => (((x i).val / p : ℕ) : ℤ)
        set Sy : ℤ := p2_polySum k r y
        have hpk_Sy : ((p : ℤ) ^ k) * Sy = p2_polySum k r (fun i => ((x i).val : ℤ)) := by
          dsimp [Sy]
          unfold p2_polySum
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hpy : (p : ℤ) * y i = ((x i).val : ℤ) := by
            dsimp [y]
            exact_mod_cast Nat.mul_div_cancel' (hmult i)
          split_ifs
          · rw [← mul_pow, hpy]
          · rw [mul_neg, ← mul_pow, hpy]
        have hdvd_pe_Sy : ((p ^ e : ℕ) : ℤ) ∣ ((p : ℤ) ^ k) * Sy := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hpk_Sy]
          change (Int.castRingHom (ZMod (p ^ e))) (p2_polySum k r (fun i => ((x i).val : ℤ))) = 0
          rw [p2_map_polySum (Int.castRingHom (ZMod (p ^ e)))]
          convert hx_sum with i
          change (((x i).val : ℤ) : ZMod (p ^ e)) = x i
          push_cast
          exact ZMod.natCast_zmod_val (x i)
        have hpe_int : ((p ^ e : ℕ) : ℤ) = ((p : ℤ) ^ k) * ((p ^ (e - k) : ℕ) : ℤ) := by
          have : p ^ e = p ^ k * p ^ (e - k) := by
            rw [← pow_add]; congr 1; omega
          exact_mod_cast this
        rw [hpe_int] at hdvd_pe_Sy
        have hpk_ne0 : ((p : ℤ) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
        have hdvd_pek : ((p ^ (e - k) : ℕ) : ℤ) ∣ Sy :=
          (mul_dvd_mul_iff_left hpk_ne0).mp hdvd_pe_Sy
        have hSy_mod : ((Sy : ℤ) : ZMod (p ^ (e - k))) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd Sy (p ^ (e - k))).mpr hdvd_pek
        change (Int.castRingHom (ZMod (p ^ (e - k)))) (p2_polySum k r y) = 0 at hSy_mod
        rw [p2_map_polySum (Int.castRingHom (ZMod (p ^ (e - k))))] at hSy_mod
        have hfun : (phi x).1 = (fun i => (Int.castRingHom (ZMod (p ^ (e - k)))) (y i)) := by
          ext i
          dsimp [phi, y]
          exact (Int.cast_natCast _).symm
        rw [hfun]
        exact hSy_mod
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_coe] at hx₁ hx₂
        obtain ⟨_, hm1⟩ := Finset.mem_filter.mp hx₁
        obtain ⟨_, hm2⟩ := Finset.mem_filter.mp hx₂
        have hz_eq := congr_arg Prod.fst heq
        have hq_eq := congr_arg Prod.snd heq
        ext i
        have hzi : (((x₁ i).val / p : ℕ) : ZMod (p ^ (e - k))) =
            (((x₂ i).val / p : ℕ) : ZMod (p ^ (e - k))) := congr_fun hz_eq i
        have hzi_val := congr_arg ZMod.val hzi
        rw [ZMod.val_natCast, ZMod.val_natCast] at hzi_val
        have hqi : ((x₁ i).val / p) / (p ^ (e - k)) = ((x₂ i).val / p) / (p ^ (e - k)) :=
          Fin.mk.inj (congr_fun hq_eq i)
        have hyi : (x₁ i).val / p = (x₂ i).val / p := by
          rw [← Nat.div_add_mod ((x₁ i).val / p) (p ^ (e - k)),
            ← Nat.div_add_mod ((x₂ i).val / p) (p ^ (e - k)), hqi, hzi_val]
        have hvi : (x₁ i).val = (x₂ i).val := by
          rw [← Nat.mul_div_cancel' (hm1 i), ← Nat.mul_div_cancel' (hm2 i), hyi]
        rw [← ZMod.natCast_zmod_val (x₁ i), ← ZMod.natCast_zmod_val (x₂ i), hvi]
    unfold rhoFull
    simp only [hpe0, hpek0, ↓reduceDIte]
    change (AllSol.card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r)) ≤
      8 * ((2 ^ r : ℕ) : ℝ) * ((p : ℝ) ^ (-(e : ℝ))) +
      ((p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ))) * ((LowSol.card : ℝ) / (((p ^ (e - k) : ℕ) : ℝ) ^ (2 ^ r)))
    have hSmult_div : (Smult.card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r)) ≤
        ((p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ))) * ((LowSol.card : ℝ) / (((p ^ (e - k) : ℕ) : ℝ) ^ (2 ^ r))) := by
      have hcR : (Smult.card : ℝ) ≤ (LowSol.card : ℝ) * (((p ^ (k - 1) : ℕ) : ℝ) ^ (2 ^ r)) := by
        exact_mod_cast hSmult_le
      have hpe_fact : ((p ^ e : ℕ) : ℝ) =
          (p : ℝ) * ((p ^ (e - k) : ℕ) : ℝ) * ((p ^ (k - 1) : ℕ) : ℝ) := by
        have : p ^ e = p * p ^ (e - k) * p ^ (k - 1) := by
          rw [mul_assoc, hpe1_eq, hp_pe1]
        exact_mod_cast this
      calc (Smult.card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r))
          ≤ ((LowSol.card : ℝ) * (((p ^ (k - 1) : ℕ) : ℝ) ^ (2 ^ r))) /
              (((p : ℝ) ^ (2 ^ r)) * (((p ^ (e - k) : ℕ) : ℝ) ^ (2 ^ r)) *
                (((p ^ (k - 1) : ℕ) : ℝ) ^ (2 ^ r))) := by
            rw [hpe_fact, mul_pow, mul_pow]
            exact div_le_div_of_nonneg_right hcR (by positivity)
        _ = (1 / ((p : ℝ) ^ (2 ^ r))) *
              ((LowSol.card : ℝ) / (((p ^ (e - k) : ℕ) : ℝ) ^ (2 ^ r))) := by
            have h1 : (((p : ℝ) ^ (2 ^ r))) ≠ 0 := pow_ne_zero _ hp_pos.ne'
            have h2 : (((p ^ (e - k) : ℕ) : ℝ) ^ (2 ^ r)) ≠ 0 :=
              pow_ne_zero _ (by exact_mod_cast hpek0)
            have h3 : (((p ^ (k - 1) : ℕ) : ℝ) ^ (2 ^ r)) ≠ 0 :=
              pow_ne_zero _ (by exact_mod_cast (pow_ne_zero (k - 1) hp.ne_zero))
            field_simp [h1, h2, h3]
        _ = ((p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ))) *
              ((LowSol.card : ℝ) / (((p ^ (e - k) : ℕ) : ℝ) ^ (2 ^ r))) := by
            rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast, one_div]
    calc (AllSol.card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r))
        ≤ ((Sunit.card : ℝ) + (Smult.card : ℝ)) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r)) :=
          div_le_div_of_nonneg_right hall_le (by positivity)
      _ = (Sunit.card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r)) +
          (Smult.card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ (2 ^ r)) := add_div _ _ _
      _ ≤ 8 * ((2 ^ r : ℕ) : ℝ) * ((p : ℝ) ^ (-(e : ℝ))) +
          ((p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ))) *
            ((LowSol.card : ℝ) / (((p ^ (e - k) : ℕ) : ℝ) ^ (2 ^ r))) := by
          linarith

private noncomputable def p2_expFn (e : ℕ) : ℝ :=
  if e = 1 then 1 else max (2 : ℝ) ((e : ℝ) / 2)

private theorem p2_rhoFull_prime_pow_unified {k r p : ℕ}
    (hkr : ValidKR k r) (hp : Nat.Prime p) :
    ∀ e : ℕ, 1 ≤ e →
      rhoFull k r (p ^ e) ≤
        (8 * ((2 ^ r : ℕ) : ℝ) + 1) * (((e / k + 1 : ℕ) : ℝ)) * ((p : ℝ) ^ (-p2_expFn e)) := by
  obtain ⟨_, hk3, hk4, _, _, hJ2, _⟩ := p2_validKR_info hkr
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hJR : (2 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast hJ2
  have hkR : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
      intro he
      obtain ⟨h_le_k, h_gt_k⟩ := p2_rhoFull_prime_pow_step hkr hp he
      have hf_le_e : p2_expFn e ≤ (e : ℝ) := by
        unfold p2_expFn
        split_ifs with he1
        · subst he1; norm_num
        · have he2 : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (by omega : 2 ≤ e)
          exact max_le he2 (by linarith)
      have hpe_le : (p : ℝ) ^ (-(e : ℝ)) ≤ (p : ℝ) ^ (-p2_expFn e) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      by_cases hek : e ≤ k
      · have hdiv0 : e / k + 1 = 1 ∨ (e = k ∧ e / k + 1 = 2) := by
          by_cases he_eq : e = k
          · right; exact ⟨he_eq, by rw [he_eq, Nat.div_self (by omega)]⟩
          · left; rw [Nat.div_eq_zero_iff.mpr (Or.inr (by omega))]
        have hf_le_J : p2_expFn e ≤ ((2 ^ r : ℕ) : ℝ) := by
          unfold p2_expFn
          split_ifs with he1
          · linarith
          · have he_le4 : (e : ℝ) ≤ 4 := by exact_mod_cast (by omega : e ≤ 4)
            have hmax2 : max (2 : ℝ) ((e : ℝ) / 2) = 2 := max_eq_left (by linarith)
            linarith
        have hpJ_le : (p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ)) ≤ (p : ℝ) ^ (-p2_expFn e) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
        have hcount_ge1 : (1 : ℝ) ≤ (((e / k + 1 : ℕ) : ℝ)) := by
          exact_mod_cast (by omega : 1 ≤ e / k + 1)
        calc rhoFull k r (p ^ e)
            ≤ 8 * ((2 ^ r : ℕ) : ℝ) * ((p : ℝ) ^ (-(e : ℝ))) + ((p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ))) :=
              h_le_k hek
          _ ≤ 8 * ((2 ^ r : ℕ) : ℝ) * ((p : ℝ) ^ (-p2_expFn e)) + (p : ℝ) ^ (-p2_expFn e) := by
              gcongr
          _ = (8 * ((2 ^ r : ℕ) : ℝ) + 1) * 1 * ((p : ℝ) ^ (-p2_expFn e)) := by ring
          _ ≤ (8 * ((2 ^ r : ℕ) : ℝ) + 1) * (((e / k + 1 : ℕ) : ℝ)) * ((p : ℝ) ^ (-p2_expFn e)) := by
              gcongr
      · have hke : k < e := not_le.mp hek
        have hek1 : 1 ≤ e - k := by omega
        have hek_lt : e - k < e := by omega
        have hih := ih (e - k) hek_lt hek1
        have hf_step : p2_expFn e ≤ ((2 ^ r : ℕ) : ℝ) + p2_expFn (e - k) := by
          have he_ne1 : e ≠ 1 := by omega
          unfold p2_expFn
          simp only [he_ne1, ↓reduceIte]
          split_ifs with hek_eq1
          · have he_le5 : (e : ℝ) ≤ 5 := by exact_mod_cast (by omega : e ≤ 5)
            exact max_le (by linarith) (by linarith)
          · have hsub_cast : ((e - k : ℕ) : ℝ) = (e : ℝ) - (k : ℝ) := Nat.cast_sub hke.le
            rw [hsub_cast]
            have hmax_ge : ((e : ℝ) - (k : ℝ)) / 2 ≤ max (2 : ℝ) (((e : ℝ) - (k : ℝ)) / 2) :=
              le_max_right _ _
            have hmax_ge2 : (2 : ℝ) ≤ max (2 : ℝ) (((e : ℝ) - (k : ℝ)) / 2) :=
              le_max_left _ _
            exact max_le (by linarith) (by linarith)
        have hpow_comb : ((p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ))) * ((p : ℝ) ^ (-p2_expFn (e - k))) ≤
            (p : ℝ) ^ (-p2_expFn e) := by
          rw [← Real.rpow_add hp_pos]
          exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
        have hdiv_step : e / k = (e - k) / k + 1 := by
          conv_lhs => rw [show e = (e - k) + k by omega]
          exact Nat.add_div_right (e - k) (by omega : 0 < k)
        have hcast_step : (((e / k + 1 : ℕ) : ℝ)) = 1 + ((((e - k) / k + 1 : ℕ) : ℝ)) := by
          rw [hdiv_step]
          push_cast
          ring
        have hterm1 : 8 * ((2 ^ r : ℕ) : ℝ) * ((p : ℝ) ^ (-(e : ℝ))) ≤
            (8 * ((2 ^ r : ℕ) : ℝ) + 1) * 1 * ((p : ℝ) ^ (-p2_expFn e)) := by
          have hpos_pow : 0 ≤ (p : ℝ) ^ (-p2_expFn e) := by positivity
          calc 8 * ((2 ^ r : ℕ) : ℝ) * ((p : ℝ) ^ (-(e : ℝ)))
              ≤ 8 * ((2 ^ r : ℕ) : ℝ) * ((p : ℝ) ^ (-p2_expFn e)) := by gcongr
            _ ≤ (8 * ((2 ^ r : ℕ) : ℝ) + 1) * 1 * ((p : ℝ) ^ (-p2_expFn e)) := by nlinarith
        have hterm2 : ((p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ))) * rhoFull k r (p ^ (e - k)) ≤
            (8 * ((2 ^ r : ℕ) : ℝ) + 1) * ((((e - k) / k + 1 : ℕ) : ℝ)) * ((p : ℝ) ^ (-p2_expFn e)) := by
          calc ((p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ))) * rhoFull k r (p ^ (e - k))
              ≤ ((p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ))) *
                  ((8 * ((2 ^ r : ℕ) : ℝ) + 1) * ((((e - k) / k + 1 : ℕ) : ℝ)) *
                    ((p : ℝ) ^ (-p2_expFn (e - k)))) :=
                mul_le_mul_of_nonneg_left hih (by positivity)
            _ = (8 * ((2 ^ r : ℕ) : ℝ) + 1) * ((((e - k) / k + 1 : ℕ) : ℝ)) *
                  (((p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ))) * ((p : ℝ) ^ (-p2_expFn (e - k)))) := by ring
            _ ≤ (8 * ((2 ^ r : ℕ) : ℝ) + 1) * ((((e - k) / k + 1 : ℕ) : ℝ)) *
                  ((p : ℝ) ^ (-p2_expFn e)) :=
                mul_le_mul_of_nonneg_left hpow_comb (by positivity)
        calc rhoFull k r (p ^ e)
            ≤ 8 * ((2 ^ r : ℕ) : ℝ) * ((p : ℝ) ^ (-(e : ℝ))) +
              ((p : ℝ) ^ (-((2 ^ r : ℕ) : ℝ))) * rhoFull k r (p ^ (e - k)) := h_gt_k hke
          _ ≤ (8 * ((2 ^ r : ℕ) : ℝ) + 1) * 1 * ((p : ℝ) ^ (-p2_expFn e)) +
              (8 * ((2 ^ r : ℕ) : ℝ) + 1) * ((((e - k) / k + 1 : ℕ) : ℝ)) *
                ((p : ℝ) ^ (-p2_expFn e)) := by linarith
          _ = (8 * ((2 ^ r : ℕ) : ℝ) + 1) * (((e / k + 1 : ℕ) : ℝ)) * ((p : ℝ) ^ (-p2_expFn e)) := by
              rw [hcast_step]; ring

theorem lemma_5_rho_prime_pow :
    ∀ k r p e : ℕ, ValidKR k r → Nat.Prime p → 1 ≤ e →
      rhoUnits k r (p ^ e) ≤ 8 / (Nat.totient (p ^ e) : ℝ) ∧
      rhoUnits k r (p ^ e) ≤ 16 * ((p : ℝ) ^ (-(e : ℝ))) ∧
      (e = 1 → rhoFull k r p ≤ (8 * ((2 ^ r : ℕ) : ℝ) + 1) / (p : ℝ)) ∧
      (2 ≤ e → rhoFull k r (p ^ e) ≤
        (8 * ((2 ^ r : ℕ) : ℝ) + 1) * ((e : ℝ) + 1) * ((p : ℝ) ^ (-(max (2 : ℝ) ((e : ℝ) / 2))))) := by
  intro k r p e hkr hp he
  obtain ⟨hk34, hk3, _, _, _, hJ2, _⟩ := p2_validKR_info hkr
  have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  letI : NeZero (p ^ e) := ⟨hpe0⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hru1 : rhoUnits k r (p ^ e) ≤ 8 / (Nat.totient (p ^ e) : ℝ) := by
    unfold rhoUnits
    simp only [hpe0, ↓reduceDIte]
    change (((Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod (p ^ e) =>
        (∀ i, IsUnit (x i)) ∧ p2_polySum k r x = 0)).card : ℝ) /
        ((Nat.totient (p ^ e) : ℝ) ^ (2 ^ r))) ≤ 8 / (Nat.totient (p ^ e) : ℝ)
    let i₀ : Fin (2 ^ r) := ⟨0, Nat.two_pow_pos r⟩
    have hi0_lt : i₀.1 < 2 ^ (r - 1) := Nat.two_pow_pos (r - 1)
    have hcard : (Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod (p ^ e) =>
        (∀ i, IsUnit (x i)) ∧ p2_polySum k r x = 0)).card ≤
        8 * (Nat.totient (p ^ e)) ^ (2 ^ r - 1) := by
      have hcard0 := p2_card_fun_fiber_le i₀ IsUnit
        (fun x : Fin (2 ^ r) → ZMod (p ^ e) => (∀ i, IsUnit (x i)) ∧ p2_polySum k r x = 0)
        8 (fun x hx i _ => hx.1 i) (fun y => by
          let rest : ZMod (p ^ e) := Finset.sum (Finset.univ.erase i₀) (fun i =>
            if h : i = i₀ then 0 else
              if i.1 < 2 ^ (r - 1) then ((y ⟨i, h⟩).1) ^ k else -(((y ⟨i, h⟩).1) ^ k))
          have hsub : Finset.univ.filter (fun a₀ : ZMod (p ^ e) =>
              (∀ i, IsUnit (if h : i = i₀ then a₀ else (y ⟨i, h⟩).1)) ∧
              p2_polySum k r (fun i => if h : i = i₀ then a₀ else (y ⟨i, h⟩).1) = 0) ⊆
              Finset.univ.filter (fun a₀ : ZMod (p ^ e) => IsUnit a₀ ∧ a₀ ^ k = -rest) := by
            intro a₀ ha₀
            obtain ⟨_, hua, hsum⟩ := Finset.mem_filter.mp ha₀
            have hua0 : IsUnit a₀ := by simpa using hua i₀
            rw [p2_polySum_split_at k r i₀] at hsum
            have hrest_eq : Finset.sum (Finset.univ.erase i₀) (fun i =>
                if i.1 < 2 ^ (r - 1) then
                  (if h : i = i₀ then a₀ else (y ⟨i, h⟩).1) ^ k
                else -((if h : i = i₀ then a₀ else (y ⟨i, h⟩).1) ^ k)) = rest := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              simp [Finset.ne_of_mem_erase hi]
            simp only [↓reduceDIte, hi0_lt, ↓reduceIte, hrest_eq] at hsum
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua0, eq_neg_of_add_eq_zero_left hsum⟩
          exact (Finset.card_le_card hsub).trans (p2_card_unit_kth_roots_le_eight hk34 hp he (-rest)))
      rw [p2_card_units_filter (p ^ e), Fintype.card_fin] at hcard0
      exact hcard0
    have htot_pos : (0 : ℝ) < (Nat.totient (p ^ e) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hpe0)
    have hpow_split : ((Nat.totient (p ^ e) : ℝ) ^ (2 ^ r)) =
        (Nat.totient (p ^ e) : ℝ) * ((Nat.totient (p ^ e) : ℝ) ^ (2 ^ r - 1)) := by
      have : 2 ^ r = (2 ^ r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hcardR : (((Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod (p ^ e) =>
        (∀ i, IsUnit (x i)) ∧ p2_polySum k r x = 0)).card : ℝ)) ≤
        8 * ((Nat.totient (p ^ e) : ℝ) ^ (2 ^ r - 1)) := by
      exact_mod_cast hcard
    calc (((Finset.univ.filter (fun x : Fin (2 ^ r) → ZMod (p ^ e) =>
          (∀ i, IsUnit (x i)) ∧ p2_polySum k r x = 0)).card : ℝ)) /
          ((Nat.totient (p ^ e) : ℝ) ^ (2 ^ r))
        ≤ (8 * ((Nat.totient (p ^ e) : ℝ) ^ (2 ^ r - 1))) /
            ((Nat.totient (p ^ e) : ℝ) * ((Nat.totient (p ^ e) : ℝ) ^ (2 ^ r - 1))) := by
          rw [hpow_split]
          exact div_le_div_of_nonneg_right hcardR (by positivity)
      _ = 8 / (Nat.totient (p ^ e) : ℝ) := by
          have hne : ((Nat.totient (p ^ e) : ℝ) ^ (2 ^ r - 1)) ≠ 0 := by positivity
          field_simp [htot_pos.ne', hne]
  have hru2 : rhoUnits k r (p ^ e) ≤ 16 * ((p : ℝ) ^ (-(e : ℝ))) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have htot_ge : ((p : ℝ) ^ e) / 2 ≤ (Nat.totient (p ^ e) : ℝ) := by
      rw [Nat.totient_prime_pow hp (by omega : 0 < e)]
      push_cast
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      have hpe_eq : (p : ℝ) ^ e = (p : ℝ) ^ (e - 1) * (p : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
      rw [hpe_eq]
      have h1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
      have h2 : 0 ≤ (p : ℝ) ^ (e - 1) := by positivity
      nlinarith
    calc rhoUnits k r (p ^ e)
        ≤ 8 / (Nat.totient (p ^ e) : ℝ) := hru1
      _ ≤ 8 / (((p : ℝ) ^ e) / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) htot_ge
      _ = 16 / ((p : ℝ) ^ e) := by ring
      _ = 16 * ((p : ℝ) ^ (-(e : ℝ))) := by
          rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast, div_eq_mul_inv]
  refine ⟨hru1, hru2, ?_, ?_⟩
  · intro he1
    subst he1
    have hu := p2_rhoFull_prime_pow_unified hkr hp 1 le_rfl
    have hdiv0 : 1 / k = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
    rw [pow_one, hdiv0] at hu
    unfold p2_expFn at hu
    simp only [↓reduceIte, Nat.zero_add, Nat.cast_one, mul_one] at hu
    rw [Real.rpow_neg hp_pos.le, Real.rpow_one, ← div_eq_mul_inv] at hu
    exact hu
  · intro he2
    have hu := p2_rhoFull_prime_pow_unified hkr hp e he
    have he_ne1 : e ≠ 1 := by omega
    unfold p2_expFn at hu
    simp only [he_ne1, ↓reduceIte] at hu
    have hdiv_le : (((e / k + 1 : ℕ) : ℝ)) ≤ (e : ℝ) + 1 := by
      have : e / k ≤ e := Nat.div_le_self e k
      exact_mod_cast Nat.add_le_add_right this 1
    calc rhoFull k r (p ^ e)
        ≤ (8 * ((2 ^ r : ℕ) : ℝ) + 1) * (((e / k + 1 : ℕ) : ℝ)) *
            ((p : ℝ) ^ (-(max (2 : ℝ) ((e : ℝ) / 2)))) := hu
      _ ≤ (8 * ((2 ^ r : ℕ) : ℝ) + 1) * ((e : ℝ) + 1) *
            ((p : ℝ) ^ (-(max (2 : ℝ) ((e : ℝ) / 2)))) := by
          gcongr

end Track2

section Track3
open scoped Classical

structure HypT12 : Prop where
  lemma_1a_mertens :
    ∃ K0 : ℝ, 0 < K0 ∧ ∀ z : ℝ, 3 ≤ z →
      |(Finset.sum ((Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime) (fun p => (1 : ℝ) / (p : ℝ))) -
        Real.log (Real.log z)| ≤ K0
  lemma_1b_tau_mul :
    ∀ b m n : ℕ, 1 ≤ b → Nat.Coprime m n → tauB b (m * n) = tauB b m * tauB b n
  lemma_1b_tau_submul :
    ∀ b m n : ℕ, 1 ≤ b → 1 ≤ m → 1 ≤ n → tauB b (m * n) ≤ tauB b m * tauB b n
  lemma_1b_tau_prime_pow :
    ∀ b p a : ℕ, 1 ≤ b → Nat.Prime p →
      tauB b (p ^ a) ≤ b ^ a ∧ tauB b (p ^ a) ≤ (a + 1) ^ (b - 1)
  lemma_1b_tau_pos :
    ∀ b n : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ tauB b n
  lemma_1b_tau_rpow :
    ∀ (b : ℕ) (δ : ℝ), 1 ≤ b → 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (tauB b n : ℝ) ≤ C * (n : ℝ) ^ δ
  lemma_1c_poly_le_exp :
    ∀ (B δ : ℝ), 0 ≤ B → 0 < δ →
      ∃ K : ℝ, 0 < K ∧ ∀ v : ℝ, 1 ≤ v → v ^ B ≤ K * Real.exp (δ * v)
  lemma_3_selberg_ap :
    ∃ C_AP : ℝ, 0 < C_AP ∧ ∀ P d a : ℕ, 3 ≤ P → 1 ≤ d →
      (d : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) → Nat.Coprime a d →
      (((primeSet P).filter (fun p => Nat.mod p d = Nat.mod a d)).card : ℝ) ≤
        C_AP * (P : ℝ) / ((Nat.totient d : ℝ) * Real.log (P : ℝ))
  lemma_4_rho_one :
    ∀ k r : ℕ, rhoFull k r 1 = 1 ∧ rhoUnits k r 1 = 1
  lemma_4_rho_nonneg :
    ∀ k r d : ℕ, 0 ≤ rhoFull k r d ∧ 0 ≤ rhoUnits k r d
  lemma_4_rho_mul :
    ∀ k r m n : ℕ, ValidKR k r → 1 ≤ m → 1 ≤ n → Nat.Coprime m n →
      rhoFull k r (m * n) = rhoFull k r m * rhoFull k r n ∧
      rhoUnits k r (m * n) = rhoUnits k r m * rhoUnits k r n
  lemma_4_rho_units_prime :
    ∃ C4 : ℝ, 0 < C4 ∧ ∀ k r p : ℕ, ValidKR k r → Nat.Prime p →
      (r = 1 → rhoUnits k r p ≤ (k : ℝ) / ((p : ℝ) - 1)) ∧
      (2 ≤ r → rhoUnits k r p ≤ 1 / (p : ℝ) + C4 / ((p : ℝ) ^ 2))
  lemma_5_rho_prime_pow :
    ∀ k r p e : ℕ, ValidKR k r → Nat.Prime p → 1 ≤ e →
      rhoUnits k r (p ^ e) ≤ 8 / (Nat.totient (p ^ e) : ℝ) ∧
      rhoUnits k r (p ^ e) ≤ 16 * ((p : ℝ) ^ (-(e : ℝ))) ∧
      (e = 1 → rhoFull k r p ≤ (8 * ((2 ^ r : ℕ) : ℝ) + 1) / (p : ℝ)) ∧
      (2 ≤ e → rhoFull k r (p ^ e) ≤
        (8 * ((2 ^ r : ℕ) : ℝ) + 1) * ((e : ℝ) + 1) * ((p : ℝ) ^ (-(max (2 : ℝ) ((e : ℝ) / 2)))))
  lemma_6_divisor_trunc :
    ∀ (P n b : ℕ) (v : ℝ), 8 ≤ P → 1 ≤ n → n ≤ P ^ 5 → 1 ≤ b → 1 ≤ v →
      (tauB b n : ℝ) * v ^ (omegaCount n) ≤
        (((b : ℝ) * v) ^ (162 : ℕ)) *
          Finset.sum ((Nat.divisors n).filter (fun d : ℕ => (d : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ)))
            (fun d => ((tauB b d : ℝ) ^ (162 : ℕ)) * v ^ (162 * omegaCount d))

/-! ### Section 1: Basic arithmetic helpers -/

private lemma p3_validKR_bounds {k r : ℕ} (hkr : ValidKR k r) :
    3 ≤ k ∧ k ≤ 4 ∧ 1 ≤ r ∧ r ≤ 3 ∧ 2 ^ r ≤ 8 := by
  rcases hkr with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;> omega

private lemma p3_tauB_one : ∀ b : ℕ, tauB b 1 = 1
  | 0 => rfl
  | 1 => rfl
  | b + 2 => by
      have ih := p3_tauB_one (b + 1)
      simpa [tauB] using ih

private lemma p3_tauB_succ (r n : ℕ) (hr : 1 ≤ r) :
    tauB (r + 1) n = (Nat.divisors n).sum (fun d => tauB r d) := by
  rcases r with _ | m
  · omega
  · rfl

private lemma p3_omegaCount_one : omegaCount 1 = 0 := by
  simp [omegaCount]

private lemma p3_omegaCount_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    omegaCount (m * n) = omegaCount m + omegaCount n := by
  unfold omegaCount
  have hperm := Nat.perm_primeFactorsList_mul hm hn
  simpa [List.length_append] using hperm.length_eq

private lemma p3_omegaCount_prime_pow {p : ℕ} (hp : Nat.Prime p) (a : ℕ) :
    omegaCount (p ^ a) = a := by
  induction a with
  | zero => simp [p3_omegaCount_one]
  | succ a ih =>
      rw [pow_succ, p3_omegaCount_mul (pow_ne_zero a hp.ne_zero) hp.ne_zero, ih]
      simp [omegaCount, Nat.primeFactorsList_prime hp]

private lemma p3_powerDiff_natAbs_le_4 {k r P : ℕ} (hkr : ValidKR k r)
    (x : Fin (2 ^ r) → ℕ) (hx : ∀ i, x i ∈ Finset.Icc 1 P) :
    (powerDiff k r x).natAbs ≤ 8 * P ^ 4 := by
  obtain ⟨_, hk4, _, _, hJ8⟩ := p3_validKR_bounds hkr
  have hP1 : 1 ≤ P := by
    have h0 : x ⟨0, Nat.two_pow_pos r⟩ ∈ Finset.Icc 1 P := hx ⟨0, Nat.two_pow_pos r⟩
    rw [Finset.mem_Icc] at h0
    omega
  have habs : |powerDiff k r x| ≤ ((2 ^ r * P ^ k : ℕ) : ℤ) := by
    unfold powerDiff
    calc
      |Finset.sum Finset.univ (fun i : Fin (2 ^ r) =>
          if i.1 < 2 ^ (r - 1) then ((x i ^ k : ℕ) : ℤ) else -((x i ^ k : ℕ) : ℤ))|
        ≤ Finset.sum Finset.univ (fun i : Fin (2 ^ r) =>
            |if i.1 < 2 ^ (r - 1) then ((x i ^ k : ℕ) : ℤ) else -((x i ^ k : ℕ) : ℤ)|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ = Finset.sum Finset.univ (fun i : Fin (2 ^ r) => ((x i ^ k : ℕ) : ℤ)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          split_ifs <;> simp
      _ ≤ Finset.sum Finset.univ (fun _ : Fin (2 ^ r) => ((P ^ k : ℕ) : ℤ)) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hxi : x i ≤ P := (Finset.mem_Icc.mp (hx i)).2
          exact_mod_cast Nat.pow_le_pow_left hxi k
      _ = ((2 ^ r * P ^ k : ℕ) : ℤ) := by
          simp
  have h1 : (powerDiff k r x).natAbs ≤ 2 ^ r * P ^ k := by
    have h2 : ((powerDiff k r x).natAbs : ℤ) ≤ ((2 ^ r * P ^ k : ℕ) : ℤ) := by
      simpa [Int.natCast_natAbs] using habs
    exact_mod_cast h2
  have hPk : P ^ k ≤ P ^ 4 := Nat.pow_le_pow_right hP1 hk4
  calc
    (powerDiff k r x).natAbs ≤ 2 ^ r * P ^ k := h1
    _ ≤ 8 * P ^ 4 := Nat.mul_le_mul hJ8 hPk

private lemma p3_powerDiff_natAbs_le {k r P : ℕ} (hkr : ValidKR k r) (hP : 8 ≤ P)
    (x : Fin (2 ^ r) → ℕ) (hx : ∀ i, x i ∈ Finset.Icc 1 P) :
    (powerDiff k r x).natAbs ≤ P ^ 5 := by
  calc
    (powerDiff k r x).natAbs ≤ 8 * P ^ 4 := p3_powerDiff_natAbs_le_4 hkr x hx
    _ ≤ P * P ^ 4 := Nat.mul_le_mul_right _ hP
    _ = P ^ 5 := by ring

private lemma p3_two_lt_log_eight : (2 : ℝ) < Real.log (8 : ℝ) := by
  have hexp1 : Real.exp 1 < 2.72 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hexp2 : Real.exp 2 < 8 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  calc
    (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ < Real.log (8 : ℝ) := Real.log_lt_log (Real.exp_pos 2) hexp2

private lemma p3_one_lt_log_of_ge_eight {P : ℕ} (hP : 8 ≤ P) :
    (1 : ℝ) < Real.log (P : ℝ) := by
  have h8 : (8 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hlt : (2 : ℝ) < Real.log (P : ℝ) :=
    lt_of_lt_of_le p3_two_lt_log_eight (Real.log_le_log (by norm_num) h8)
  linarith

private lemma p3_log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma p3_log_two_lt_one : Real.log 2 < 1 := by
  have h : (2 : ℝ) < Real.exp 1 := by
    have h1 := Real.exp_one_gt_d9
    linarith
  calc
    Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h
    _ = 1 := Real.log_exp 1

/-! ### Section 2: Finite Euler products and harmonic-square bounds -/

private lemma p3_sum_inv_sq_Icc_le (N : ℕ) :
    Finset.sum (Finset.Icc 2 (N + 1)) (fun n => (1 : ℝ) / ((n : ℝ) ^ 2)) ≤
      1 - 1 / ((N + 1 : ℕ) : ℝ) := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      have hsub : Finset.Icc 2 (N + 2) = insert (N + 2) (Finset.Icc 2 (N + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : (N + 2) ∉ Finset.Icc 2 (N + 1) := by simp
      rw [hsub, Finset.sum_insert hnotmem]
      have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hN2 : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / (((N + 2 : ℕ) : ℝ) ^ 2) ≤
          1 / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 2 : ℕ) : ℝ) := by
        have hdiff : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 2 : ℕ) : ℝ) =
            1 / (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) := by
          field_simp
          push_cast
          ring
        rw [hdiff]
        have hle : ((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) ^ 2 := by
          rw [sq]
          gcongr
          norm_cast
        exact one_div_le_one_div_of_le (mul_pos hN1 hN2) hle
      linarith

private lemma p3_sum_inv_sq_le_one (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    Finset.sum S (fun p => (1 : ℝ) / ((p : ℝ) ^ 2)) ≤ 1 := by
  let N := S.sup id
  have hsub : S ⊆ Finset.Icc 2 (N + 1) := by
    intro p hp
    rw [Finset.mem_Icc]
    refine ⟨hS p hp, ?_⟩
    have hle : p ≤ N := Finset.le_sup (f := id) hp
    omega
  calc
    Finset.sum S (fun p => (1 : ℝ) / ((p : ℝ) ^ 2))
      ≤ Finset.sum (Finset.Icc 2 (N + 1)) (fun p => (1 : ℝ) / ((p : ℝ) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 - 1 / ((N + 1 : ℕ) : ℝ) := p3_sum_inv_sq_Icc_le N
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
        linarith

private lemma p3_mul_prod (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hf_mul : ∀ m n, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → f (m * n) = f m * f n)
    (T : Finset ℕ) (g : ℕ → ℕ)
    (hg_pos : ∀ x ∈ T, 1 ≤ g x)
    (hg_cop : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Nat.Coprime (g x) (g y)) :
    f (Finset.prod T g) = Finset.prod T (fun x => f (g x)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simp [hf1]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_pos : 1 ≤ g a := hg_pos a (Finset.mem_insert_self a s)
      have hs_pos : ∀ x ∈ s, 1 ≤ g x := fun x hx => hg_pos x (Finset.mem_insert_of_mem hx)
      have hprod_pos : 1 ≤ Finset.prod s g := Finset.one_le_prod hs_pos
      have hcop : Nat.Coprime (g a) (Finset.prod s g) := by
        refine Nat.Coprime.prod_right (fun x hx => ?_)
        refine hg_cop a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx) ?_
        intro hEq
        exact ha (hEq ▸ hx)
      rw [hf_mul (g a) (Finset.prod s g) ha_pos hprod_pos hcop]
      rw [ih hs_pos (fun x hx y hy hxy =>
        hg_cop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)]

private lemma p3_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    Finset.prod s f ≤ Finset.prod s g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
      have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
      have hft : 0 ≤ Finset.prod t f :=
        Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hgt : Finset.prod t f ≤ Finset.prod t g :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
           (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hga hgt hft (le_trans hfa hga)

private lemma p3_prod_primeFactors_pow {n : ℕ} (hn : n ≠ 0) :
    Finset.prod n.primeFactors (fun p => p ^ (n.factorization p)) = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

private lemma p3_euler_prod_bound
    (f : ℕ → ℝ) (hf1 : f 1 = 1) (hf_nonneg : ∀ d, 0 ≤ f d)
    (hf_mul : ∀ m n, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → f (m * n) = f m * f n)
    (M : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (D : Finset ℕ)
    (hD_pos : ∀ d ∈ D, 1 ≤ d ∧ d ≤ M)
    (hD_pf : ∀ d ∈ D, ∀ p ∈ d.primeFactors, p ∈ S) :
    Finset.sum D f ≤
      Finset.prod S (fun p => 1 + Finset.sum (Finset.Icc 1 M) (fun a => f (p ^ a))) := by
  classical
  let emb : ℕ → ({ p // p ∈ S } → Fin (M + 1)) := fun d p =>
    ⟨min (d.factorization p.1) M, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hfac_le : ∀ d ∈ D, ∀ p : { p // p ∈ S }, d.factorization p.1 ≤ M := by
    intro d hd p
    have hd1 : 1 ≤ d := (hD_pos d hd).1
    have hdM : d ≤ M := (hD_pos d hd).2
    have hp : Nat.Prime p.1 := hS p.1 p.2
    have hpow_dvd : p.1 ^ (d.factorization p.1) ∣ d := Nat.ordProj_dvd d p.1
    have hpow_le : p.1 ^ (d.factorization p.1) ≤ d := Nat.le_of_dvd (by omega) hpow_dvd
    have h2le : 2 ^ (d.factorization p.1) ≤ p.1 ^ (d.factorization p.1) :=
      Nat.pow_le_pow_left hp.two_le _
    have hlt : d.factorization p.1 < 2 ^ (d.factorization p.1) := Nat.lt_two_pow_self
    omega
  have hprod_eq : ∀ d ∈ D, Finset.prod S (fun p => p ^ (d.factorization p)) = d := by
    intro d hd
    have hd0 : d ≠ 0 := by
      have := (hD_pos d hd).1
      omega
    have hsub : d.primeFactors ⊆ S := fun p hp => hD_pf d hd p hp
    have h1 : Finset.prod S (fun p => p ^ (d.factorization p)) =
        Finset.prod d.primeFactors (fun p => p ^ (d.factorization p)) := by
      symm
      refine Finset.prod_subset hsub (fun p _ hpnot => ?_)
      have h0 : d.factorization p = 0 := by
        by_contra hne
        exact hpnot (Finsupp.mem_support_iff.mpr hne)
      simp [h0]
    rw [h1]
    exact p3_prod_primeFactors_pow hd0
  have hinj : Set.InjOn emb D := by
    intro d1 hd1 d2 hd2 hEq
    rw [← hprod_eq d1 hd1, ← hprod_eq d2 hd2]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hval := congrArg (fun g => (g ⟨p, hp⟩).1) hEq
    dsimp only [emb] at hval
    rw [min_eq_left (hfac_le d1 hd1 ⟨p, hp⟩), min_eq_left (hfac_le d2 hd2 ⟨p, hp⟩)] at hval
    rw [hval]
  have hf_eq : ∀ d ∈ D,
      f d = Finset.prod Finset.univ (fun p : { p // p ∈ S } => f (p.1 ^ (emb d p).1)) := by
    intro d hd
    nth_rw 1 [← hprod_eq d hd]
    rw [p3_mul_prod f hf1 hf_mul S (fun p => p ^ (d.factorization p))
      (fun p hp => Nat.one_le_pow _ _ (hS p hp).pos)
      (fun p hp q hq hpq =>
        ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq).pow _ _)]
    rw [← Finset.prod_coe_sort S (fun p => f (p ^ (d.factorization p)))]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    dsimp only [emb]
    rw [min_eq_left (hfac_le d hd p)]
  have hsum_le : Finset.sum D f ≤
      Finset.sum Finset.univ
        (fun g : { p // p ∈ S } → Fin (M + 1) =>
          Finset.prod Finset.univ (fun p : { p // p ∈ S } => f (p.1 ^ (g p).1))) := by
    calc
      Finset.sum D f
        = Finset.sum D (fun d =>
            Finset.prod Finset.univ (fun p : { p // p ∈ S } => f (p.1 ^ (emb d p).1))) :=
          Finset.sum_congr rfl hf_eq
      _ = Finset.sum (D.image emb)
            (fun g => Finset.prod Finset.univ (fun p : { p // p ∈ S } => f (p.1 ^ (g p).1))) := by
          rw [Finset.sum_image (fun d1 hd1 d2 hd2 h => hinj hd1 hd2 h)]
      _ ≤ Finset.sum Finset.univ
            (fun g : { p // p ∈ S } → Fin (M + 1) =>
              Finset.prod Finset.univ (fun p : { p // p ∈ S } => f (p.1 ^ (g p).1))) := by
          refine Finset.sum_le_univ_sum_of_nonneg (fun g => ?_)
          exact Finset.prod_nonneg (fun p _ => hf_nonneg _)
  have hrhs_eq :
      Finset.sum Finset.univ
        (fun g : { p // p ∈ S } → Fin (M + 1) =>
          Finset.prod Finset.univ (fun p : { p // p ∈ S } => f (p.1 ^ (g p).1))) =
      Finset.prod S (fun p => 1 + Finset.sum (Finset.Icc 1 M) (fun a => f (p ^ a))) := by
    rw [← Fintype.prod_sum (fun (p : { p // p ∈ S }) (a : Fin (M + 1)) => f (p.1 ^ a.1))]
    rw [Finset.prod_coe_sort S
      (fun p => Finset.sum Finset.univ (fun a : Fin (M + 1) => f (p ^ a.1)))]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [Fin.sum_univ_eq_sum_range (fun a => f (p ^ a)) (M + 1)]
    have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0not : (0 : ℕ) ∉ Finset.Icc 1 M := by simp
    rw [hrange, Finset.sum_insert h0not, pow_zero, hf1]
  linarith

private lemma p3_exp_euler_bound
    (f : ℕ → ℝ) (hf1 : f 1 = 1) (hf_nonneg : ∀ d, 0 ≤ f d)
    (hf_mul : ∀ m n, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → f (m * n) = f m * f n)
    (M : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (D : Finset ℕ)
    (hD_pos : ∀ d ∈ D, 1 ≤ d ∧ d ≤ M)
    (hD_pf : ∀ d ∈ D, ∀ p ∈ d.primeFactors, p ∈ S)
    (α β : ℝ)
    (hlocal : ∀ p ∈ S, Finset.sum (Finset.Icc 1 M) (fun a => f (p ^ a)) ≤
      α / (p : ℝ) + β / ((p : ℝ) ^ 2)) :
    Finset.sum D f ≤
      Real.exp (α * Finset.sum S (fun p => (1 : ℝ) / (p : ℝ)) +
        β * Finset.sum S (fun p => (1 : ℝ) / ((p : ℝ) ^ 2))) := by
  calc
    Finset.sum D f
      ≤ Finset.prod S (fun p => 1 + Finset.sum (Finset.Icc 1 M) (fun a => f (p ^ a))) :=
        p3_euler_prod_bound f hf1 hf_nonneg hf_mul M S hS D hD_pos hD_pf
    _ ≤ Finset.prod S (fun p => Real.exp (Finset.sum (Finset.Icc 1 M) (fun a => f (p ^ a)))) := by
        refine p3_prod_le_prod S _ _ (fun p _ => ?_) (fun p _ => ?_)
        · have hsum0 : 0 ≤ Finset.sum (Finset.Icc 1 M) (fun a => f (p ^ a)) :=
            Finset.sum_nonneg (fun a _ => hf_nonneg _)
          linarith
        · linarith [Real.add_one_le_exp (Finset.sum (Finset.Icc 1 M) (fun a => f (p ^ a)))]
    _ = Real.exp (Finset.sum S (fun p => Finset.sum (Finset.Icc 1 M) (fun a => f (p ^ a)))) := by
        rw [Real.exp_sum]
    _ ≤ Real.exp (α * Finset.sum S (fun p => (1 : ℝ) / (p : ℝ)) +
          β * Finset.sum S (fun p => (1 : ℝ) / ((p : ℝ) ^ 2))) := by
        refine Real.exp_le_exp.mpr ?_
        calc
          Finset.sum S (fun p => Finset.sum (Finset.Icc 1 M) (fun a => f (p ^ a)))
            ≤ Finset.sum S (fun p => α / (p : ℝ) + β / ((p : ℝ) ^ 2)) :=
              Finset.sum_le_sum hlocal
          _ = α * Finset.sum S (fun p => (1 : ℝ) / (p : ℝ)) +
                β * Finset.sum S (fun p => (1 : ℝ) / ((p : ℝ) ^ 2)) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl (fun p _ => by ring)

private lemma p3_geom_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    Finset.sum (Finset.Icc 2 M) (fun a => q ^ a) ≤ 1 / (1 - q) := by
  have hsub : Finset.Icc 2 M ⊆ Finset.range (M + 1) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_range]
    omega
  calc
    Finset.sum (Finset.Icc 2 M) (fun a => q ^ a)
      ≤ Finset.sum (Finset.range (M + 1)) (fun a => q ^ a) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hq0 _)
    _ = (1 - q ^ (M + 1)) / (1 - q) := by
        rw [geom_sum_eq (ne_of_lt hq1)]
        have hne : (1 : ℝ) - q ≠ 0 := by linarith
        have hne2 : q - 1 ≠ 0 := by linarith
        field_simp
        ring
    _ ≤ 1 / (1 - q) := by
        have hpos : 0 < 1 - q := by linarith
        have hqpow : 0 ≤ q ^ (M + 1) := pow_nonneg hq0 _
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)

/-! ### Section 3: Congruence tuple counting lemmas -/

private lemma p3_card_Icc_mod_le (P d : ℕ) (hd : 1 ≤ d) (a : ZMod d) :
    (((Finset.Icc 1 P).filter (fun m : ℕ => (m : ZMod d) = a)).card : ℝ) ≤
      (P : ℝ) / (d : ℝ) + 1 := by
  have : NeZero d := ⟨by omega⟩
  let r0 : ℕ := a.val
  let S := (Finset.Icc 1 P).filter (fun m : ℕ => (m : ZMod d) = a)
  let Q := Finset.range (P / d + 1)
  have hcard : S.card ≤ Q.card := by
    refine Finset.card_le_card_of_injOn (fun m => m / d) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, S, Q, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
      have hdiv : m / d ≤ P / d := Nat.div_le_div_right hm.1.2
      omega
    · intro m1 hm1 m2 hm2 hq
      simp only [Finset.mem_coe, S, Finset.mem_filter] at hm1 hm2
      have hq' : m1 / d = m2 / d := hq
      have hmod1 : Nat.mod m1 d = Nat.mod r0 d :=
        (ZMod.natCast_eq_natCast_iff' m1 r0 d).mp (by simpa [r0] using hm1.2)
      have hmod2 : Nat.mod m2 d = Nat.mod r0 d :=
        (ZMod.natCast_eq_natCast_iff' m2 r0 d).mp (by simpa [r0] using hm2.2)
      have h1 := Nat.div_add_mod m1 d
      have h2 := Nat.div_add_mod m2 d
      change d * (m1 / d) + Nat.mod m1 d = m1 at h1
      change d * (m2 / d) + Nat.mod m2 d = m2 at h2
      rw [← h1, ← h2, hq', hmod1, hmod2]
  have hQ : (Q.card : ℝ) = ((P / d : ℕ) : ℝ) + 1 := by
    simp [Q]
  have hdiv_le : ((P / d : ℕ) : ℝ) ≤ (P : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < d))]
    exact_mod_cast Nat.div_mul_le_self P d
  have hS_le : (S.card : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hcard
  linarith

private lemma p3_powerDiff_zmod_zero_of_dvd {k r d : ℕ} (x : Fin (2 ^ r) → ℕ)
    (hdvd : d ∣ (powerDiff k r x).natAbs) :
    Finset.sum Finset.univ (fun i : Fin (2 ^ r) =>
      if i.1 < 2 ^ (r - 1) then ((x i : ZMod d) ^ k) else -((x i : ZMod d) ^ k)) = 0 := by
  have hzdvd : (d : ℤ) ∣ powerDiff k r x := Int.ofNat_dvd_left.mpr hdvd
  have h0 : (powerDiff k r x : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hzdvd
  rw [← h0]
  unfold powerDiff
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp

private lemma p3_count_int_tuples_dvd (k r P d : ℕ) (hd : 1 ≤ d) (hdP : d ≤ P) :
    (((Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P)).filter
        (fun x => d ∣ (powerDiff k r x).natAbs)).card : ℝ) ≤
      ((2 * (P : ℝ)) ^ (2 ^ r)) * rhoFull k r d := by
  classical
  have hd0 : d ≠ 0 := by omega
  have : NeZero d := ⟨hd0⟩
  let A := (Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P)).filter
    (fun x => d ∣ (powerDiff k r x).natAbs)
  let Z := Finset.univ.filter (fun y : Fin (2 ^ r) → ZMod d =>
    Finset.sum Finset.univ (fun i : Fin (2 ^ r) =>
      if i.1 < 2 ^ (r - 1) then y i ^ k else -(y i ^ k)) = 0)
  let φ : (Fin (2 ^ r) → ℕ) → (Fin (2 ^ r) → ZMod d) := fun x i => (x i : ZMod d)
  have hmaps : ∀ x ∈ A, φ x ∈ Z := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, p3_powerDiff_zmod_zero_of_dvd x hx.2⟩
  have hfiber : ∀ y ∈ Z,
      ((A.filter (fun x => φ x = y)).card : ℝ) ≤ ((2 * (P : ℝ) / (d : ℝ)) ^ (2 ^ r)) := by
    intro y _
    have hsub : A.filter (fun x => φ x = y) ⊆
        Fintype.piFinset (fun i : Fin (2 ^ r) =>
          (Finset.Icc 1 P).filter (fun m : ℕ => (m : ZMod d) = y i)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_filter]
      exact ⟨hx.1.1 i, congrFun hx.2 i⟩
    have hle1 : ((A.filter (fun x => φ x = y)).card : ℝ) ≤
        ((Fintype.piFinset (fun i : Fin (2 ^ r) =>
          (Finset.Icc 1 P).filter (fun m : ℕ => (m : ZMod d) = y i))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at hle1
    push_cast at hle1
    have hcoord : ∀ i : Fin (2 ^ r),
        (((Finset.Icc 1 P).filter (fun m : ℕ => (m : ZMod d) = y i)).card : ℝ) ≤
          2 * (P : ℝ) / (d : ℝ) := by
      intro i
      have h1 := p3_card_Icc_mod_le P d hd (y i)
      have h2 : (1 : ℝ) ≤ (P : ℝ) / (d : ℝ) := by
        rw [one_le_div (by exact_mod_cast (by omega : 0 < d))]
        exact_mod_cast hdP
      have hrew : 2 * (P : ℝ) / (d : ℝ) = (P : ℝ) / (d : ℝ) + (P : ℝ) / (d : ℝ) := by ring
      linarith
    calc
      ((A.filter (fun x => φ x = y)).card : ℝ)
        ≤ Finset.prod Finset.univ (fun i : Fin (2 ^ r) =>
            (((Finset.Icc 1 P).filter (fun m : ℕ => (m : ZMod d) = y i)).card : ℝ)) := hle1
      _ ≤ Finset.prod Finset.univ (fun _ : Fin (2 ^ r) => 2 * (P : ℝ) / (d : ℝ)) :=
          p3_prod_le_prod _ _ _ (fun _ _ => by positivity) (fun i _ => hcoord i)
      _ = (2 * (P : ℝ) / (d : ℝ)) ^ (2 ^ r) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpart : A.card = Finset.sum Z (fun y => (A.filter (fun x => φ x = y)).card) :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hA_le : (A.card : ℝ) ≤ (Z.card : ℝ) * ((2 * (P : ℝ) / (d : ℝ)) ^ (2 ^ r)) := by
    rw [hpart]
    push_cast
    calc
      Finset.sum Z (fun y => ((A.filter (fun x => φ x = y)).card : ℝ))
        ≤ Finset.sum Z (fun _ => (2 * (P : ℝ) / (d : ℝ)) ^ (2 ^ r)) :=
          Finset.sum_le_sum hfiber
      _ = (Z.card : ℝ) * ((2 * (P : ℝ) / (d : ℝ)) ^ (2 ^ r)) := by simp
  have hrho : rhoFull k r d = (Z.card : ℝ) / ((d : ℝ) ^ (2 ^ r)) := by
    unfold rhoFull
    simp [hd0, Z]
  rw [hrho]
  calc
    (A.card : ℝ) ≤ (Z.card : ℝ) * ((2 * (P : ℝ) / (d : ℝ)) ^ (2 ^ r)) := hA_le
    _ = ((2 * (P : ℝ)) ^ (2 ^ r)) * ((Z.card : ℝ) / ((d : ℝ) ^ (2 ^ r))) := by
        rw [div_pow]
        ring

private lemma p3_count_prime_tuples_dvd
    (C_AP : ℝ) (hCAP_pos : 0 < C_AP)
    (hAP : ∀ P d a : ℕ, 3 ≤ P → 1 ≤ d → (d : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) → Nat.Coprime a d →
      (((primeSet P).filter (fun p => Nat.mod p d = Nat.mod a d)).card : ℝ) ≤
        C_AP * (P : ℝ) / ((Nat.totient d : ℝ) * Real.log (P : ℝ)))
    (k r P m : ℕ) (hP : 3 ≤ P) (hm : 1 ≤ m) (hmP : (m : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ)) :
    ((((Fintype.piFinset (fun _ : Fin (2 ^ r) => primeSet P)).filter
        (fun x => (∀ i, (P : ℝ) ^ (1 / 4 : ℝ) < (x i : ℝ)) ∧
          m ∣ (powerDiff k r x).natAbs)).card : ℝ)) ≤
      ((C_AP * (P : ℝ) / Real.log (P : ℝ)) ^ (2 ^ r)) * rhoUnits k r m := by
  classical
  have hm0 : m ≠ 0 := by omega
  have : NeZero m := ⟨hm0⟩
  let A := (Fintype.piFinset (fun _ : Fin (2 ^ r) => primeSet P)).filter
    (fun x => (∀ i, (P : ℝ) ^ (1 / 4 : ℝ) < (x i : ℝ)) ∧ m ∣ (powerDiff k r x).natAbs)
  let Z := Finset.univ.filter (fun y : Fin (2 ^ r) → ZMod m =>
    (∀ i, IsUnit (y i)) ∧
    Finset.sum Finset.univ (fun i : Fin (2 ^ r) =>
      if i.1 < 2 ^ (r - 1) then y i ^ k else -(y i ^ k)) = 0)
  let φ : (Fin (2 ^ r) → ℕ) → (Fin (2 ^ r) → ZMod m) := fun x i => (x i : ZMod m)
  have hmaps : ∀ x ∈ A, φ x ∈ Z := by
    intro x hx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, p3_powerDiff_zmod_zero_of_dvd x hx.2.2⟩
    intro i
    have hpi : Nat.Prime (x i) := (Finset.mem_filter.mp (hx.1 i)).2
    have hgt : m < x i := by
      have hreal : (m : ℝ) < (x i : ℝ) := lt_of_le_of_lt hmP (hx.2.1 i)
      exact_mod_cast hreal
    have hndvd : ¬ x i ∣ m := fun hdvd => by
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hcop : Nat.Coprime (x i) m := (hpi.coprime_iff_not_dvd).mpr hndvd
    exact (ZMod.isUnit_iff_coprime (x i) m).mpr hcop
  have hfiber : ∀ y ∈ Z,
      ((A.filter (fun x => φ x = y)).card : ℝ) ≤
        ((C_AP * (P : ℝ) / ((Nat.totient m : ℝ) * Real.log (P : ℝ))) ^ (2 ^ r)) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    have hsub : A.filter (fun x => φ x = y) ⊆
        Fintype.piFinset (fun i : Fin (2 ^ r) =>
          (primeSet P).filter (fun p => Nat.mod p m = Nat.mod (y i).val m)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_filter]
      refine ⟨hx.1.1 i, ?_⟩
      have hcast : ((x i : ℕ) : ZMod m) = ((y i).val : ZMod m) := by
        simpa [φ] using congrFun hx.2 i
      exact (ZMod.natCast_eq_natCast_iff' (x i) (y i).val m).mp hcast
    have hle1 : ((A.filter (fun x => φ x = y)).card : ℝ) ≤
        ((Fintype.piFinset (fun i : Fin (2 ^ r) =>
          (primeSet P).filter (fun p => Nat.mod p m = Nat.mod (y i).val m))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at hle1
    push_cast at hle1
    have hcoord : ∀ i : Fin (2 ^ r),
        (((primeSet P).filter (fun p => Nat.mod p m = Nat.mod (y i).val m)).card : ℝ) ≤
          C_AP * (P : ℝ) / ((Nat.totient m : ℝ) * Real.log (P : ℝ)) := by
      intro i
      have hunit : IsUnit (((y i).val : ℕ) : ZMod m) := by
        simpa using hy.2.1 i
      have hcop : Nat.Coprime (y i).val m := (ZMod.isUnit_iff_coprime (y i).val m).mp hunit
      exact hAP P m (y i).val hP hm hmP hcop
    calc
      ((A.filter (fun x => φ x = y)).card : ℝ)
        ≤ Finset.prod Finset.univ (fun i : Fin (2 ^ r) =>
            (((primeSet P).filter (fun p => Nat.mod p m = Nat.mod (y i).val m)).card : ℝ)) := hle1
      _ ≤ Finset.prod Finset.univ (fun _ : Fin (2 ^ r) =>
            C_AP * (P : ℝ) / ((Nat.totient m : ℝ) * Real.log (P : ℝ))) :=
          p3_prod_le_prod _ _ _ (fun _ _ => by positivity) (fun i _ => hcoord i)
      _ = (C_AP * (P : ℝ) / ((Nat.totient m : ℝ) * Real.log (P : ℝ))) ^ (2 ^ r) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpart : A.card = Finset.sum Z (fun y => (A.filter (fun x => φ x = y)).card) :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hA_le : (A.card : ℝ) ≤
      (Z.card : ℝ) * ((C_AP * (P : ℝ) / ((Nat.totient m : ℝ) * Real.log (P : ℝ))) ^ (2 ^ r)) := by
    rw [hpart]
    push_cast
    calc
      Finset.sum Z (fun y => ((A.filter (fun x => φ x = y)).card : ℝ))
        ≤ Finset.sum Z (fun _ =>
            (C_AP * (P : ℝ) / ((Nat.totient m : ℝ) * Real.log (P : ℝ))) ^ (2 ^ r)) :=
          Finset.sum_le_sum hfiber
      _ = (Z.card : ℝ) *
            ((C_AP * (P : ℝ) / ((Nat.totient m : ℝ) * Real.log (P : ℝ))) ^ (2 ^ r)) := by simp
  have hrho : rhoUnits k r m = (Z.card : ℝ) / ((Nat.totient m : ℝ) ^ (2 ^ r)) := by
    unfold rhoUnits
    simp [hm0, Z]
  rw [hrho]
  have htot_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hlog_pos : (0 : ℝ) < Real.log (P : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  calc
    (A.card : ℝ)
      ≤ (Z.card : ℝ) *
          ((C_AP * (P : ℝ) / ((Nat.totient m : ℝ) * Real.log (P : ℝ))) ^ (2 ^ r)) := hA_le
    _ = ((C_AP * (P : ℝ) / Real.log (P : ℝ)) ^ (2 ^ r)) *
          ((Z.card : ℝ) / ((Nat.totient m : ℝ) ^ (2 ^ r))) := by
        have hrew : C_AP * (P : ℝ) / ((Nat.totient m : ℝ) * Real.log (P : ℝ)) =
            (C_AP * (P : ℝ) / Real.log (P : ℝ)) / (Nat.totient m : ℝ) := by
          field_simp
        rw [hrew, div_pow]
        ring

/-! ### Section 4: Lemma 7 (Coarse weighted mean over integer tuples) -/

private noncomputable def p3_v : ℝ :=
  (2 : ℝ) ^ ((1 : ℝ) / (648 : ℝ))

private lemma p3_v_gt_one : (1 : ℝ) < p3_v := by
  unfold p3_v
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

private lemma p3_v_pow_162 : p3_v ^ (162 : ℕ) = (2 : ℝ) ^ ((1 : ℝ) / 4) := by
  unfold p3_v
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma p3_v_pow_162_mul (a : ℕ) :
    p3_v ^ (162 * a) = ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ a := by
  rw [pow_mul, p3_v_pow_162]

private lemma p3_prime_pow_decay_half {p a : ℕ} (hp : Nat.Prime p) (_ha : 2 ≤ a) :
    ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ a * ((p : ℝ) ^ (-(max (2 : ℝ) ((a : ℝ) / 2)))) ≤
      (4 : ℝ) / ((p : ℝ) ^ 2) * (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ a) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h2pow : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ a = (2 : ℝ) ^ ((a : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have h2neg : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ a = (2 : ℝ) ^ (-(a : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [h2pow, h2neg]
  by_cases ha4 : a ≤ 4
  · have hmax : max (2 : ℝ) ((a : ℝ) / 2) = 2 := by
      apply max_eq_left
      have : (a : ℝ) ≤ 4 := by exact_mod_cast ha4
      linarith
    rw [hmax]
    have hp_neg2 : (p : ℝ) ^ (-(2 : ℝ)) = 1 / ((p : ℝ) ^ 2) := by
      rw [Real.rpow_neg (le_of_lt hp_pos), Real.rpow_two, one_div]
    rw [hp_neg2]
    have h2le : (2 : ℝ) ^ ((a : ℝ) / 4) ≤ 4 * (2 : ℝ) ^ (-(a : ℝ) / 4) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (a : ℝ) ≤ 4 := by exact_mod_cast ha4
      linarith
    have hinv_nn : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) := by positivity
    calc
      (2 : ℝ) ^ ((a : ℝ) / 4) * (1 / ((p : ℝ) ^ 2))
        ≤ (4 * (2 : ℝ) ^ (-(a : ℝ) / 4)) * (1 / ((p : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right h2le hinv_nn
      _ = 4 / ((p : ℝ) ^ 2) * (2 : ℝ) ^ (-(a : ℝ) / 4) := by ring
  · have ha4' : (4 : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast (by omega : 4 ≤ a)
    have hmax : max (2 : ℝ) ((a : ℝ) / 2) = (a : ℝ) / 2 := by
      apply max_eq_right
      linarith
    rw [hmax]
    have hsplit : (p : ℝ) ^ (-((a : ℝ) / 2)) =
        (1 / ((p : ℝ) ^ 2)) * (p : ℝ) ^ (2 - (a : ℝ) / 2) := by
      have h1 : (1 : ℝ) / ((p : ℝ) ^ 2) = (p : ℝ) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hp_pos), Real.rpow_two, one_div]
      rw [h1, ← Real.rpow_add hp_pos]
      ring_nf
    rw [hsplit]
    have hple : (p : ℝ) ^ (2 - (a : ℝ) / 2) ≤ (2 : ℝ) ^ (2 - (a : ℝ) / 2) := by
      have hexp : 0 ≤ (a : ℝ) / 2 - 2 := by linarith
      have hpos_pow : (2 : ℝ) ^ ((a : ℝ) / 2 - 2) ≤ (p : ℝ) ^ ((a : ℝ) / 2 - 2) :=
        Real.rpow_le_rpow (by norm_num) hp2 hexp
      have hrewrite1 : (p : ℝ) ^ (2 - (a : ℝ) / 2) = ((p : ℝ) ^ ((a : ℝ) / 2 - 2))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hp_pos)]
        ring_nf
      have hrewrite2 : (2 : ℝ) ^ (2 - (a : ℝ) / 2) = ((2 : ℝ) ^ ((a : ℝ) / 2 - 2))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num)]
        ring_nf
      rw [hrewrite1, hrewrite2]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hpos_pow
    have hcomb : (2 : ℝ) ^ ((a : ℝ) / 4) * (2 : ℝ) ^ (2 - (a : ℝ) / 2) =
        4 * (2 : ℝ) ^ (-(a : ℝ) / 4) := by
      rw [← Real.rpow_add (by norm_num)]
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_add (by norm_num)]
      ring_nf
    calc
      (2 : ℝ) ^ ((a : ℝ) / 4) * (1 / ((p : ℝ) ^ 2) * (p : ℝ) ^ (2 - (a : ℝ) / 2))
        = (1 / ((p : ℝ) ^ 2)) * ((2 : ℝ) ^ ((a : ℝ) / 4) * (p : ℝ) ^ (2 - (a : ℝ) / 2)) := by ring
      _ ≤ (1 / ((p : ℝ) ^ 2)) * ((2 : ℝ) ^ ((a : ℝ) / 4) * (2 : ℝ) ^ (2 - (a : ℝ) / 2)) := by
          gcongr
      _ = (1 / ((p : ℝ) ^ 2)) * (4 * (2 : ℝ) ^ (-(a : ℝ) / 4)) := by rw [hcomb]
      _ = 4 / ((p : ℝ) ^ 2) * (2 : ℝ) ^ (-(a : ℝ) / 4) := by ring

private lemma p3_prime_pow_decay_full {p a : ℕ} (hp : Nat.Prime p) (ha : 2 ≤ a) :
    (p : ℝ) ^ (-(a : ℝ)) ≤ (4 : ℝ) / ((p : ℝ) ^ 2) * (((2 : ℝ) ^ (-(1 : ℝ))) ^ a) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsplit : (p : ℝ) ^ (-(a : ℝ)) =
      (1 / ((p : ℝ) ^ 2)) * (p : ℝ) ^ (2 - (a : ℝ)) := by
    have h1 : (1 : ℝ) / ((p : ℝ) ^ 2) = (p : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hp_pos), Real.rpow_two, one_div]
    rw [h1, ← Real.rpow_add hp_pos]
    ring_nf
  rw [hsplit]
  have hple : (p : ℝ) ^ (2 - (a : ℝ)) ≤ (2 : ℝ) ^ (2 - (a : ℝ)) := by
    have hexp : 0 ≤ (a : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    have hpos_pow : (2 : ℝ) ^ ((a : ℝ) - 2) ≤ (p : ℝ) ^ ((a : ℝ) - 2) :=
      Real.rpow_le_rpow (by norm_num) hp2 hexp
    have hrewrite1 : (p : ℝ) ^ (2 - (a : ℝ)) = ((p : ℝ) ^ ((a : ℝ) - 2))⁻¹ := by
      rw [← Real.rpow_neg (le_of_lt hp_pos)]
      ring_nf
    have hrewrite2 : (2 : ℝ) ^ (2 - (a : ℝ)) = ((2 : ℝ) ^ ((a : ℝ) - 2))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num)]
      ring_nf
    rw [hrewrite1, hrewrite2]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hpos_pow
  have h2eq : (2 : ℝ) ^ (2 - (a : ℝ)) = 4 * (((2 : ℝ) ^ (-(1 : ℝ))) ^ a) := by
    have h1 : (2 : ℝ) ^ (2 - (a : ℝ)) = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-(a : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      ring_nf
    rw [h1]
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    have hinv : (2 : ℝ) ^ (-(a : ℝ)) = ((2 : ℝ) ^ (-(1 : ℝ))) ^ a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [h4, hinv]
  calc
    (1 / ((p : ℝ) ^ 2)) * (p : ℝ) ^ (2 - (a : ℝ))
      ≤ (1 / ((p : ℝ) ^ 2)) * (2 : ℝ) ^ (2 - (a : ℝ)) := by gcongr
    _ = (1 / ((p : ℝ) ^ 2)) * (4 * (((2 : ℝ) ^ (-(1 : ℝ))) ^ a)) := by rw [h2eq]
    _ = 4 / ((p : ℝ) ^ 2) * (((2 : ℝ) ^ (-(1 : ℝ))) ^ a) := by ring

private lemma p3_poly_times_rpow_sum_le (H : HypT12) (B_exp : ℝ) (hB : 0 ≤ B_exp) (c : ℝ) (hc : 0 < c) :
    ∃ C_sum : ℝ, 0 < C_sum ∧ ∀ M : ℕ,
      Finset.sum (Finset.Icc 2 M) (fun a => (((a : ℝ) + 1) ^ B_exp) * (((2 : ℝ) ^ (-c)) ^ a)) ≤
        C_sum := by
  have hδ : 0 < c * Real.log 2 / 2 := by
    have := p3_log_two_pos
    positivity
  obtain ⟨K, hK_pos, hK⟩ := H.lemma_1c_poly_le_exp B_exp (c * Real.log 2 / 2) hB hδ
  let q : ℝ := (2 : ℝ) ^ (-(c / 2))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have h1 : (2 : ℝ) ^ (-(c / 2)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simpa using h1
  let C_sum : ℝ := K * Real.exp (c * Real.log 2 / 2) * (1 / (1 - q))
  have hC_pos : 0 < C_sum := by
    have h1q : 0 < 1 - q := by linarith
    positivity
  refine ⟨C_sum, hC_pos, fun M => ?_⟩
  have hterm : ∀ a ∈ Finset.Icc 2 M,
      (((a : ℝ) + 1) ^ B_exp) * (((2 : ℝ) ^ (-c)) ^ a) ≤
        K * Real.exp (c * Real.log 2 / 2) * (q ^ a) := by
    intro a _
    have ha1 : (1 : ℝ) ≤ (a : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
    have hpoly : ((a : ℝ) + 1) ^ B_exp ≤
        K * Real.exp ((c * Real.log 2 / 2) * ((a : ℝ) + 1)) :=
      hK ((a : ℝ) + 1) ha1
    have hexp_split : Real.exp ((c * Real.log 2 / 2) * ((a : ℝ) + 1)) =
        Real.exp (c * Real.log 2 / 2) * ((2 : ℝ) ^ (c / 2)) ^ a := by
      have h1 : (c * Real.log 2 / 2) * ((a : ℝ) + 1) =
          c * Real.log 2 / 2 + (a : ℝ) * (c / 2 * Real.log 2) := by ring
      rw [h1, Real.exp_add]
      congr 1
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
      congr 1
      ring
    have hmul_pow : (((2 : ℝ) ^ (c / 2)) ^ a) * (((2 : ℝ) ^ (-c)) ^ a) = q ^ a := by
      rw [← mul_pow]
      congr 1
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    calc
      (((a : ℝ) + 1) ^ B_exp) * (((2 : ℝ) ^ (-c)) ^ a)
        ≤ (K * (Real.exp (c * Real.log 2 / 2) * (((2 : ℝ) ^ (c / 2)) ^ a))) *
            (((2 : ℝ) ^ (-c)) ^ a) := by
          gcongr
          rw [← hexp_split]
          exact hpoly
      _ = K * Real.exp (c * Real.log 2 / 2) * ((((2 : ℝ) ^ (c / 2)) ^ a) * (((2 : ℝ) ^ (-c)) ^ a)) := by
          ring
      _ = K * Real.exp (c * Real.log 2 / 2) * (q ^ a) := by rw [hmul_pow]
  calc
    Finset.sum (Finset.Icc 2 M) (fun a => (((a : ℝ) + 1) ^ B_exp) * (((2 : ℝ) ^ (-c)) ^ a))
      ≤ Finset.sum (Finset.Icc 2 M) (fun a => K * Real.exp (c * Real.log 2 / 2) * (q ^ a)) :=
        Finset.sum_le_sum hterm
    _ = K * Real.exp (c * Real.log 2 / 2) * Finset.sum (Finset.Icc 2 M) (fun a => q ^ a) := by
        rw [Finset.mul_sum]
    _ ≤ K * Real.exp (c * Real.log 2 / 2) * (1 / (1 - q)) := by
        have hpos : 0 ≤ K * Real.exp (c * Real.log 2 / 2) := by positivity
        exact mul_le_mul_of_nonneg_left (p3_geom_sum_le hq0 hq1 M) hpos

private lemma p3_sum_Icc_one_split (M : ℕ) (f : ℕ → ℝ)
    (h1 : f 1 ≤ B1) (h2 : Finset.sum (Finset.Icc 2 M) f ≤ B2)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) :
    Finset.sum (Finset.Icc 1 M) f ≤ B1 + B2 := by
  by_cases hM : M = 0
  · subst hM
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
    linarith
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 M := by simp
    rw [hsplit, Finset.sum_insert hnot]
    linarith

private noncomputable def p3_c4_162 : ℝ := (4 : ℝ) ^ (162 : ℝ)

private lemma p3_c4_162_pos : (0 : ℝ) < p3_c4_162 :=
  Real.rpow_pos_of_pos (by norm_num) 162

private lemma p3_c4_162_eq : p3_c4_162 = (4 : ℝ) ^ (162 : ℕ) := by
  unfold p3_c4_162
  simp

private lemma p3_pow_162_le_c4 {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    x ^ (162 : ℕ) ≤ p3_c4_162 := by
  rw [p3_c4_162_eq]
  exact pow_le_pow_left₀ hx0 hx4 162

private lemma p3_pow_162_le_rpow486 {x t : ℝ} (hx0 : 0 ≤ x) (ht0 : 0 ≤ t) (h : x ≤ t ^ (3 : ℕ)) :
    x ^ (162 : ℕ) ≤ t ^ (486 : ℝ) := by
  have h1 : x ^ (162 : ℕ) ≤ (t ^ (3 : ℕ)) ^ (162 : ℕ) := pow_le_pow_left₀ hx0 h 162
  have h2 : (t ^ (3 : ℕ)) ^ (162 : ℕ) = t ^ (486 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht0]
    norm_num
  exact le_trans h1 (le_of_eq h2)

private noncomputable def p3_c4v_162 : ℝ := p3_c4_162 * ((2 : ℝ) ^ ((1 : ℝ) / 4))

private lemma p3_c4v_162_pos : (0 : ℝ) < p3_c4v_162 :=
  mul_pos p3_c4_162_pos (Real.rpow_pos_of_pos (by norm_num) _)

private lemma p3_c4v_162_eq : p3_c4v_162 = ((4 : ℝ) * p3_v) ^ (162 : ℕ) := by
  unfold p3_c4v_162
  rw [p3_c4_162_eq, ← p3_v_pow_162, ← mul_pow]

private lemma p3_sum_const_mul_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (c B : ℝ)
    (hc : 0 ≤ c)
    (hfg : ∀ i ∈ s, f i ≤ c * g i)
    (hg : Finset.sum s g ≤ B) :
    Finset.sum s f ≤ c * B := by
  calc
    Finset.sum s f ≤ Finset.sum s (fun i => c * g i) := Finset.sum_le_sum hfg
    _ = c * Finset.sum s g := (Finset.mul_sum s g c).symm
    _ ≤ c * B := mul_le_mul_of_nonneg_left hg hc

private lemma p3_lemma_7 (H : HypT12) :
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧ ∀ k r P : ℕ, ValidKR k r → 8 ≤ P →
      Finset.sum ((Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P)).filter
          (fun x => powerDiff k r x ≠ 0))
        (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ) *
          p3_v ^ (omegaCount (powerDiff k r x).natAbs))
      ≤ K * ((P : ℝ) ^ (2 ^ r)) * (Real.log (P : ℝ)) ^ D := by
  obtain ⟨K0, hK0_pos, hMert⟩ := H.lemma_1a_mertens
  obtain ⟨C_sum7, hC_sum7_pos, hsum7⟩ :=
    p3_poly_times_rpow_sum_le H (487 : ℝ) (by norm_num) (1 / 4 : ℝ) (by norm_num)
  let α7 : ℝ := p3_c4_162 * 2 * 65
  let β7 : ℝ := 260 * C_sum7
  let K7 : ℝ := p3_c4v_162 * (256 : ℝ) * Real.exp (α7 * K0 + β7)
  have h4_162_pos : (0 : ℝ) < p3_c4_162 := p3_c4_162_pos
  have hα7_pos : 0 < α7 := mul_pos (mul_pos h4_162_pos (by norm_num)) (by norm_num)
  have h4v_162_pos : (0 : ℝ) < p3_c4v_162 := p3_c4v_162_pos
  have hK7_pos : 0 < K7 :=
    mul_pos (mul_pos h4v_162_pos (by norm_num)) (Real.exp_pos _)
  refine ⟨α7, K7, hα7_pos, hK7_pos, fun k r P hkr hP => ?_⟩
  obtain ⟨_, _, hr1, hr3, hJ8⟩ := p3_validKR_bounds hkr
  let b := r + 1
  have hb1 : 1 ≤ b := by omega
  have hb4 : b ≤ 4 := by omega
  let M : ℕ := ⌊(P : ℝ) ^ (1 / 16 : ℝ)⌋₊
  let X := (Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P)).filter
    (fun x => powerDiff k r x ≠ 0)
  let w : ℕ → ℝ := fun d => ((tauB b d : ℝ) ^ (162 : ℕ)) * (p3_v ^ (162 * omegaCount d))
  let f : ℕ → ℝ := fun d => w d * rhoFull k r d
  have hv0 : 0 ≤ p3_v := le_of_lt (lt_trans zero_lt_one p3_v_gt_one)
  have hw_nn : ∀ d, 0 ≤ w d := fun d => by positivity
  have hM_le_P : M ≤ P := by
    have h1 : (P : ℝ) ^ (1 / 16 : ℝ) ≤ (P : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ P)) (by norm_num)
    rw [Real.rpow_one] at h1
    exact Nat.floor_le_of_le h1
  have hstep1 : Finset.sum X (fun x =>
      (tauB b (powerDiff k r x).natAbs : ℝ) * p3_v ^ (omegaCount (powerDiff k r x).natAbs)) ≤
      p3_c4v_162 *
        Finset.sum (Finset.Icc 1 M) (fun d =>
          w d * (((Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P)).filter
            (fun x => d ∣ (powerDiff k r x).natAbs)).card : ℝ)) := by
    have hpoint : Finset.sum X (fun x =>
        (tauB b (powerDiff k r x).natAbs : ℝ) * p3_v ^ (omegaCount (powerDiff k r x).natAbs)) ≤
        Finset.sum X (fun x =>
          p3_c4v_162 *
            Finset.sum ((Finset.Icc 1 M).filter (fun d => d ∣ (powerDiff k r x).natAbs)) w) := by
      refine Finset.sum_le_sum (fun x hx => ?_)
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
      have hn1 : 1 ≤ (powerDiff k r x).natAbs :=
        Nat.succ_le_of_lt (Int.natAbs_pos.mpr hx.2)
      have hn5 : (powerDiff k r x).natAbs ≤ P ^ 5 :=
        p3_powerDiff_natAbs_le hkr hP x hx.1
      have h6 := H.lemma_6_divisor_trunc P (powerDiff k r x).natAbs b p3_v
        hP hn1 hn5 hb1 (le_of_lt p3_v_gt_one)
      have hbv : (((b : ℝ) * p3_v) ^ (162 : ℕ)) ≤ p3_c4v_162 := by
        rw [p3_c4v_162_eq]
        gcongr
        exact_mod_cast hb4
      have hsub : (Nat.divisors (powerDiff k r x).natAbs).filter
            (fun d : ℕ => (d : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ)) ⊆
          (Finset.Icc 1 M).filter (fun d => d ∣ (powerDiff k r x).natAbs) := by
        intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.pos_of_dvd_of_pos hd.1.1 (by omega), Nat.le_floor hd.2⟩, hd.1.1⟩
      have hsum_le : Finset.sum ((Nat.divisors (powerDiff k r x).natAbs).filter
            (fun d : ℕ => (d : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ))) w ≤
          Finset.sum ((Finset.Icc 1 M).filter (fun d => d ∣ (powerDiff k r x).natAbs)) w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hw_nn _)
      calc
        (tauB b (powerDiff k r x).natAbs : ℝ) * p3_v ^ (omegaCount (powerDiff k r x).natAbs)
          ≤ (((b : ℝ) * p3_v) ^ (162 : ℕ)) *
              Finset.sum ((Nat.divisors (powerDiff k r x).natAbs).filter
                (fun d : ℕ => (d : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ))) w := h6
        _ ≤ p3_c4v_162 *
              Finset.sum ((Finset.Icc 1 M).filter (fun d => d ∣ (powerDiff k r x).natAbs)) w :=
          mul_le_mul hbv hsum_le (Finset.sum_nonneg (fun _ _ => hw_nn _)) (le_of_lt h4v_162_pos)
    calc
      Finset.sum X (fun x =>
          (tauB b (powerDiff k r x).natAbs : ℝ) * p3_v ^ (omegaCount (powerDiff k r x).natAbs))
        ≤ Finset.sum X (fun x =>
            p3_c4v_162 *
              Finset.sum ((Finset.Icc 1 M).filter (fun d => d ∣ (powerDiff k r x).natAbs)) w) :=
          hpoint
      _ = p3_c4v_162 *
            Finset.sum X (fun x =>
              Finset.sum (Finset.Icc 1 M) (fun d =>
                if d ∣ (powerDiff k r x).natAbs then w d else 0)) := by
          rw [← Finset.mul_sum]
          exact congrArg (p3_c4v_162 * ·)
            (Finset.sum_congr rfl (fun x _ => Finset.sum_filter _ _))
      _ = p3_c4v_162 *
            Finset.sum (Finset.Icc 1 M) (fun d =>
              w d * ((X.filter (fun x => d ∣ (powerDiff k r x).natAbs)).card : ℝ)) := by
          refine congrArg (p3_c4v_162 * ·) ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ p3_c4v_162 *
            Finset.sum (Finset.Icc 1 M) (fun d =>
              w d * (((Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P)).filter
                (fun x => d ∣ (powerDiff k r x).natAbs)).card : ℝ)) := by
          gcongr with d _
          exact Finset.filter_subset _ _
  have hstep2 : Finset.sum (Finset.Icc 1 M) (fun d =>
      w d * (((Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P)).filter
        (fun x => d ∣ (powerDiff k r x).natAbs)).card : ℝ)) ≤
      (256 : ℝ) * ((P : ℝ) ^ (2 ^ r)) * Finset.sum (Finset.Icc 1 M) f := by
    calc
      Finset.sum (Finset.Icc 1 M) (fun d =>
          w d * (((Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P)).filter
            (fun x => d ∣ (powerDiff k r x).natAbs)).card : ℝ))
        ≤ Finset.sum (Finset.Icc 1 M) (fun d =>
            w d * (((2 * (P : ℝ)) ^ (2 ^ r)) * rhoFull k r d)) := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          rw [Finset.mem_Icc] at hd
          have hcnt := p3_count_int_tuples_dvd k r P d hd.1 (le_trans hd.2 hM_le_P)
          exact mul_le_mul_of_nonneg_left hcnt (hw_nn d)
      _ = ((2 : ℝ) ^ (2 ^ r)) * ((P : ℝ) ^ (2 ^ r)) * Finset.sum (Finset.Icc 1 M) f := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [mul_pow]
          ring
      _ ≤ (256 : ℝ) * ((P : ℝ) ^ (2 ^ r)) * Finset.sum (Finset.Icc 1 M) f := by
          have hf_sum_nn : 0 ≤ Finset.sum (Finset.Icc 1 M) f :=
            Finset.sum_nonneg (fun d _ => mul_nonneg (hw_nn d) (H.lemma_4_rho_nonneg k r d).1)
          have h2pow : ((2 : ℝ) ^ (2 ^ r)) ≤ 256 := by
            have h8 : (2 : ℝ) ^ (2 ^ r) ≤ (2 : ℝ) ^ (8 : ℕ) :=
              pow_le_pow_right₀ (by norm_num) hJ8
            norm_num at h8
            exact h8
          gcongr
  have hf1 : f 1 = 1 := by
    dsimp only [f, w]
    rw [p3_tauB_one, p3_omegaCount_one, (H.lemma_4_rho_one k r).1]
    simp
  have hf_nn : ∀ d, 0 ≤ f d := fun d => mul_nonneg (hw_nn d) (H.lemma_4_rho_nonneg k r d).1
  have hf_mul : ∀ m n, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hm hn hcop
    dsimp only [f, w]
    rw [H.lemma_1b_tau_mul b m n hb1 hcop,
        p3_omegaCount_mul (by omega) (by omega),
        (H.lemma_4_rho_mul k r m n hkr hm hn hcop).1]
    push_cast
    rw [mul_pow, mul_add, pow_add]
    ring
  have hlocal : ∀ p ∈ primeSet M,
      Finset.sum (Finset.Icc 1 M) (fun a => f (p ^ a)) ≤ α7 / (p : ℝ) + β7 / ((p : ℝ) ^ 2) := by
    intro p hpS
    have hp : Nat.Prime p := (Finset.mem_filter.mp hpS).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hJ_real : (8 * ((2 ^ r : ℕ) : ℝ) + 1) ≤ 65 := by
      have : ((2 ^ r : ℕ) : ℝ) ≤ 8 := by exact_mod_cast hJ8
      linarith
    have h1 : f (p ^ 1) ≤ α7 / (p : ℝ) := by
      rw [pow_one]
      dsimp only [f, w]
      have htau : (tauB b p : ℝ) ≤ 4 := by
        have ht1 := (H.lemma_1b_tau_prime_pow b p 1 hb1 hp).1
        rw [pow_one, pow_one] at ht1
        have : tauB b p ≤ 4 := le_trans ht1 hb4
        exact_mod_cast this
      have htau_pow : (tauB b p : ℝ) ^ (162 : ℕ) ≤ p3_c4_162 :=
        p3_pow_162_le_c4 (by positivity) htau
      have hv1 : p3_v ^ (162 * omegaCount p) ≤ 2 := by
        have hom : omegaCount p = 1 := by
          simpa using p3_omegaCount_prime_pow hp 1
        rw [hom, mul_one, p3_v_pow_162]
        calc
          (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := by norm_num
      have hrho1 : rhoFull k r p ≤ 65 / (p : ℝ) := by
        have h5 := (H.lemma_5_rho_prime_pow k r p 1 hkr hp (by omega)).2.2.1 rfl
        exact le_trans h5 (div_le_div_of_nonneg_right hJ_real (le_of_lt hp_pos))
      have hrho_nn : 0 ≤ rhoFull k r p := (H.lemma_4_rho_nonneg k r p).1
      calc
        ((tauB b p : ℝ) ^ (162 : ℕ)) * p3_v ^ (162 * omegaCount p) * rhoFull k r p
          ≤ p3_c4_162 * 2 * (65 / (p : ℝ)) := by gcongr
        _ = α7 / (p : ℝ) := by dsimp only [α7]; ring
    have h2 : Finset.sum (Finset.Icc 2 M) (fun a => f (p ^ a)) ≤ β7 / ((p : ℝ) ^ 2) := by
      have hterm : ∀ a ∈ Finset.Icc 2 M,
          f (p ^ a) ≤ (260 / ((p : ℝ) ^ 2)) *
            ((((a : ℝ) + 1) ^ (487 : ℝ)) * (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ a)) := by
        intro a ha
        rw [Finset.mem_Icc] at ha
        dsimp only [f, w]
        rw [p3_omegaCount_prime_pow hp a, p3_v_pow_162_mul a]
        have htau : (tauB b (p ^ a) : ℝ) ≤ ((a : ℝ) + 1) ^ (3 : ℕ) := by
          have ht2 := (H.lemma_1b_tau_prime_pow b p a hb1 hp).2
          have ht3 : (a + 1) ^ (b - 1) ≤ (a + 1) ^ 3 :=
            Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast le_trans ht2 ht3
        have ht_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
        have htau_pow : (tauB b (p ^ a) : ℝ) ^ (162 : ℕ) ≤ ((a : ℝ) + 1) ^ (486 : ℝ) :=
          p3_pow_162_le_rpow486 (by positivity) (le_of_lt ht_pos) htau
        have hrho2 : rhoFull k r (p ^ a) ≤
            65 * ((a : ℝ) + 1) * ((p : ℝ) ^ (-(max (2 : ℝ) ((a : ℝ) / 2)))) := by
          have h5 := (H.lemma_5_rho_prime_pow k r p a hkr hp (by omega)).2.2.2 ha.1
          calc
            rhoFull k r (p ^ a)
              ≤ (8 * ((2 ^ r : ℕ) : ℝ) + 1) * ((a : ℝ) + 1) *
                  ((p : ℝ) ^ (-(max (2 : ℝ) ((a : ℝ) / 2)))) := h5
            _ ≤ 65 * ((a : ℝ) + 1) * ((p : ℝ) ^ (-(max (2 : ℝ) ((a : ℝ) / 2)))) := by gcongr
        have hdec := p3_prime_pow_decay_half hp ha.1
        have hrho_nn : 0 ≤ rhoFull k r (p ^ a) := (H.lemma_4_rho_nonneg k r (p ^ a)).1
        have hrpow_step : ((a : ℝ) + 1) ^ (486 : ℝ) * ((a : ℝ) + 1) = ((a : ℝ) + 1) ^ (487 : ℝ) := by
          rw [← Real.rpow_add_one (ne_of_gt ht_pos)]
          norm_num
        calc
          ((tauB b (p ^ a) : ℝ) ^ (162 : ℕ)) * (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ a) * rhoFull k r (p ^ a)
            ≤ (((a : ℝ) + 1) ^ (486 : ℝ)) * (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ a) *
                (65 * ((a : ℝ) + 1) * ((p : ℝ) ^ (-(max (2 : ℝ) ((a : ℝ) / 2))))) := by gcongr
          _ = 65 * (((a : ℝ) + 1) ^ (486 : ℝ) * ((a : ℝ) + 1)) *
                ((((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ a) * ((p : ℝ) ^ (-(max (2 : ℝ) ((a : ℝ) / 2))))) := by
              ring
          _ = 65 * (((a : ℝ) + 1) ^ (487 : ℝ)) *
                ((((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ a) * ((p : ℝ) ^ (-(max (2 : ℝ) ((a : ℝ) / 2))))) := by
              rw [hrpow_step]
          _ ≤ 65 * (((a : ℝ) + 1) ^ (487 : ℝ)) *
                ((4 : ℝ) / ((p : ℝ) ^ 2) * (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ a)) := by
              exact mul_le_mul_of_nonneg_left hdec (by positivity)
          _ = (260 / ((p : ℝ) ^ 2)) *
                ((((a : ℝ) + 1) ^ (487 : ℝ)) * (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ a)) := by ring
      have hsum_le : Finset.sum (Finset.Icc 2 M) (fun a => f (p ^ a)) ≤
          (260 / ((p : ℝ) ^ 2)) * C_sum7 :=
        p3_sum_const_mul_le (Finset.Icc 2 M) (fun a => f (p ^ a))
          (fun a => (((a : ℝ) + 1) ^ (487 : ℝ)) * (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ a))
          (260 / ((p : ℝ) ^ 2)) C_sum7 (by positivity) hterm (hsum7 M)
      calc
        Finset.sum (Finset.Icc 2 M) (fun a => f (p ^ a)) ≤ (260 / ((p : ℝ) ^ 2)) * C_sum7 := hsum_le
        _ = β7 / ((p : ℝ) ^ 2) := by dsimp only [β7]; ring
    exact p3_sum_Icc_one_split M (fun a => f (p ^ a)) h1 h2
      (div_nonneg (le_of_lt hα7_pos) (le_of_lt hp_pos)) (by positivity)
  have heuler : Finset.sum (Finset.Icc 1 M) f ≤
      Real.exp (α7 * K0 + β7) * (Real.log (P : ℝ)) ^ α7 := by
    have hD_pf : ∀ d ∈ Finset.Icc 1 M, ∀ p ∈ d.primeFactors, p ∈ primeSet M := by
      intro d hd p hp
      rw [Finset.mem_Icc] at hd
      rw [Nat.mem_primeFactors] at hp
      unfold primeSet
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.1.one_lt.le, le_trans (Nat.le_of_dvd (by omega) hp.2.1) hd.2⟩, hp.1⟩
    have hE := p3_exp_euler_bound f hf1 hf_nn hf_mul M (primeSet M)
      (fun p hp => (Finset.mem_filter.mp hp).2) (Finset.Icc 1 M)
      (fun d hd => Finset.mem_Icc.mp hd) hD_pf α7 β7 hlocal
    have hinv_p : Finset.sum (primeSet M) (fun p => (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log (P : ℝ)) + K0 := by
      have hsub : primeSet M ⊆ primeSet P := by
        intro p hp
        unfold primeSet at hp ⊢
        rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨hp.1.1, le_trans hp.1.2 hM_le_P⟩, hp.2⟩
      have hmertP := hMert (P : ℝ) (by exact_mod_cast (by omega : 3 ≤ P))
      rw [Nat.floor_natCast] at hmertP
      have hupper := (abs_sub_le_iff.mp hmertP).1
      calc
        Finset.sum (primeSet M) (fun p => (1 : ℝ) / (p : ℝ))
          ≤ Finset.sum (primeSet P) (fun p => (1 : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ Real.log (Real.log (P : ℝ)) + K0 := by
            unfold primeSet
            linarith
    have hinv_sq : Finset.sum (primeSet M) (fun p => (1 : ℝ) / ((p : ℝ) ^ 2)) ≤ 1 :=
      p3_sum_inv_sq_le_one (primeSet M) (fun p hp => (Finset.mem_filter.mp hp).2.two_le)
    have hlogP_pos : (0 : ℝ) < Real.log (P : ℝ) := lt_trans zero_lt_one (p3_one_lt_log_of_ge_eight hP)
    calc
      Finset.sum (Finset.Icc 1 M) f
        ≤ Real.exp (α7 * Finset.sum (primeSet M) (fun p => (1 : ℝ) / (p : ℝ)) +
            β7 * Finset.sum (primeSet M) (fun p => (1 : ℝ) / ((p : ℝ) ^ 2))) := hE
      _ ≤ Real.exp (α7 * (Real.log (Real.log (P : ℝ)) + K0) + β7 * 1) := by
          refine Real.exp_le_exp.mpr ?_
          have hβ7_nn : 0 ≤ β7 := by positivity
          exact add_le_add
            (mul_le_mul_of_nonneg_left hinv_p (le_of_lt hα7_pos))
            (mul_le_mul_of_nonneg_left hinv_sq hβ7_nn)
      _ = Real.exp (α7 * K0 + β7) * Real.exp (Real.log (Real.log (P : ℝ)) * α7) := by
          rw [← Real.exp_add]
          exact congrArg Real.exp (by ring)
      _ = Real.exp (α7 * K0 + β7) * (Real.log (P : ℝ)) ^ α7 := by
          rw [← Real.rpow_def_of_pos hlogP_pos]
  calc
    Finset.sum X (fun x =>
        (tauB b (powerDiff k r x).natAbs : ℝ) * p3_v ^ (omegaCount (powerDiff k r x).natAbs))
      ≤ p3_c4v_162 *
          Finset.sum (Finset.Icc 1 M) (fun d =>
            w d * (((Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P)).filter
              (fun x => d ∣ (powerDiff k r x).natAbs)).card : ℝ)) := hstep1
    _ ≤ p3_c4v_162 *
          ((256 : ℝ) * ((P : ℝ) ^ (2 ^ r)) * Finset.sum (Finset.Icc 1 M) f) :=
        mul_le_mul_of_nonneg_left hstep2 (le_of_lt h4v_162_pos)
    _ ≤ p3_c4v_162 *
          ((256 : ℝ) * ((P : ℝ) ^ (2 ^ r)) * (Real.exp (α7 * K0 + β7) * (Real.log (P : ℝ)) ^ α7)) := by
        gcongr
    _ = K7 * ((P : ℝ) ^ (2 ^ r)) * (Real.log (P : ℝ)) ^ α7 := by
        dsimp only [K7]
        ring

/-! ### Section 5: Smooth/rough decomposition and Lemma 8 -/

private def p3_smoothPart (Y n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p => p ≤ Y)).prod (fun p => p ^ (n.factorization p))

private def p3_roughPart (Y n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p => Y < p)).prod (fun p => p ^ (n.factorization p))

private lemma p3_smooth_pos (Y n : ℕ) : 1 ≤ p3_smoothPart Y n := by
  unfold p3_smoothPart
  refine Finset.one_le_prod (fun p hp => ?_)
  rw [Finset.mem_filter] at hp
  exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp.1).pos

private lemma p3_rough_pos (Y n : ℕ) : 1 ≤ p3_roughPart Y n := by
  unfold p3_roughPart
  refine Finset.one_le_prod (fun p hp => ?_)
  rw [Finset.mem_filter] at hp
  exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp.1).pos

private lemma p3_smooth_mul_rough {Y n : ℕ} (hn : n ≠ 0) :
    p3_smoothPart Y n * p3_roughPart Y n = n := by
  unfold p3_smoothPart p3_roughPart
  have hnot : (n.primeFactors.filter (fun p => Y < p)) =
      (n.primeFactors.filter (fun p => ¬ p ≤ Y)) := by
    refine Finset.filter_congr (fun p _ => by omega)
  rw [hnot, Finset.prod_filter_mul_prod_filter_not]
  exact p3_prod_primeFactors_pow hn

private lemma p3_prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p)
    (s : Finset ℕ) (g : ℕ → ℕ) (hdvd : p ∣ s.prod g) :
    ∃ q ∈ s, p ∣ g q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty] at hdvd
      exact absurd (Nat.le_of_dvd zero_lt_one hdvd) (by have := hp.two_le; omega)
  | insert a t ha ih =>
      rw [Finset.prod_insert ha] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a t, h1⟩
      · obtain ⟨q, hq, hq_dvd⟩ := ih h2
        exact ⟨q, Finset.mem_insert_of_mem hq, hq_dvd⟩

private lemma p3_smooth_primeFactors {Y n p : ℕ} (hp : p ∈ (p3_smoothPart Y n).primeFactors) :
    p ≤ Y := by
  rw [Nat.mem_primeFactors] at hp
  have hdvd : p ∣ (n.primeFactors.filter (fun q => q ≤ Y)).prod (fun q => q ^ (n.factorization q)) :=
    hp.2.1
  obtain ⟨q, hq, hpq⟩ := p3_prime_dvd_finset_prod hp.1 _ _ hdvd
  rw [Finset.mem_filter] at hq
  have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq.1
  have hp_dvd_q : p ∣ q := hp.1.dvd_of_dvd_pow hpq
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp.1 hq_prime).mp hp_dvd_q
  omega

private lemma p3_rough_primeFactors {Y n p : ℕ} (hp : p ∈ (p3_roughPart Y n).primeFactors) :
    Y < p := by
  rw [Nat.mem_primeFactors] at hp
  have hdvd : p ∣ (n.primeFactors.filter (fun q => Y < q)).prod (fun q => q ^ (n.factorization q)) :=
    hp.2.1
  obtain ⟨q, hq, hpq⟩ := p3_prime_dvd_finset_prod hp.1 _ _ hdvd
  rw [Finset.mem_filter] at hq
  have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq.1
  have hp_dvd_q : p ∣ q := hp.1.dvd_of_dvd_pow hpq
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp.1 hq_prime).mp hp_dvd_q
  omega

private lemma p3_smooth_coprime_rough (Y n : ℕ) :
    Nat.Coprime (p3_smoothPart Y n) (p3_roughPart Y n) := by
  refine Nat.coprime_of_dvd (fun p hp hsm hro => ?_)
  have hsm_pos : p3_smoothPart Y n ≠ 0 := by have := p3_smooth_pos Y n; omega
  have hro_pos : p3_roughPart Y n ≠ 0 := by have := p3_rough_pos Y n; omega
  have h1 : p ≤ Y := p3_smooth_primeFactors (Nat.mem_primeFactors.mpr ⟨hp, hsm, hsm_pos⟩)
  have h2 : Y < p := p3_rough_primeFactors (Nat.mem_primeFactors.mpr ⟨hp, hro, hro_pos⟩)
  omega

private lemma p3_list_prod_le_pow {l : List ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (hl : ∀ p ∈ l, (p : ℝ) ≤ Y) : (l.prod : ℝ) ≤ Y ^ l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.prod_cons, List.length_cons, Nat.cast_mul, pow_succ']
      have ha : (a : ℝ) ≤ Y := hl a List.mem_cons_self
      have htl : (tl.prod : ℝ) ≤ Y ^ tl.length :=
        ih (fun p hp => hl p (List.mem_cons_of_mem a hp))
      exact mul_le_mul ha htl (by positivity) hY

private lemma p3_smooth_le_pow_omega {Y_nat n : ℕ} {Y : ℝ} (hn : 1 ≤ n)
    (hY : 1 ≤ Y) (hYnat : (Y_nat : ℝ) ≤ Y) :
    (p3_smoothPart Y_nat n : ℝ) ≤ Y ^ (omegaCount n) := by
  let s := p3_smoothPart Y_nat n
  let t := p3_roughPart Y_nat n
  have hs_pos : 1 ≤ s := p3_smooth_pos Y_nat n
  have ht_pos : 1 ≤ t := p3_rough_pos Y_nat n
  have hs0 : s ≠ 0 := by omega
  have ht0 : t ≠ 0 := by omega
  have hmul : s * t = n := p3_smooth_mul_rough (by omega)
  have hom_le : omegaCount s ≤ omegaCount n := by
    rw [← hmul, p3_omegaCount_mul hs0 ht0]
    omega
  have hlist_prod : s.primeFactorsList.prod = s := Nat.prod_primeFactorsList hs0
  have hlist_le : ∀ p ∈ s.primeFactorsList, (p : ℝ) ≤ Y := by
    intro p hp
    have hpmem : p ∈ s.primeFactors := by
      have hp' := (Nat.mem_primeFactorsList hs0).mp hp
      exact Nat.mem_primeFactors.mpr ⟨hp'.1, hp'.2, hs0⟩
    have hle_nat : p ≤ Y_nat := p3_smooth_primeFactors hpmem
    exact le_trans (by exact_mod_cast hle_nat) hYnat
  have hs_le : (s : ℝ) ≤ Y ^ (omegaCount s) := by
    unfold omegaCount
    nth_rw 1 [← hlist_prod]
    exact p3_list_prod_le_pow (by linarith) hlist_le
  exact le_trans hs_le (pow_le_pow_right₀ hY hom_le)

private noncomputable def p3_Y (B0 : ℝ) (P : ℕ) : ℝ :=
  Real.exp (Real.log (P : ℝ) / (B0 * Real.log (Real.log (P : ℝ))))

private lemma p3_threshold_exists (H : HypT12) (B0 : ℝ) (hB0 : 0 < B0) :
    ∃ P0 : ℕ, 81 ≤ P0 ∧ ∀ P : ℕ, P0 ≤ P →
      1 ≤ Real.log (Real.log (P : ℝ)) ∧
      3 ≤ p3_Y B0 P ∧
      p3_Y B0 P ≤ (P : ℝ) ^ (1 / 16 : ℝ) := by
  obtain ⟨K_lin, hK_pos, hK⟩ := H.lemma_1c_poly_le_exp 1 (1 / 2 : ℝ) (by norm_num) (by norm_num)
  let C1 : ℝ := max 1 (B0 * Real.log 3 * K_lin)
  let T0 : ℝ := max 1 (max (16 / B0) (2 * Real.log C1))
  let P0 : ℕ := max 81 ⌈Real.exp (Real.exp T0)⌉₊
  refine ⟨P0, le_max_left _ _, fun P hP => ?_⟩
  have hP81 : 81 ≤ P := le_trans (le_max_left _ _) hP
  have hP_ge_exp : Real.exp (Real.exp T0) ≤ (P : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hP)
  have hlogP_ge : Real.exp T0 ≤ Real.log (P : ℝ) := by
    calc
      Real.exp T0 = Real.log (Real.exp (Real.exp T0)) := (Real.log_exp _).symm
      _ ≤ Real.log (P : ℝ) := Real.log_le_log (Real.exp_pos _) hP_ge_exp
  have hloglogP_ge : T0 ≤ Real.log (Real.log (P : ℝ)) := by
    calc
      T0 = Real.log (Real.exp T0) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.log (P : ℝ)) := Real.log_le_log (Real.exp_pos _) hlogP_ge
  let t := Real.log (Real.log (P : ℝ))
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) hloglogP_ge
  have ht_pos : 0 < t := by linarith
  have hlogP_pos : 0 < Real.log (P : ℝ) := lt_of_lt_of_le (Real.exp_pos T0) hlogP_ge
  have hlogP_eq : Real.log (P : ℝ) = Real.exp t := (Real.exp_log hlogP_pos).symm
  have hY_lo : 3 ≤ p3_Y B0 P := by
    unfold p3_Y
    have hlog3_le : Real.log 3 ≤ Real.log (P : ℝ) / (B0 * t) := by
      rw [le_div_iff₀ (mul_pos hB0 ht_pos)]
      have hlin : t ≤ K_lin * Real.exp (t / 2) := by
        have h1 := hK t ht1
        rw [Real.rpow_one] at h1
        have hrew : (1 / 2 : ℝ) * t = t / 2 := by ring
        rw [hrew] at h1
        exact h1
      have ht_C1 : 2 * Real.log C1 ≤ t :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hloglogP_ge
      have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hexp_half : C1 ≤ Real.exp (t / 2) := by
        calc
          C1 = Real.exp (Real.log C1) := (Real.exp_log hC1_pos).symm
          _ ≤ Real.exp (t / 2) := Real.exp_le_exp.mpr (by linarith)
      have hC1_ge : B0 * Real.log 3 * K_lin ≤ C1 := le_max_right _ _
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      calc
        Real.log 3 * (B0 * t) = B0 * Real.log 3 * t := by ring
        _ ≤ B0 * Real.log 3 * (K_lin * Real.exp (t / 2)) := by
            have hnn : 0 ≤ B0 * Real.log 3 := mul_nonneg (le_of_lt hB0) hlog3_nn
            exact mul_le_mul_of_nonneg_left hlin hnn
        _ = (B0 * Real.log 3 * K_lin) * Real.exp (t / 2) := by ring
        _ ≤ C1 * Real.exp (t / 2) :=
            mul_le_mul_of_nonneg_right hC1_ge (le_of_lt (Real.exp_pos _))
        _ ≤ Real.exp (t / 2) * Real.exp (t / 2) :=
            mul_le_mul_of_nonneg_right hexp_half (le_of_lt (Real.exp_pos _))
        _ = Real.exp t := by rw [← Real.exp_add]; ring_nf
        _ = Real.log (P : ℝ) := hlogP_eq.symm
    calc
      (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log (P : ℝ) / (B0 * t)) := Real.exp_le_exp.mpr hlog3_le
  have hY_hi : p3_Y B0 P ≤ (P : ℝ) ^ (1 / 16 : ℝ) := by
    unfold p3_Y
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    rw [Real.rpow_def_of_pos hP_pos]
    refine Real.exp_le_exp.mpr ?_
    have ht_16 : 16 / B0 ≤ t :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hloglogP_ge
    have hB0t : 16 ≤ B0 * t := by
      have := mul_le_mul_of_nonneg_left ht_16 (le_of_lt hB0)
      have hne : B0 ≠ 0 := ne_of_gt hB0
      field_simp at this
      linarith
    have hdiv : Real.log (P : ℝ) / (B0 * t) ≤ Real.log (P : ℝ) / 16 :=
      div_le_div_of_nonneg_left (le_of_lt hlogP_pos) (by norm_num) hB0t
    linarith
  exact ⟨ht1, hY_lo, hY_hi⟩

private lemma p3_lemma_8 (H : HypT12) :
    ∃ (B0 K8 : ℝ) (P0 : ℕ), 0 < B0 ∧ 0 < K8 ∧ 81 ≤ P0 ∧
      (∀ P : ℕ, P0 ≤ P →
        1 ≤ Real.log (Real.log (P : ℝ)) ∧
        3 ≤ p3_Y B0 P ∧
        p3_Y B0 P ≤ (P : ℝ) ^ (1 / 16 : ℝ)) ∧
      (∀ k r P : ℕ, ValidKR k r → P0 ≤ P →
        Finset.sum ((Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P)).filter
            (fun x => powerDiff k r x ≠ 0 ∧
              (P : ℝ) ^ (1 / 16 : ℝ) < (p3_smoothPart ⌊p3_Y B0 P⌋₊ (powerDiff k r x).natAbs : ℝ)))
          (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ))
        ≤ K8 * ((P : ℝ) ^ (2 ^ r))) := by
  obtain ⟨D, K7, hD_pos, hK7_pos, h7⟩ := p3_lemma_7 H
  have hlogv_pos : 0 < Real.log p3_v := Real.log_pos p3_v_gt_one
  let B0 : ℝ := 16 * (D + 2) / Real.log p3_v
  have hB0_pos : 0 < B0 := by positivity
  obtain ⟨P0, hP0_81, hthr⟩ := p3_threshold_exists H B0 hB0_pos
  refine ⟨B0, K7, P0, hB0_pos, hK7_pos, hP0_81, hthr, fun k r P hkr hP => ?_⟩
  have hP8 : 8 ≤ P := by omega
  obtain ⟨ht1, hY3, hYhi⟩ := hthr P hP
  let Y := p3_Y B0 P
  let Y_nat := ⌊Y⌋₊
  have hlogP_pos : 0 < Real.log (P : ℝ) := lt_trans zero_lt_one (p3_one_lt_log_of_ge_eight hP8)
  have hlogY : Real.log Y = Real.log (P : ℝ) / (B0 * Real.log (Real.log (P : ℝ))) :=
    Real.log_exp _
  have hpow_ge : ∀ n : ℕ, 1 ≤ n → (P : ℝ) ^ (1 / 16 : ℝ) < (p3_smoothPart Y_nat n : ℝ) →
      (Real.log (P : ℝ)) ^ D ≤ p3_v ^ (omegaCount n) := by
    intro n hn hgt
    have hsm_le : (p3_smoothPart Y_nat n : ℝ) ≤ Y ^ (omegaCount n) :=
      p3_smooth_le_pow_omega hn (by linarith) (Nat.floor_le (by linarith))
    have hchain : (P : ℝ) ^ (1 / 16 : ℝ) < Y ^ (omegaCount n) := lt_of_lt_of_le hgt hsm_le
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hlog_lt : Real.log ((P : ℝ) ^ (1 / 16 : ℝ)) < Real.log (Y ^ (omegaCount n)) :=
      Real.log_lt_log (Real.rpow_pos_of_pos hP_pos _) hchain
    rw [Real.log_rpow hP_pos, Real.log_pow, hlogY] at hlog_lt
    have hdenom_pos : 0 < B0 * Real.log (Real.log (P : ℝ)) := by positivity
    have hom_gt : (B0 / 16) * Real.log (Real.log (P : ℝ)) < (omegaCount n : ℝ) := by
      have hmul : (1 / 16 : ℝ) * Real.log (P : ℝ) * (B0 * Real.log (Real.log (P : ℝ))) <
          (omegaCount n : ℝ) * Real.log (P : ℝ) := by
        have h1 := (lt_div_iff₀ hdenom_pos).mp (by
          calc
            (1 / 16 : ℝ) * Real.log (P : ℝ) < (omegaCount n : ℝ) * (Real.log (P : ℝ) / (B0 * Real.log (Real.log (P : ℝ)))) := hlog_lt
            _ = ((omegaCount n : ℝ) * Real.log (P : ℝ)) / (B0 * Real.log (Real.log (P : ℝ))) := by ring)
        exact h1
      have hcancel : (1 / 16 : ℝ) * (B0 * Real.log (Real.log (P : ℝ))) < (omegaCount n : ℝ) := by
        nlinarith
      linarith
    have hD_le : D * Real.log (Real.log (P : ℝ)) ≤ (omegaCount n : ℝ) * Real.log p3_v := by
      have hB0_eq : (B0 / 16) * Real.log p3_v = D + 2 := by
        dsimp only [B0]
        field_simp
      have hmul := mul_lt_mul_of_pos_right hom_gt hlogv_pos
      have hrewrite : (B0 / 16) * Real.log (Real.log (P : ℝ)) * Real.log p3_v =
          (D + 2) * Real.log (Real.log (P : ℝ)) := by
        calc
          (B0 / 16) * Real.log (Real.log (P : ℝ)) * Real.log p3_v
            = ((B0 / 16) * Real.log p3_v) * Real.log (Real.log (P : ℝ)) := by ring
          _ = (D + 2) * Real.log (Real.log (P : ℝ)) := by rw [hB0_eq]
      rw [hrewrite] at hmul
      linarith
    rw [Real.rpow_def_of_pos hlogP_pos]
    have hv_pow_eq : p3_v ^ (omegaCount n) = Real.exp ((omegaCount n : ℝ) * Real.log p3_v) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (lt_trans zero_lt_one p3_v_gt_one)]
      ring_nf
    rw [hv_pow_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlogD_pos : 0 < (Real.log (P : ℝ)) ^ D := Real.rpow_pos_of_pos hlogP_pos D
  let S_big := (Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P)).filter
    (fun x => powerDiff k r x ≠ 0 ∧ (P : ℝ) ^ (1 / 16 : ℝ) < (p3_smoothPart Y_nat (powerDiff k r x).natAbs : ℝ))
  let S_all := (Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P)).filter
    (fun x => powerDiff k r x ≠ 0)
  have hsub : S_big ⊆ S_all := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  have hmul_le : (Real.log (P : ℝ)) ^ D *
      Finset.sum S_big (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ)) ≤
      K7 * ((P : ℝ) ^ (2 ^ r)) * (Real.log (P : ℝ)) ^ D := by
    rw [Finset.mul_sum]
    calc
      Finset.sum S_big (fun x =>
          (Real.log (P : ℝ)) ^ D * (tauB (r + 1) (powerDiff k r x).natAbs : ℝ))
        ≤ Finset.sum S_big (fun x =>
            (tauB (r + 1) (powerDiff k r x).natAbs : ℝ) *
              p3_v ^ (omegaCount (powerDiff k r x).natAbs)) := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          rw [Finset.mem_filter] at hx
          have hn1 : 1 ≤ (powerDiff k r x).natAbs :=
            Nat.succ_le_of_lt (Int.natAbs_pos.mpr hx.2.1)
          have hge := hpow_ge (powerDiff k r x).natAbs hn1 hx.2.2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hge (by positivity)
      _ ≤ Finset.sum S_all (fun x =>
            (tauB (r + 1) (powerDiff k r x).natAbs : ℝ) *
              p3_v ^ (omegaCount (powerDiff k r x).natAbs)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by
            have hv0 : 0 ≤ p3_v := le_of_lt (lt_trans zero_lt_one p3_v_gt_one)
            positivity)
      _ ≤ K7 * ((P : ℝ) ^ (2 ^ r)) * (Real.log (P : ℝ)) ^ D := h7 k r P hkr hP8
  exact le_of_mul_le_mul_right (by linarith) hlogD_pos

/-! ### Section 6: Lemma 9 (Prime tuple truncated divisor mean) -/

private lemma p3_smooth_euler (H : HypT12) :
    ∃ C_sm : ℝ, 0 < C_sm ∧ ∀ k r P Y_nat : ℕ, ValidKR k r → 8 ≤ P → Y_nat ≤ P →
      let M := ⌊(P : ℝ) ^ (1 / 16 : ℝ)⌋₊
      let D_sm := (Finset.Icc 1 M).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ Y_nat)
      Finset.sum D_sm (fun d => (tauB r d : ℝ) * rhoUnits k r d) ≤
        C_sm * (Real.log (P : ℝ)) ^ (if r = 1 then k else r) := by
  obtain ⟨K0, hK0_pos, hMert⟩ := H.lemma_1a_mertens
  obtain ⟨C4, hC4_pos, hrho_p⟩ := H.lemma_4_rho_units_prime
  obtain ⟨C_sum_sm, hC_sum_sm_pos, hsum_sm⟩ :=
    p3_poly_times_rpow_sum_le H (2 : ℝ) (by norm_num) (1 : ℝ) (by norm_num)
  let β_sm : ℝ := max 8 (3 * C4) + 64 * C_sum_sm
  let C_sm : ℝ := Real.exp (4 * K0 + β_sm)
  refine ⟨C_sm, Real.exp_pos _, fun k r P Y_nat hkr hP hYP => ?_⟩
  obtain ⟨hk3, hk4, hr1, hr3, _⟩ := p3_validKR_bounds hkr
  let M := ⌊(P : ℝ) ^ (1 / 16 : ℝ)⌋₊
  let D_sm := (Finset.Icc 1 M).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ Y_nat)
  let g : ℕ → ℝ := fun d => (tauB r d : ℝ) * rhoUnits k r d
  let σ : ℕ := if r = 1 then k else r
  have hσ_le4 : (σ : ℝ) ≤ 4 := by
    dsimp only [σ]
    split_ifs <;> exact_mod_cast (by omega)
  have hg1 : g 1 = 1 := by
    dsimp only [g]
    rw [p3_tauB_one, (H.lemma_4_rho_one k r).2]
    simp
  have hg_nn : ∀ d, 0 ≤ g d := fun d =>
    mul_nonneg (Nat.cast_nonneg _) (H.lemma_4_rho_nonneg k r d).2
  have hg_mul : ∀ m n, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → g (m * n) = g m * g n := by
    intro m n hm hn hcop
    dsimp only [g]
    rw [H.lemma_1b_tau_mul r m n hr1 hcop, (H.lemma_4_rho_mul k r m n hkr hm hn hcop).2]
    push_cast
    ring
  have hlocal : ∀ p ∈ primeSet Y_nat,
      Finset.sum (Finset.Icc 1 M) (fun a => g (p ^ a)) ≤
        (σ : ℝ) / (p : ℝ) + β_sm / ((p : ℝ) ^ 2) := by
    intro p hpS
    have hp : Nat.Prime p := (Finset.mem_filter.mp hpS).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have h1 : g (p ^ 1) ≤ (σ : ℝ) / (p : ℝ) + max 8 (3 * C4) / ((p : ℝ) ^ 2) := by
      rw [pow_one]
      dsimp only [g]
      have htaup : (tauB r p : ℝ) ≤ (r : ℝ) := by
        have ht1 := (H.lemma_1b_tau_prime_pow r p 1 hr1 hp).1
        rw [pow_one, pow_one] at ht1
        exact_mod_cast ht1
      by_cases hr_eq : r = 1
      · have hσ_eq : (σ : ℝ) = (k : ℝ) := by simp [σ, hr_eq]
        rw [hσ_eq]
        have htau1 : (tauB r p : ℝ) ≤ 1 := by simpa [hr_eq] using htaup
        have hrho1 : rhoUnits k r p ≤ (k : ℝ) / ((p : ℝ) - 1) :=
          (hrho_p k r p hkr hp).1 hr_eq
        have hinv_diff : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / (p : ℝ) + 2 / ((p : ℝ) ^ 2) := by
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          rw [div_le_iff₀ hp1_pos]
          have hcalc : (1 / (p : ℝ) + 2 / ((p : ℝ) ^ 2)) * ((p : ℝ) - 1) =
              1 + ((p : ℝ) - 2) / ((p : ℝ) ^ 2) := by
            field_simp
            ring
          rw [hcalc]
          have hnn : 0 ≤ ((p : ℝ) - 2) / ((p : ℝ) ^ 2) := by
            exact div_nonneg (by linarith) (by positivity)
          linarith
        have hk_le4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
        have h2k : 2 * (k : ℝ) ≤ max 8 (3 * C4) :=
          le_trans (by linarith) (le_max_left 8 (3 * C4))
        calc
          (tauB r p : ℝ) * rhoUnits k r p
            ≤ 1 * ((k : ℝ) / ((p : ℝ) - 1)) :=
              mul_le_mul htau1 hrho1 (H.lemma_4_rho_nonneg k r p).2 zero_le_one
          _ = (k : ℝ) * (1 / ((p : ℝ) - 1)) := by ring
          _ ≤ (k : ℝ) * (1 / (p : ℝ) + 2 / ((p : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hinv_diff hk_nn
          _ = (k : ℝ) / (p : ℝ) + (2 * (k : ℝ)) / ((p : ℝ) ^ 2) := by ring
          _ ≤ (k : ℝ) / (p : ℝ) + max 8 (3 * C4) / ((p : ℝ) ^ 2) := by gcongr
      · have hr2 : 2 ≤ r := by omega
        have hσ_eq : (σ : ℝ) = (r : ℝ) := by simp [σ, hr_eq]
        rw [hσ_eq]
        have hrho2 : rhoUnits k r p ≤ 1 / (p : ℝ) + C4 / ((p : ℝ) ^ 2) :=
          (hrho_p k r p hkr hp).2 hr2
        have hr_le3 : (r : ℝ) ≤ 3 := by exact_mod_cast hr3
        have hrC4 : (r : ℝ) * C4 ≤ max 8 (3 * C4) :=
          le_trans (mul_le_mul_of_nonneg_right hr_le3 (le_of_lt hC4_pos)) (le_max_right 8 (3 * C4))
        calc
          (tauB r p : ℝ) * rhoUnits k r p
            ≤ (r : ℝ) * (1 / (p : ℝ) + C4 / ((p : ℝ) ^ 2)) :=
              mul_le_mul htaup hrho2 (H.lemma_4_rho_nonneg k r p).2 (by positivity)
          _ = (r : ℝ) / (p : ℝ) + ((r : ℝ) * C4) / ((p : ℝ) ^ 2) := by ring
          _ ≤ (r : ℝ) / (p : ℝ) + max 8 (3 * C4) / ((p : ℝ) ^ 2) := by gcongr
    have h2 : Finset.sum (Finset.Icc 2 M) (fun a => g (p ^ a)) ≤
        (64 * C_sum_sm) / ((p : ℝ) ^ 2) := by
      have hterm : ∀ a ∈ Finset.Icc 2 M,
          g (p ^ a) ≤ (64 / ((p : ℝ) ^ 2)) *
            ((((a : ℝ) + 1) ^ (2 : ℝ)) * (((2 : ℝ) ^ (-(1 : ℝ))) ^ a)) := by
        intro a ha
        rw [Finset.mem_Icc] at ha
        dsimp only [g]
        have htau : (tauB r (p ^ a) : ℝ) ≤ ((a : ℝ) + 1) ^ (2 : ℝ) := by
          have ht2 := (H.lemma_1b_tau_prime_pow r p a hr1 hp).2
          have ht3 : (a + 1) ^ (r - 1) ≤ (a + 1) ^ 2 :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hreal : (tauB r (p ^ a) : ℝ) ≤ ((a : ℝ) + 1) ^ (2 : ℕ) := by
            exact_mod_cast le_trans ht2 ht3
          simpa [Real.rpow_two] using hreal
        have hrho := (H.lemma_5_rho_prime_pow k r p a hkr hp (by omega)).2.1
        have hdec := p3_prime_pow_decay_full hp ha.1
        calc
          (tauB r (p ^ a) : ℝ) * rhoUnits k r (p ^ a)
            ≤ (((a : ℝ) + 1) ^ (2 : ℝ)) * (16 * ((p : ℝ) ^ (-(a : ℝ)))) :=
              mul_le_mul htau hrho (H.lemma_4_rho_nonneg k r (p ^ a)).2 (by positivity)
          _ ≤ (((a : ℝ) + 1) ^ (2 : ℝ)) * (16 * (4 / ((p : ℝ) ^ 2) * (((2 : ℝ) ^ (-(1 : ℝ))) ^ a))) := by
              gcongr
          _ = (64 / ((p : ℝ) ^ 2)) * ((((a : ℝ) + 1) ^ (2 : ℝ)) * (((2 : ℝ) ^ (-(1 : ℝ))) ^ a)) := by
              ring
      have hsum_le : Finset.sum (Finset.Icc 2 M) (fun a => g (p ^ a)) ≤
          (64 / ((p : ℝ) ^ 2)) * C_sum_sm :=
        p3_sum_const_mul_le (Finset.Icc 2 M) (fun a => g (p ^ a))
          (fun a => (((a : ℝ) + 1) ^ (2 : ℝ)) * (((2 : ℝ) ^ (-(1 : ℝ))) ^ a))
          (64 / ((p : ℝ) ^ 2)) C_sum_sm (by positivity) hterm (hsum_sm M)
      calc
        Finset.sum (Finset.Icc 2 M) (fun a => g (p ^ a)) ≤ (64 / ((p : ℝ) ^ 2)) * C_sum_sm := hsum_le
        _ = (64 * C_sum_sm) / ((p : ℝ) ^ 2) := by ring
    have hsplit_le := p3_sum_Icc_one_split M (fun a => g (p ^ a)) h1 h2
      (by positivity) (by positivity)
    have hrew : ((σ : ℝ) / (p : ℝ) + max 8 (3 * C4) / ((p : ℝ) ^ 2)) +
        (64 * C_sum_sm) / ((p : ℝ) ^ 2) = (σ : ℝ) / (p : ℝ) + β_sm / ((p : ℝ) ^ 2) := by
      dsimp only [β_sm]
      ring
    linarith
  have hD_pf : ∀ d ∈ D_sm, ∀ p ∈ d.primeFactors, p ∈ primeSet Y_nat := by
    intro d hd p hp
    rw [Finset.mem_filter] at hd
    unfold primeSet
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    exact ⟨⟨hprime.one_lt.le, hd.2 p hp⟩, hprime⟩
  have hE := p3_exp_euler_bound g hg1 hg_nn hg_mul M (primeSet Y_nat)
    (fun p hp => (Finset.mem_filter.mp hp).2) D_sm
    (fun d hd => Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1) hD_pf (σ : ℝ) β_sm hlocal
  have hinv_p : Finset.sum (primeSet Y_nat) (fun p => (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (P : ℝ)) + K0 := by
    have hsub : primeSet Y_nat ⊆ primeSet P := by
      intro p hp
      unfold primeSet at hp ⊢
      rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, le_trans hp.1.2 hYP⟩, hp.2⟩
    have hmertP := hMert (P : ℝ) (by exact_mod_cast (by omega : 3 ≤ P))
    rw [Nat.floor_natCast] at hmertP
    have hupper := (abs_sub_le_iff.mp hmertP).1
    calc
      Finset.sum (primeSet Y_nat) (fun p => (1 : ℝ) / (p : ℝ))
        ≤ Finset.sum (primeSet P) (fun p => (1 : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Real.log (Real.log (P : ℝ)) + K0 := by
          unfold primeSet
          linarith
  have hinv_sq : Finset.sum (primeSet Y_nat) (fun p => (1 : ℝ) / ((p : ℝ) ^ 2)) ≤ 1 :=
    p3_sum_inv_sq_le_one (primeSet Y_nat) (fun p hp => (Finset.mem_filter.mp hp).2.two_le)
  have hlogP_pos : (0 : ℝ) < Real.log (P : ℝ) := lt_trans zero_lt_one (p3_one_lt_log_of_ge_eight hP)
  have hβ_nn : 0 ≤ β_sm := by
    have : (0 : ℝ) ≤ max 8 (3 * C4) := le_trans (by norm_num) (le_max_left _ _)
    positivity
  calc
    Finset.sum D_sm g
      ≤ Real.exp ((σ : ℝ) * Finset.sum (primeSet Y_nat) (fun p => (1 : ℝ) / (p : ℝ)) +
          β_sm * Finset.sum (primeSet Y_nat) (fun p => (1 : ℝ) / ((p : ℝ) ^ 2))) := hE
    _ ≤ Real.exp ((σ : ℝ) * (Real.log (Real.log (P : ℝ)) + K0) + β_sm * 1) := by
        refine Real.exp_le_exp.mpr ?_
        have hσ_nn : (0 : ℝ) ≤ (σ : ℝ) := Nat.cast_nonneg σ
        nlinarith
    _ ≤ Real.exp ((σ : ℝ) * Real.log (Real.log (P : ℝ)) + (4 * K0 + β_sm)) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith
    _ = C_sm * Real.exp ((σ : ℝ) * Real.log (Real.log (P : ℝ))) := by
        dsimp only [C_sm]
        rw [← Real.exp_add]
        congr 1
        ring
    _ = C_sm * (Real.log (P : ℝ)) ^ σ := by
        congr 1
        rw [Real.exp_nat_mul, Real.exp_log hlogP_pos]

private lemma p3_rough_euler (H : HypT12) (B0 : ℝ) (hB0 : 0 < B0) :
    ∃ C_ro : ℝ, 0 < C_ro ∧ ∀ k r P : ℕ, ValidKR k r → 8 ≤ P →
      1 ≤ Real.log (Real.log (P : ℝ)) →
      3 ≤ p3_Y B0 P →
      p3_Y B0 P ≤ (P : ℝ) ^ (1 / 16 : ℝ) →
      let M := ⌊(P : ℝ) ^ (1 / 16 : ℝ)⌋₊
      let Y_nat := ⌊p3_Y B0 P⌋₊
      let U_ro := (Finset.Icc 1 M).filter (fun u => ∀ p ∈ u.primeFactors, Y_nat < p)
      Finset.sum U_ro (fun u => ((tauB (r + 1) u : ℝ) ^ (162 : ℕ)) * rhoUnits k r u) ≤
        C_ro * Real.log (P : ℝ) := by
  obtain ⟨K0, hK0_pos, hMert⟩ := H.lemma_1a_mertens
  obtain ⟨C_sum_ro, hC_sum_ro_pos, hsum_ro⟩ :=
    p3_poly_times_rpow_sum_le H (486 : ℝ) (by norm_num) (1 : ℝ) (by norm_num)
  let K1 : ℝ := 16 * p3_c4_162
  have h4_162_pos : (0 : ℝ) < p3_c4_162 := p3_c4_162_pos
  have hK1_pos : 0 < K1 := mul_pos (by norm_num) h4_162_pos
  obtain ⟨K_exp, hK_exp_pos, hK_exp⟩ := H.lemma_1c_poly_le_exp K1 1 (le_of_lt hK1_pos) zero_lt_one
  let β_ro : ℝ := 64 * C_sum_ro
  let C_ro : ℝ := Real.exp (2 * K1 * K0 + β_ro) * (B0 ^ K1) * K_exp
  have hC_ro_pos : 0 < C_ro :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hB0 K1)) hK_exp_pos
  refine ⟨C_ro, hC_ro_pos, fun k r P hkr hP ht1 hY3 hYhi => ?_⟩
  obtain ⟨_, _, hr1, hr3, _⟩ := p3_validKR_bounds hkr
  let b := r + 1
  have hb1 : 1 ≤ b := by omega
  have hb4 : b ≤ 4 := by omega
  let Y := p3_Y B0 P
  let Y_nat := ⌊Y⌋₊
  let M := ⌊(P : ℝ) ^ (1 / 16 : ℝ)⌋₊
  let U_ro := (Finset.Icc 1 M).filter (fun u => ∀ p ∈ u.primeFactors, Y_nat < p)
  let S_ro := (primeSet M).filter (fun p => Y_nat < p)
  let h : ℕ → ℝ := fun u => ((tauB b u : ℝ) ^ (162 : ℕ)) * rhoUnits k r u
  have hh1 : h 1 = 1 := by
    dsimp only [h]
    rw [p3_tauB_one, (H.lemma_4_rho_one k r).2]
    simp
  have hh_nn : ∀ u, 0 ≤ h u := fun u =>
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (H.lemma_4_rho_nonneg k r u).2
  have hh_mul : ∀ m n, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → h (m * n) = h m * h n := by
    intro m n hm hn hcop
    dsimp only [h]
    rw [H.lemma_1b_tau_mul b m n hb1 hcop, (H.lemma_4_rho_mul k r m n hkr hm hn hcop).2]
    push_cast
    rw [mul_pow]
    ring
  have hlocal : ∀ p ∈ S_ro,
      Finset.sum (Finset.Icc 1 M) (fun a => h (p ^ a)) ≤ K1 / (p : ℝ) + β_ro / ((p : ℝ) ^ 2) := by
    intro p hpS
    have hp : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h1 : h (p ^ 1) ≤ K1 / (p : ℝ) := by
      rw [pow_one]
      dsimp only [h]
      have htau : (tauB b p : ℝ) ≤ 4 := by
        have ht1' := (H.lemma_1b_tau_prime_pow b p 1 hb1 hp).1
        rw [pow_one, pow_one] at ht1'
        exact_mod_cast le_trans ht1' hb4
      have htau_pow : (tauB b p : ℝ) ^ (162 : ℕ) ≤ p3_c4_162 :=
        p3_pow_162_le_c4 (by positivity) htau
      have hrho1 : rhoUnits k r p ≤ 16 / (p : ℝ) := by
        have h5 := (H.lemma_5_rho_prime_pow k r p 1 hkr hp (by omega)).2.1
        rw [pow_one, Nat.cast_one, Real.rpow_neg_one] at h5
        simpa [div_eq_mul_inv] using h5
      calc
        ((tauB b p : ℝ) ^ (162 : ℕ)) * rhoUnits k r p
          ≤ p3_c4_162 * (16 / (p : ℝ)) :=
            mul_le_mul htau_pow hrho1 (H.lemma_4_rho_nonneg k r p).2 (le_of_lt h4_162_pos)
        _ = K1 / (p : ℝ) := by dsimp only [K1]; ring
    have h2 : Finset.sum (Finset.Icc 2 M) (fun a => h (p ^ a)) ≤ β_ro / ((p : ℝ) ^ 2) := by
      have hterm : ∀ a ∈ Finset.Icc 2 M,
          h (p ^ a) ≤ (64 / ((p : ℝ) ^ 2)) *
            ((((a : ℝ) + 1) ^ (486 : ℝ)) * (((2 : ℝ) ^ (-(1 : ℝ))) ^ a)) := by
        intro a ha
        rw [Finset.mem_Icc] at ha
        dsimp only [h]
        have htau : (tauB b (p ^ a) : ℝ) ≤ ((a : ℝ) + 1) ^ (3 : ℕ) := by
          have ht2 := (H.lemma_1b_tau_prime_pow b p a hb1 hp).2
          have ht3 : (a + 1) ^ (b - 1) ≤ (a + 1) ^ 3 :=
            Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast le_trans ht2 ht3
        have ht_nn : (0 : ℝ) ≤ (a : ℝ) + 1 := by positivity
        have htau_pow : (tauB b (p ^ a) : ℝ) ^ (162 : ℕ) ≤ ((a : ℝ) + 1) ^ (486 : ℝ) :=
          p3_pow_162_le_rpow486 (by positivity) ht_nn htau
        have hrho := (H.lemma_5_rho_prime_pow k r p a hkr hp (by omega)).2.1
        have hdec := p3_prime_pow_decay_full hp ha.1
        calc
          ((tauB b (p ^ a) : ℝ) ^ (162 : ℕ)) * rhoUnits k r (p ^ a)
            ≤ (((a : ℝ) + 1) ^ (486 : ℝ)) * (16 * ((p : ℝ) ^ (-(a : ℝ)))) :=
              mul_le_mul htau_pow hrho (H.lemma_4_rho_nonneg k r (p ^ a)).2 (by positivity)
          _ ≤ (((a : ℝ) + 1) ^ (486 : ℝ)) *
                (16 * (4 / ((p : ℝ) ^ 2) * (((2 : ℝ) ^ (-(1 : ℝ))) ^ a))) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdec (by norm_num)) (by positivity)
          _ = (64 / ((p : ℝ) ^ 2)) *
                ((((a : ℝ) + 1) ^ (486 : ℝ)) * (((2 : ℝ) ^ (-(1 : ℝ))) ^ a)) := by ring
      have hsum_le : Finset.sum (Finset.Icc 2 M) (fun a => h (p ^ a)) ≤
          (64 / ((p : ℝ) ^ 2)) * C_sum_ro :=
        p3_sum_const_mul_le (Finset.Icc 2 M) (fun a => h (p ^ a))
          (fun a => (((a : ℝ) + 1) ^ (486 : ℝ)) * (((2 : ℝ) ^ (-(1 : ℝ))) ^ a))
          (64 / ((p : ℝ) ^ 2)) C_sum_ro (by positivity) hterm (hsum_ro M)
      calc
        Finset.sum (Finset.Icc 2 M) (fun a => h (p ^ a)) ≤ (64 / ((p : ℝ) ^ 2)) * C_sum_ro := hsum_le
        _ = β_ro / ((p : ℝ) ^ 2) := by dsimp only [β_ro]; ring
    exact p3_sum_Icc_one_split M (fun a => h (p ^ a)) h1 h2
      (div_nonneg (le_of_lt hK1_pos) (le_of_lt hp_pos)) (by positivity)
  have hU_pf : ∀ u ∈ U_ro, ∀ p ∈ u.primeFactors, p ∈ S_ro := by
    intro u hu p hp
    rw [Finset.mem_filter] at hu
    have hu_icc := Finset.mem_Icc.mp hu.1
    rw [Nat.mem_primeFactors] at hp
    rw [Finset.mem_filter]
    refine ⟨?_, hu.2 p (Nat.mem_primeFactors.mpr hp)⟩
    unfold primeSet
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.1.one_lt.le, le_trans (Nat.le_of_dvd (by omega) hp.2.1) hu_icc.2⟩, hp.1⟩
  have hE := p3_exp_euler_bound h hh1 hh_nn hh_mul M S_ro
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2) U_ro
    (fun u hu => Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1) hU_pf K1 β_ro hlocal
  have hM_le_P : M ≤ P := by
    have h1 : (P : ℝ) ^ (1 / 16 : ℝ) ≤ (P : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ P)) (by norm_num)
    rw [Real.rpow_one] at h1
    exact Nat.floor_le_of_le h1
  have hY_le_P : Y_nat ≤ P := le_trans (Nat.floor_mono hYhi) hM_le_P
  have hinv_p : Finset.sum S_ro (fun p => (1 : ℝ) / (p : ℝ)) ≤
      Real.log (B0 * Real.log (Real.log (P : ℝ))) + 2 * K0 := by
    have hsub : S_ro ⊆ (primeSet P).filter (fun p => Y_nat < p) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨?_, hp.2⟩
      unfold primeSet at hp ⊢
      rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1.1, le_trans hp.1.1.2 hM_le_P⟩, hp.1.2⟩
    have hpart_sum : Finset.sum ((primeSet P).filter (fun p => Y_nat < p)) (fun p => (1 : ℝ) / (p : ℝ)) +
        Finset.sum (primeSet Y_nat) (fun p => (1 : ℝ) / (p : ℝ)) =
        Finset.sum (primeSet P) (fun p => (1 : ℝ) / (p : ℝ)) := by
      have hcompl : (primeSet P).filter (fun p => ¬ Y_nat < p) = primeSet Y_nat := by
        ext p
        unfold primeSet
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨h1, _⟩, hp⟩, hle⟩
          exact ⟨⟨h1, by omega⟩, hp⟩
        · rintro ⟨⟨h1, hle⟩, hp⟩
          exact ⟨⟨⟨h1, le_trans hle hY_le_P⟩, hp⟩, by omega⟩
      rw [← hcompl]
      exact Finset.sum_filter_add_sum_filter_not (primeSet P) (fun p => Y_nat < p) _
    have hmertP := hMert (P : ℝ) (by exact_mod_cast (by omega : 3 ≤ P))
    rw [Nat.floor_natCast] at hmertP
    have hupper := (abs_sub_le_iff.mp hmertP).1
    have hmertY := hMert Y hY3
    have hlower := (abs_sub_le_iff.mp hmertY).2
    have hlogP_pos : 0 < Real.log (P : ℝ) := lt_trans zero_lt_one (p3_one_lt_log_of_ge_eight hP)
    have hlogY_eq : Real.log Y = Real.log (P : ℝ) / (B0 * Real.log (Real.log (P : ℝ))) :=
      Real.log_exp _
    have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
    have hlog_diff : Real.log (Real.log (P : ℝ)) - Real.log (Real.log Y) =
        Real.log (B0 * Real.log (Real.log (P : ℝ))) := by
      rw [← Real.log_div (ne_of_gt hlogP_pos) (ne_of_gt hlogY_pos), hlogY_eq]
      refine congrArg Real.log ?_
      have hne : Real.log (P : ℝ) ≠ 0 := ne_of_gt hlogP_pos
      have hne2 : B0 * Real.log (Real.log (P : ℝ)) ≠ 0 := by positivity
      field_simp
    have hsum_le : Finset.sum S_ro (fun p => (1 : ℝ) / (p : ℝ)) ≤
        Finset.sum (primeSet P) (fun p => (1 : ℝ) / (p : ℝ)) -
          Finset.sum (primeSet Y_nat) (fun p => (1 : ℝ) / (p : ℝ)) := by
      have h1 : Finset.sum S_ro (fun p => (1 : ℝ) / (p : ℝ)) ≤
          Finset.sum ((primeSet P).filter (fun p => Y_nat < p)) (fun p => (1 : ℝ) / (p : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      linarith
    unfold primeSet at hsum_le
    dsimp only [Y_nat] at hsum_le
    linarith
  have hinv_sq : Finset.sum S_ro (fun p => (1 : ℝ) / ((p : ℝ) ^ 2)) ≤ 1 :=
    p3_sum_inv_sq_le_one S_ro (fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le)
  have hlogP_pos : 0 < Real.log (P : ℝ) := lt_trans zero_lt_one (p3_one_lt_log_of_ge_eight hP)
  have hloglogP_pos : 0 < Real.log (Real.log (P : ℝ)) := by linarith
  have hpoly_ll : (Real.log (Real.log (P : ℝ))) ^ K1 ≤ K_exp * Real.log (P : ℝ) := by
    have h1 := hK_exp (Real.log (Real.log (P : ℝ))) ht1
    rw [one_mul, Real.exp_log hlogP_pos] at h1
    exact h1
  calc
    Finset.sum U_ro h
      ≤ Real.exp (K1 * Finset.sum S_ro (fun p => (1 : ℝ) / (p : ℝ)) +
          β_ro * Finset.sum S_ro (fun p => (1 : ℝ) / ((p : ℝ) ^ 2))) := hE
    _ ≤ Real.exp (K1 * (Real.log (B0 * Real.log (Real.log (P : ℝ))) + 2 * K0) + β_ro * 1) := by
        refine Real.exp_le_exp.mpr ?_
        have hβ_nn : 0 ≤ β_ro := by positivity
        exact add_le_add
          (mul_le_mul_of_nonneg_left hinv_p (le_of_lt hK1_pos))
          (mul_le_mul_of_nonneg_left hinv_sq hβ_nn)
    _ = Real.exp (2 * K1 * K0 + β_ro) *
          Real.exp (Real.log (B0 * Real.log (Real.log (P : ℝ))) * K1) := by
        rw [← Real.exp_add]
        exact congrArg Real.exp (by ring)
    _ = Real.exp (2 * K1 * K0 + β_ro) * ((B0 * Real.log (Real.log (P : ℝ))) ^ K1) := by
        rw [← Real.rpow_def_of_pos (mul_pos hB0 hloglogP_pos)]
    _ = Real.exp (2 * K1 * K0 + β_ro) * (B0 ^ K1) * ((Real.log (Real.log (P : ℝ))) ^ K1) := by
        rw [Real.mul_rpow (le_of_lt hB0) (le_of_lt hloglogP_pos)]
        ring
    _ ≤ Real.exp (2 * K1 * K0 + β_ro) * (B0 ^ K1) * (K_exp * Real.log (P : ℝ)) := by
        have hB0pow : 0 ≤ B0 ^ K1 := by positivity
        gcongr
    _ = C_ro * Real.log (P : ℝ) := by
        dsimp only [C_ro]
        ring

private lemma p3_partA (H : HypT12) :
    ∃ K_A : ℝ, 0 < K_A ∧ ∀ k r P : ℕ, ValidKR k r → 8 ≤ P →
      Finset.sum ((Fintype.piFinset (fun _ : Fin (2 ^ r) => primeSet P)).filter
          (fun x => powerDiff k r x ≠ 0 ∧ ∃ i, (x i : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ)))
        (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ))
      ≤ K_A * ((P : ℝ) ^ (2 ^ r)) := by
  obtain ⟨C2, hC2_pos, hC2⟩ := H.lemma_1b_tau_rpow 2 (1 / 20 : ℝ) (by omega) (by norm_num)
  obtain ⟨C3, hC3_pos, hC3⟩ := H.lemma_1b_tau_rpow 3 (1 / 20 : ℝ) (by omega) (by norm_num)
  obtain ⟨C4, hC4_pos, hC4⟩ := H.lemma_1b_tau_rpow 4 (1 / 20 : ℝ) (by norm_num) (by norm_num)
  let C_max := max C2 (max C3 C4)
  have hC_max_pos : 0 < C_max := lt_of_lt_of_le hC2_pos (le_max_left _ _)
  refine ⟨8 * C_max, by positivity, fun k r P hkr hP => ?_⟩
  obtain ⟨_, _, hr1, hr3, hJ8⟩ := p3_validKR_bounds hkr
  let S_A := (Fintype.piFinset (fun _ : Fin (2 ^ r) => primeSet P)).filter
    (fun x => powerDiff k r x ≠ 0 ∧ ∃ i, (x i : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ))
  have htau_bound : ∀ x ∈ S_A,
      (tauB (r + 1) (powerDiff k r x).natAbs : ℝ) ≤ C_max * ((P : ℝ) ^ (1 / 4 : ℝ)) := by
    intro x hx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
    have hx_icc : ∀ i, x i ∈ Finset.Icc 1 P := fun i => (Finset.mem_filter.mp (hx.1 i)).1
    have hn1 : 1 ≤ (powerDiff k r x).natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hx.2.1)
    have hn5 : (powerDiff k r x).natAbs ≤ P ^ 5 := p3_powerDiff_natAbs_le hkr hP x hx_icc
    have htau_rpow : (tauB (r + 1) (powerDiff k r x).natAbs : ℝ) ≤
        C_max * (((powerDiff k r x).natAbs : ℝ) ^ (1 / 20 : ℝ)) := by
      have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hr_cases with rfl | rfl | rfl
      · exact le_trans (hC2 _ hn1) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · exact le_trans (hC3 _ hn1)
          (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity))
      · exact le_trans (hC4 _ hn1)
          (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity))
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hpow_le : (((powerDiff k r x).natAbs : ℝ) ^ (1 / 20 : ℝ)) ≤ (P : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        (((powerDiff k r x).natAbs : ℝ) ^ (1 / 20 : ℝ))
          ≤ (((P ^ 5 : ℕ) : ℝ) ^ (1 / 20 : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn5) (by norm_num)
        _ = (P : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hP_pos)]
            norm_num
    exact le_trans htau_rpow (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC_max_pos))
  let M4 := ⌊(P : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hcard_i : ∀ i0 : Fin (2 ^ r),
      (((Fintype.piFinset (fun i : Fin (2 ^ r) =>
          if i = i0 then Finset.Icc 1 M4 else Finset.Icc 1 P)).card : ℝ)) ≤
        ((P : ℝ) ^ (1 / 4 : ℝ)) * ((P : ℝ) ^ (2 ^ r - 1)) := by
    intro i0
    rw [Fintype.card_piFinset]
    push_cast
    have hprod_eq : Finset.prod Finset.univ (fun i : Fin (2 ^ r) =>
          ((if i = i0 then Finset.Icc 1 M4 else Finset.Icc 1 P).card : ℝ)) =
        (M4 : ℝ) * ((P : ℝ) ^ (2 ^ r - 1)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      have hhead : ((if i0 = i0 then Finset.Icc 1 M4 else Finset.Icc 1 P).card : ℝ) = (M4 : ℝ) := by
        simp
      have htail : Finset.prod (Finset.univ.erase i0) (fun i : Fin (2 ^ r) =>
            ((if i = i0 then Finset.Icc 1 M4 else Finset.Icc 1 P).card : ℝ)) =
          (P : ℝ) ^ (2 ^ r - 1) := by
        have hcongr : Finset.prod (Finset.univ.erase i0) (fun i : Fin (2 ^ r) =>
              ((if i = i0 then Finset.Icc 1 M4 else Finset.Icc 1 P).card : ℝ)) =
            Finset.prod (Finset.univ.erase i0) (fun _ : Fin (2 ^ r) => (P : ℝ)) := by
          refine Finset.prod_congr rfl (fun i hi => ?_)
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          simp [hne]
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin]
      rw [hhead, htail]
    rw [hprod_eq]
    have hM4_le : (M4 : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    exact mul_le_mul_of_nonneg_right hM4_le (by positivity)
  have hSA_sub : S_A ⊆ Finset.biUnion Finset.univ (fun i0 : Fin (2 ^ r) =>
      Fintype.piFinset (fun i : Fin (2 ^ r) =>
        if i = i0 then Finset.Icc 1 M4 else Finset.Icc 1 P)) := by
    intro x hx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
    obtain ⟨i0, hi0⟩ := hx.2.2
    rw [Finset.mem_biUnion]
    refine ⟨i0, Finset.mem_univ i0, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    have hxi := (Finset.mem_filter.mp (hx.1 i)).1
    split_ifs with hEq
    · subst hEq
      rw [Finset.mem_Icc] at hxi ⊢
      exact ⟨hxi.1, Nat.le_floor hi0⟩
    · exact hxi
  have hSA_card : (S_A.card : ℝ) ≤ 8 * ((P : ℝ) ^ (1 / 4 : ℝ)) * ((P : ℝ) ^ (2 ^ r - 1)) := by
    have h1 : (S_A.card : ℝ) ≤
        Finset.sum Finset.univ (fun i0 : Fin (2 ^ r) =>
          ((Fintype.piFinset (fun i : Fin (2 ^ r) =>
            if i = i0 then Finset.Icc 1 M4 else Finset.Icc 1 P)).card : ℝ)) := by
      have hc := le_trans (Finset.card_le_card hSA_sub) Finset.card_biUnion_le
      exact_mod_cast hc
    calc
      (S_A.card : ℝ)
        ≤ Finset.sum Finset.univ (fun _ : Fin (2 ^ r) =>
            ((P : ℝ) ^ (1 / 4 : ℝ)) * ((P : ℝ) ^ (2 ^ r - 1))) :=
          le_trans h1 (Finset.sum_le_sum (fun i0 _ => hcard_i i0))
      _ = ((2 ^ r : ℕ) : ℝ) * (((P : ℝ) ^ (1 / 4 : ℝ)) * ((P : ℝ) ^ (2 ^ r - 1))) := by simp
      _ ≤ 8 * (((P : ℝ) ^ (1 / 4 : ℝ)) * ((P : ℝ) ^ (2 ^ r - 1))) := by
          have : ((2 ^ r : ℕ) : ℝ) ≤ 8 := by exact_mod_cast hJ8
          gcongr
      _ = 8 * ((P : ℝ) ^ (1 / 4 : ℝ)) * ((P : ℝ) ^ (2 ^ r - 1)) := by ring
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
  have hpow_comb : ((P : ℝ) ^ (1 / 4 : ℝ)) * ((P : ℝ) ^ (1 / 4 : ℝ)) * ((P : ℝ) ^ (2 ^ r - 1)) ≤
      (P : ℝ) ^ (2 ^ r) := by
    have hhalf : ((P : ℝ) ^ (1 / 4 : ℝ)) * ((P : ℝ) ^ (1 / 4 : ℝ)) ≤ (P : ℝ) := by
      rw [← Real.rpow_add hP_pos]
      calc
        (P : ℝ) ^ ((1 / 4 : ℝ) + (1 / 4 : ℝ)) ≤ (P : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        _ = (P : ℝ) := Real.rpow_one _
    have hJ1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
    calc
      ((P : ℝ) ^ (1 / 4 : ℝ)) * ((P : ℝ) ^ (1 / 4 : ℝ)) * ((P : ℝ) ^ (2 ^ r - 1))
        ≤ (P : ℝ) * ((P : ℝ) ^ (2 ^ r - 1)) :=
          mul_le_mul_of_nonneg_right hhalf (by positivity)
      _ = (P : ℝ) ^ (1 + (2 ^ r - 1)) := by rw [pow_add, pow_one]
      _ = (P : ℝ) ^ (2 ^ r) := by rw [Nat.add_sub_of_le hJ1]
  calc
    Finset.sum S_A (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ))
      ≤ Finset.sum S_A (fun _ => C_max * ((P : ℝ) ^ (1 / 4 : ℝ))) :=
        Finset.sum_le_sum htau_bound
    _ = (S_A.card : ℝ) * (C_max * ((P : ℝ) ^ (1 / 4 : ℝ))) := by simp
    _ ≤ (8 * ((P : ℝ) ^ (1 / 4 : ℝ)) * ((P : ℝ) ^ (2 ^ r - 1))) *
          (C_max * ((P : ℝ) ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_right hSA_card (by positivity)
    _ = (8 * C_max) *
          (((P : ℝ) ^ (1 / 4 : ℝ)) * ((P : ℝ) ^ (1 / 4 : ℝ)) * ((P : ℝ) ^ (2 ^ r - 1))) := by ring
    _ ≤ (8 * C_max) * ((P : ℝ) ^ (2 ^ r)) :=
        mul_le_mul_of_nonneg_left hpow_comb (by positivity)

private lemma p3_partC (H : HypT12) (B0 : ℝ) (hB0 : 0 < B0) :
    ∃ K_C : ℝ, 0 < K_C ∧ ∀ k r P : ℕ, ValidKR k r → 81 ≤ P →
      1 ≤ Real.log (Real.log (P : ℝ)) →
      3 ≤ p3_Y B0 P →
      p3_Y B0 P ≤ (P : ℝ) ^ (1 / 16 : ℝ) →
      Finset.sum ((Fintype.piFinset (fun _ : Fin (2 ^ r) => primeSet P)).filter
          (fun x => powerDiff k r x ≠ 0 ∧
            (∀ i, (P : ℝ) ^ (1 / 4 : ℝ) < (x i : ℝ)) ∧
            (p3_smoothPart ⌊p3_Y B0 P⌋₊ (powerDiff k r x).natAbs : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ)))
        (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ))
      ≤ K_C * ((P : ℝ) ^ (2 ^ r)) * (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) := by
  obtain ⟨C_AP, hCAP_pos, hAP⟩ := H.lemma_3_selberg_ap
  obtain ⟨C_sm, hCsm_pos, hsm_euler⟩ := p3_smooth_euler H
  obtain ⟨C_ro, hCro_pos, hro_euler⟩ := p3_rough_euler H B0 hB0
  let C_AP_max := (max 1 C_AP) ^ (8 : ℕ)
  let K_C : ℝ := p3_c4_162 * C_AP_max * C_sm * C_ro
  have h4_162_pos : (0 : ℝ) < p3_c4_162 := p3_c4_162_pos
  have hCAP_max_pos : 0 < C_AP_max :=
    pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) 8
  have hKC_pos : 0 < K_C :=
    mul_pos (mul_pos (mul_pos h4_162_pos hCAP_max_pos) hCsm_pos) hCro_pos
  refine ⟨K_C, hKC_pos, fun k r P hkr hP81 ht1 hY3 hYhi => ?_⟩
  have hP8 : 8 ≤ P := by omega
  have hP3 : 3 ≤ P := by omega
  obtain ⟨hk3, hk4, hr1, hr3, hJ8⟩ := p3_validKR_bounds hkr
  let b := r + 1
  have hb1 : 1 ≤ b := by omega
  have hb4 : b ≤ 4 := by omega
  let Y := p3_Y B0 P
  let Y_nat := ⌊Y⌋₊
  let M := ⌊(P : ℝ) ^ (1 / 16 : ℝ)⌋₊
  let D_sm := (Finset.Icc 1 M).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ Y_nat)
  let U_ro := (Finset.Icc 1 M).filter (fun u => ∀ p ∈ u.primeFactors, Y_nat < p)
  let S_C := (Fintype.piFinset (fun _ : Fin (2 ^ r) => primeSet P)).filter
    (fun x => powerDiff k r x ≠ 0 ∧
      (∀ i, (P : ℝ) ^ (1 / 4 : ℝ) < (x i : ℝ)) ∧
      (p3_smoothPart Y_nat (powerDiff k r x).natAbs : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ))
  have hM_le_P : M ≤ P := by
    have h1 : (P : ℝ) ^ (1 / 16 : ℝ) ≤ (P : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ P)) (by norm_num)
    rw [Real.rpow_one] at h1
    exact Nat.floor_le_of_le h1
  have hY_le_P : Y_nat ≤ P := le_trans (Nat.floor_mono hYhi) hM_le_P
  have hpoint : ∀ x ∈ S_C,
      (tauB b (powerDiff k r x).natAbs : ℝ) ≤
        p3_c4_162 *
          Finset.sum D_sm (fun d =>
            Finset.sum U_ro (fun u =>
              if (d * u) ∣ (powerDiff k r x).natAbs
              then (tauB r d : ℝ) * ((tauB b u : ℝ) ^ (162 : ℕ))
              else 0)) := by
    intro x hx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
    let n := (powerDiff k r x).natAbs
    have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hx.2.1)
    have hn0 : n ≠ 0 := by omega
    have hx_icc : ∀ i, x i ∈ Finset.Icc 1 P := fun i => (Finset.mem_filter.mp (hx.1 i)).1
    have hn5 : n ≤ P ^ 5 := p3_powerDiff_natAbs_le hkr hP8 x hx_icc
    let n_sm := p3_smoothPart Y_nat n
    let n_ro := p3_roughPart Y_nat n
    have hsm_pos : 1 ≤ n_sm := p3_smooth_pos Y_nat n
    have hro_pos : 1 ≤ n_ro := p3_rough_pos Y_nat n
    have hmul : n_sm * n_ro = n := p3_smooth_mul_rough hn0
    have hcop : Nat.Coprime n_sm n_ro := p3_smooth_coprime_rough Y_nat n
    have htau_split : tauB b n = tauB b n_sm * tauB b n_ro := by
      rw [← hmul]
      exact H.lemma_1b_tau_mul b n_sm n_ro hb1 hcop
    have htau_sm : (tauB b n_sm : ℝ) =
        Finset.sum (Nat.divisors n_sm) (fun d => (tauB r d : ℝ)) := by
      dsimp only [b]
      rw [p3_tauB_succ r n_sm hr1]
      push_cast
      rfl
    have hro_le5 : n_ro ≤ P ^ 5 := by
      have hro_dvd : n_ro ∣ n := ⟨n_sm, by rw [mul_comm, hmul]⟩
      exact le_trans (Nat.le_of_dvd (by omega) hro_dvd) hn5
    have htau_ro : (tauB b n_ro : ℝ) ≤
        p3_c4_162 *
          Finset.sum ((Nat.divisors n_ro).filter (fun u : ℕ => (u : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ)))
            (fun u => (tauB b u : ℝ) ^ (162 : ℕ)) := by
      have h6 := H.lemma_6_divisor_trunc P n_ro b 1 hP8 hro_pos hro_le5 hb1 le_rfl
      simp only [one_pow, mul_one] at h6
      have hb_pow : ((b : ℝ) ^ (162 : ℕ)) ≤ p3_c4_162 :=
        p3_pow_162_le_c4 (by positivity) (by exact_mod_cast hb4)
      exact le_trans h6 (mul_le_mul_of_nonneg_right hb_pow
        (Finset.sum_nonneg (fun _ _ => by positivity)))
    have hd_sub : Nat.divisors n_sm ⊆ D_sm := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.pos_of_dvd_of_pos hd.1 (by omega), ?_⟩, ?_⟩
      · have hd_le : (d : ℝ) ≤ (n_sm : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hd.1
        exact Nat.le_floor (le_trans hd_le hx.2.2.2)
      · intro p hp
        rw [Nat.mem_primeFactors] at hp
        exact p3_smooth_primeFactors (Nat.mem_primeFactors.mpr ⟨hp.1, dvd_trans hp.2.1 hd.1, by omega⟩)
    have hu_sub : (Nat.divisors n_ro).filter (fun u : ℕ => (u : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ)) ⊆ U_ro := by
      intro u hu
      rw [Finset.mem_filter, Nat.mem_divisors] at hu
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.pos_of_dvd_of_pos hu.1.1 (by omega), Nat.le_floor hu.2⟩, ?_⟩
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      exact p3_rough_primeFactors (Nat.mem_primeFactors.mpr ⟨hp.1, dvd_trans hp.2.1 hu.1.1, by omega⟩)
    have hprod_le :
        Finset.sum (Nat.divisors n_sm) (fun d => (tauB r d : ℝ)) *
          Finset.sum ((Nat.divisors n_ro).filter (fun u : ℕ => (u : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ)))
            (fun u => (tauB b u : ℝ) ^ (162 : ℕ)) ≤
        Finset.sum D_sm (fun d =>
          Finset.sum U_ro (fun u =>
            if (d * u) ∣ n then (tauB r d : ℝ) * ((tauB b u : ℝ) ^ (162 : ℕ)) else 0)) := by
      rw [Finset.sum_mul]
      calc
        Finset.sum (Nat.divisors n_sm) (fun d =>
            (tauB r d : ℝ) *
              Finset.sum ((Nat.divisors n_ro).filter (fun u : ℕ => (u : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ)))
                (fun u => (tauB b u : ℝ) ^ (162 : ℕ)))
          = Finset.sum (Nat.divisors n_sm) (fun d =>
              Finset.sum ((Nat.divisors n_ro).filter (fun u : ℕ => (u : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ)))
                (fun u => (tauB r d : ℝ) * ((tauB b u : ℝ) ^ (162 : ℕ)))) := by
            refine Finset.sum_congr rfl (fun d _ => by rw [Finset.mul_sum])
        _ ≤ Finset.sum (Nat.divisors n_sm) (fun d =>
              Finset.sum U_ro (fun u =>
                if (d * u) ∣ n then (tauB r d : ℝ) * ((tauB b u : ℝ) ^ (162 : ℕ)) else 0)) := by
            refine Finset.sum_le_sum (fun d hd => ?_)
            have hd_dvd : d ∣ n_sm := (Nat.mem_divisors.mp hd).1
            calc
              Finset.sum ((Nat.divisors n_ro).filter (fun u : ℕ => (u : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ)))
                  (fun u => (tauB r d : ℝ) * ((tauB b u : ℝ) ^ (162 : ℕ)))
                = Finset.sum ((Nat.divisors n_ro).filter (fun u : ℕ => (u : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ)))
                    (fun u => if (d * u) ∣ n then (tauB r d : ℝ) * ((tauB b u : ℝ) ^ (162 : ℕ)) else 0) := by
                  refine Finset.sum_congr rfl (fun u hu => ?_)
                  have hu_dvd : u ∣ n_ro := (Nat.mem_divisors.mp (Finset.mem_filter.mp hu).1).1
                  have hdu : d * u ∣ n := by
                    rw [← hmul]
                    exact mul_dvd_mul hd_dvd hu_dvd
                  simp [hdu]
              _ ≤ Finset.sum U_ro (fun u =>
                    if (d * u) ∣ n then (tauB r d : ℝ) * ((tauB b u : ℝ) ^ (162 : ℕ)) else 0) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hu_sub (fun _ _ _ => by split_ifs <;> positivity)
        _ ≤ Finset.sum D_sm (fun d =>
              Finset.sum U_ro (fun u =>
                if (d * u) ∣ n then (tauB r d : ℝ) * ((tauB b u : ℝ) ^ (162 : ℕ)) else 0)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hd_sub (fun _ _ _ =>
              Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
    calc
      (tauB b n : ℝ) = (tauB b n_sm : ℝ) * (tauB b n_ro : ℝ) := by exact_mod_cast htau_split
      _ ≤ (tauB b n_sm : ℝ) *
            (p3_c4_162 *
              Finset.sum ((Nat.divisors n_ro).filter (fun u : ℕ => (u : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ)))
                (fun u => (tauB b u : ℝ) ^ (162 : ℕ))) :=
          mul_le_mul_of_nonneg_left htau_ro (by positivity)
      _ = p3_c4_162 *
            (Finset.sum (Nat.divisors n_sm) (fun d => (tauB r d : ℝ)) *
              Finset.sum ((Nat.divisors n_ro).filter (fun u : ℕ => (u : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ)))
                (fun u => (tauB b u : ℝ) ^ (162 : ℕ))) := by
          rw [htau_sm]
          ring
      _ ≤ p3_c4_162 *
            Finset.sum D_sm (fun d =>
              Finset.sum U_ro (fun u =>
                if (d * u) ∣ n then (tauB r d : ℝ) * ((tauB b u : ℝ) ^ (162 : ℕ)) else 0)) :=
          mul_le_mul_of_nonneg_left hprod_le (le_of_lt h4_162_pos)
  have hswap : Finset.sum S_C (fun x => (tauB b (powerDiff k r x).natAbs : ℝ)) ≤
      p3_c4_162 *
        ((C_AP * (P : ℝ) / Real.log (P : ℝ)) ^ (2 ^ r)) *
          (Finset.sum D_sm (fun d => (tauB r d : ℝ) * rhoUnits k r d) *
            Finset.sum U_ro (fun u => ((tauB b u : ℝ) ^ (162 : ℕ)) * rhoUnits k r u)) := by
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
    have hinner : ∀ d ∈ D_sm, ∀ u ∈ U_ro,
        ((S_C.filter (fun x => (d * u) ∣ (powerDiff k r x).natAbs)).card : ℝ) ≤
          ((C_AP * (P : ℝ) / Real.log (P : ℝ)) ^ (2 ^ r)) * (rhoUnits k r d * rhoUnits k r u) := by
      intro d hd u hu
      rw [Finset.mem_filter, Finset.mem_Icc] at hd hu
      have hd1 : 1 ≤ d := hd.1.1
      have hu1 : 1 ≤ u := hu.1.1
      have hdu1 : 1 ≤ d * u := Nat.mul_pos hd1 hu1
      have hcop : Nat.Coprime d u := by
        refine Nat.coprime_of_dvd (fun p hp hpd hpu => ?_)
        have h1 : p ≤ Y_nat := hd.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
        have h2 : Y_nat < p := hu.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpu, by omega⟩)
        omega
      have hdu_le : ((d * u : ℕ) : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) := by
        have hd_le : (d : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ) :=
          le_trans (by exact_mod_cast hd.1.2) (Nat.floor_le (by positivity))
        have hu_le : (u : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ) :=
          le_trans (by exact_mod_cast hu.1.2) (Nat.floor_le (by positivity))
        calc
          ((d * u : ℕ) : ℝ) = (d : ℝ) * (u : ℝ) := by push_cast; ring
          _ ≤ ((P : ℝ) ^ (1 / 16 : ℝ)) * ((P : ℝ) ^ (1 / 16 : ℝ)) :=
              mul_le_mul hd_le hu_le (by positivity) (by positivity)
          _ = (P : ℝ) ^ ((1 / 16 : ℝ) + (1 / 16 : ℝ)) := (Real.rpow_add hP_pos _ _).symm
          _ ≤ (P : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      have hsub_cnt : S_C.filter (fun x => (d * u) ∣ (powerDiff k r x).natAbs) ⊆
          (Fintype.piFinset (fun _ : Fin (2 ^ r) => primeSet P)).filter
            (fun x => (∀ i, (P : ℝ) ^ (1 / 4 : ℝ) < (x i : ℝ)) ∧
              (d * u) ∣ (powerDiff k r x).natAbs) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_filter]
        exact ⟨hx.1.1, hx.1.2.2.1, hx.2⟩
      have hcnt := p3_count_prime_tuples_dvd C_AP hCAP_pos hAP k r P (d * u) hP3 hdu1 hdu_le
      rw [(H.lemma_4_rho_mul k r d u hkr hd1 hu1 hcop).2] at hcnt
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub_cnt) hcnt
    calc
      Finset.sum S_C (fun x => (tauB b (powerDiff k r x).natAbs : ℝ))
        ≤ Finset.sum S_C (fun x =>
            p3_c4_162 *
              Finset.sum D_sm (fun d =>
                Finset.sum U_ro (fun u =>
                  if (d * u) ∣ (powerDiff k r x).natAbs
                  then (tauB r d : ℝ) * ((tauB b u : ℝ) ^ (162 : ℕ))
                  else 0))) := Finset.sum_le_sum hpoint
      _ = p3_c4_162 *
            Finset.sum D_sm (fun d =>
              Finset.sum U_ro (fun u =>
                ((tauB r d : ℝ) * ((tauB b u : ℝ) ^ (162 : ℕ))) *
                  ((S_C.filter (fun x => (d * u) ∣ (powerDiff k r x).natAbs)).card : ℝ))) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ p3_c4_162 *
            Finset.sum D_sm (fun d =>
              Finset.sum U_ro (fun u =>
                ((tauB r d : ℝ) * ((tauB b u : ℝ) ^ (162 : ℕ))) *
                  (((C_AP * (P : ℝ) / Real.log (P : ℝ)) ^ (2 ^ r)) *
                    (rhoUnits k r d * rhoUnits k r u)))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d hd =>
            Finset.sum_le_sum (fun u hu =>
              mul_le_mul_of_nonneg_left (hinner d hd u hu) (by positivity)))) (le_of_lt h4_162_pos)
      _ = p3_c4_162 *
            ((C_AP * (P : ℝ) / Real.log (P : ℝ)) ^ (2 ^ r)) *
              (Finset.sum D_sm (fun d => (tauB r d : ℝ) * rhoUnits k r d) *
                Finset.sum U_ro (fun u => ((tauB b u : ℝ) ^ (162 : ℕ)) * rhoUnits k r u)) := by
          rw [mul_assoc]
          congr 1
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => by ring)
  have hsm_le := hsm_euler k r P Y_nat hkr hP8 hY_le_P
  have hro_le := hro_euler k r P hkr hP8 ht1 hY3 hYhi
  have hlogP_ge1 : (1 : ℝ) ≤ Real.log (P : ℝ) := le_of_lt (p3_one_lt_log_of_ge_eight hP8)
  have hlogP_pos : (0 : ℝ) < Real.log (P : ℝ) := by linarith
  have hCAP_pow : C_AP ^ (2 ^ r) ≤ C_AP_max := by
    calc
      C_AP ^ (2 ^ r) ≤ (max 1 C_AP) ^ (2 ^ r) :=
        pow_le_pow_left₀ (le_of_lt hCAP_pos) (le_max_right 1 C_AP) (2 ^ r)
      _ ≤ (max 1 C_AP) ^ (8 : ℕ) :=
        pow_le_pow_right₀ (le_max_left 1 C_AP) hJ8
  have hlog_cancel :
      (((Real.log (P : ℝ)) ^ (if r = 1 then k else r)) * Real.log (P : ℝ)) /
        ((Real.log (P : ℝ)) ^ (2 ^ r)) ≤
      if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1 := by
    have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · simp only [↓reduceIte, pow_one]
      have hk_cases : k = 3 ∨ k = 4 := by omega
      rcases hk_cases with rfl | rfl
      · have hne : Real.log (P : ℝ) ≠ 0 := ne_of_gt hlogP_pos
        field_simp
        ring_nf
        exact le_rfl
      · have hne : Real.log (P : ℝ) ≠ 0 := ne_of_gt hlogP_pos
        field_simp
        ring_nf
        exact le_rfl
    · simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      rw [div_le_one (pow_pos hlogP_pos _)]
      have hpow : (Real.log (P : ℝ)) ^ (2 : ℕ) * Real.log (P : ℝ) = (Real.log (P : ℝ)) ^ (3 : ℕ) := by
        ring
      rw [hpow]
      exact pow_le_pow_right₀ hlogP_ge1 (by norm_num)
    · simp only [show (3 : ℕ) ≠ 1 by omega, ↓reduceIte]
      rw [div_le_one (pow_pos hlogP_pos _)]
      have hpow : (Real.log (P : ℝ)) ^ (3 : ℕ) * Real.log (P : ℝ) = (Real.log (P : ℝ)) ^ (4 : ℕ) := by
        ring
      rw [hpow]
      exact pow_le_pow_right₀ hlogP_ge1 (by norm_num)
  have hsm_nn : 0 ≤ Finset.sum D_sm (fun d => (tauB r d : ℝ) * rhoUnits k r d) :=
    Finset.sum_nonneg (fun d _ => mul_nonneg (Nat.cast_nonneg _) (H.lemma_4_rho_nonneg k r d).2)
  have hro_nn : 0 ≤ Finset.sum U_ro (fun u => ((tauB b u : ℝ) ^ (162 : ℕ)) * rhoUnits k r u) :=
    Finset.sum_nonneg (fun u _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (H.lemma_4_rho_nonneg k r u).2)
  calc
    Finset.sum S_C (fun x => (tauB b (powerDiff k r x).natAbs : ℝ))
      ≤ p3_c4_162 *
          ((C_AP * (P : ℝ) / Real.log (P : ℝ)) ^ (2 ^ r)) *
            (Finset.sum D_sm (fun d => (tauB r d : ℝ) * rhoUnits k r d) *
              Finset.sum U_ro (fun u => ((tauB b u : ℝ) ^ (162 : ℕ)) * rhoUnits k r u)) := hswap
    _ ≤ p3_c4_162 *
          ((C_AP * (P : ℝ) / Real.log (P : ℝ)) ^ (2 ^ r)) *
            ((C_sm * (Real.log (P : ℝ)) ^ (if r = 1 then k else r)) * (C_ro * Real.log (P : ℝ))) := by
        have hmul_sr := mul_le_mul hsm_le hro_le hro_nn (by positivity)
        exact mul_le_mul_of_nonneg_left hmul_sr (mul_nonneg (le_of_lt h4_162_pos) (by positivity))
    _ = p3_c4_162 * (C_AP ^ (2 ^ r)) * C_sm * C_ro * ((P : ℝ) ^ (2 ^ r)) *
          ((((Real.log (P : ℝ)) ^ (if r = 1 then k else r)) * Real.log (P : ℝ)) /
            ((Real.log (P : ℝ)) ^ (2 ^ r))) := by
        rw [div_pow, mul_pow]
        ring
    _ ≤ p3_c4_162 * C_AP_max * C_sm * C_ro * ((P : ℝ) ^ (2 ^ r)) *
          (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) := by
        have h1 : p3_c4_162 * (C_AP ^ (2 ^ r)) * C_sm * C_ro * ((P : ℝ) ^ (2 ^ r)) ≤
            p3_c4_162 * C_AP_max * C_sm * C_ro * ((P : ℝ) ^ (2 ^ r)) := by
          gcongr
        have h2 : 0 ≤ (((Real.log (P : ℝ)) ^ (if r = 1 then k else r)) * Real.log (P : ℝ)) /
            ((Real.log (P : ℝ)) ^ (2 ^ r)) := by positivity
        exact mul_le_mul h1 hlog_cancel h2 (mul_nonneg (le_of_lt hKC_pos) (by positivity))
    _ = K_C * ((P : ℝ) ^ (2 ^ r)) * (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) := by
        dsimp only [K_C]

private lemma p3_small_P (H : HypT12) (P0 : ℕ) :
    ∃ K_sm : ℝ, 0 < K_sm ∧ ∀ k r P : ℕ, ValidKR k r → 2 ≤ P → P < P0 →
      Finset.sum ((Fintype.piFinset (fun _ : Fin (2 ^ r) => primeSet P)).filter
          (fun x => powerDiff k r x ≠ 0))
        (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ))
      ≤ K_sm * ((P : ℝ) ^ (2 ^ r)) * (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) := by
  obtain ⟨C2, hC2_pos, hC2⟩ := H.lemma_1b_tau_rpow 2 1 (by omega) zero_lt_one
  obtain ⟨C3, hC3_pos, hC3⟩ := H.lemma_1b_tau_rpow 3 1 (by omega) zero_lt_one
  obtain ⟨C4, hC4_pos, hC4⟩ := H.lemma_1b_tau_rpow 4 1 (by omega) zero_lt_one
  let C_max := max C2 (max C3 C4)
  have hC_max_pos : 0 < C_max := lt_of_lt_of_le hC2_pos (le_max_left _ _)
  let M_val : ℝ := C_max * (8 * ((P0 : ℝ) ^ 4) + 1)
  have hlog2_pos : 0 < Real.log 2 := p3_log_two_pos
  have hlog2_lt1 : Real.log 2 < 1 := p3_log_two_lt_one
  let K_sm : ℝ := M_val / ((Real.log 2) ^ (3 : ℕ))
  refine ⟨K_sm, by positivity, fun k r P hkr hP2 hP_lt => ?_⟩
  obtain ⟨hk3, hk4, hr1, hr3, _⟩ := p3_validKR_bounds hkr
  let S := (Fintype.piFinset (fun _ : Fin (2 ^ r) => primeSet P)).filter
    (fun x => powerDiff k r x ≠ 0)
  have hterm : ∀ x ∈ S, (tauB (r + 1) (powerDiff k r x).natAbs : ℝ) ≤ M_val := by
    intro x hx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
    have hx_icc : ∀ i, x i ∈ Finset.Icc 1 P := fun i => (Finset.mem_filter.mp (hx.1 i)).1
    have hn1 : 1 ≤ (powerDiff k r x).natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hx.2)
    have hn_le : (powerDiff k r x).natAbs ≤ 8 * P ^ 4 := p3_powerDiff_natAbs_le_4 hkr x hx_icc
    have htau_le : (tauB (r + 1) (powerDiff k r x).natAbs : ℝ) ≤
        C_max * ((powerDiff k r x).natAbs : ℝ) := by
      have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hr_cases with rfl | rfl | rfl
      · simpa [Real.rpow_one] using le_trans (hC2 _ hn1)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · simpa [Real.rpow_one] using le_trans (hC3 _ hn1)
          (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity))
      · simpa [Real.rpow_one] using le_trans (hC4 _ hn1)
          (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity))
    have hP_le : ((powerDiff k r x).natAbs : ℝ) ≤ 8 * ((P0 : ℝ) ^ 4) + 1 := by
      have h1 : ((powerDiff k r x).natAbs : ℝ) ≤ 8 * ((P : ℝ) ^ 4) := by exact_mod_cast hn_le
      have h2 : (P : ℝ) ≤ (P0 : ℝ) := by exact_mod_cast (le_of_lt hP_lt)
      have h3 : (P : ℝ) ^ 4 ≤ (P0 : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg P) h2 4
      linarith
    exact le_trans htau_le (mul_le_mul_of_nonneg_left hP_le (le_of_lt hC_max_pos))
  have hcard : (S.card : ℝ) ≤ (P : ℝ) ^ (2 ^ r) := by
    have hsub : S ⊆ Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P) := by
      intro x hx
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
      rw [Fintype.mem_piFinset]
      exact fun i => (Finset.mem_filter.mp (hx.1 i)).1
    have h1 : S.card ≤ P ^ (2 ^ r) := by
      calc
        S.card ≤ (Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P)).card :=
          Finset.card_le_card hsub
        _ = P ^ (2 ^ r) := by simp
    exact_mod_cast h1
  have hrhs_ge : (Real.log 2) ^ (3 : ℕ) ≤
      if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1 := by
    split_ifs
    · have hlog_ge : Real.log 2 ≤ Real.log (P : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hP2)
      have hpow1 : (Real.log 2) ^ (3 : ℕ) ≤ (Real.log 2) ^ (k - 1) := by
        have hk_cases : k = 3 ∨ k = 4 := by omega
        rcases hk_cases with rfl | rfl
        · have : (Real.log 2) ^ 3 ≤ (Real.log 2) ^ 2 := by
            have hsq_nn : 0 ≤ (Real.log 2) ^ 2 := by positivity
            nlinarith
          exact this
        · exact le_rfl
      exact le_trans hpow1 (pow_le_pow_left₀ (le_of_lt hlog2_pos) hlog_ge (k - 1))
    · have h1 : (Real.log 2) ^ (3 : ℕ) ≤ (1 : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt hlog2_pos) (le_of_lt hlog2_lt1) 3
      simpa using h1
  calc
    Finset.sum S (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ))
      ≤ Finset.sum S (fun _ => M_val) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * M_val := by simp
    _ ≤ ((P : ℝ) ^ (2 ^ r)) * M_val := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = K_sm * ((P : ℝ) ^ (2 ^ r)) * ((Real.log 2) ^ (3 : ℕ)) := by
        dsimp only [K_sm]
        have hne : (Real.log 2) ^ (3 : ℕ) ≠ 0 := by positivity
        field_simp
    _ ≤ K_sm * ((P : ℝ) ^ (2 ^ r)) * (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) :=
        mul_le_mul_of_nonneg_left hrhs_ge (by positivity)

theorem lemma_9_prime_div_mean (H : HypT12) :
    ∃ K_div : ℝ, 0 < K_div ∧ ∀ k r P : ℕ, ValidKR k r → 2 ≤ P →
      Finset.sum ((Fintype.piFinset (fun _ : Fin (2 ^ r) => primeSet P)).filter
          (fun x => powerDiff k r x ≠ 0))
        (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ))
      ≤ K_div * ((P : ℝ) ^ (2 ^ r)) * (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) := by
  obtain ⟨B0, K8, P0, hB0_pos, hK8_pos, hP0_81, hthr, h8⟩ := p3_lemma_8 H
  obtain ⟨K_A, hKA_pos, hA⟩ := p3_partA H
  obtain ⟨K_C, hKC_pos, hC⟩ := p3_partC H B0 hB0_pos
  obtain ⟨K_sm, hKsm_pos, hsm⟩ := p3_small_P H P0
  let K_div : ℝ := max K_sm (K_A + K8 + K_C)
  have hKdiv_pos : 0 < K_div := lt_of_lt_of_le hKsm_pos (le_max_left _ _)
  refine ⟨K_div, hKdiv_pos, fun k r P hkr hP2 => ?_⟩
  by_cases hP_lt : P < P0
  · exact le_trans (hsm k r P hkr hP2 hP_lt) (by
      have hfac_nn : 0 ≤ (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) := by
        split_ifs
        · exact pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P))) _
        · exact zero_le_one
      have hK_le : K_sm ≤ K_div := le_max_left _ _
      gcongr)
  · have hP : P0 ≤ P := by omega
    have hP81 : 81 ≤ P := le_trans hP0_81 hP
    have hP8 : 8 ≤ P := by omega
    obtain ⟨ht1, hY3, hYhi⟩ := hthr P hP
    let Y_nat := ⌊p3_Y B0 P⌋₊
    let S_all := (Fintype.piFinset (fun _ : Fin (2 ^ r) => primeSet P)).filter
      (fun x => powerDiff k r x ≠ 0)
    let S_A := (Fintype.piFinset (fun _ : Fin (2 ^ r) => primeSet P)).filter
      (fun x => powerDiff k r x ≠ 0 ∧ ∃ i, (x i : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ))
    let S_B := (Fintype.piFinset (fun _ : Fin (2 ^ r) => Finset.Icc 1 P)).filter
      (fun x => powerDiff k r x ≠ 0 ∧
        (P : ℝ) ^ (1 / 16 : ℝ) < (p3_smoothPart Y_nat (powerDiff k r x).natAbs : ℝ))
    let S_C := (Fintype.piFinset (fun _ : Fin (2 ^ r) => primeSet P)).filter
      (fun x => powerDiff k r x ≠ 0 ∧
        (∀ i, (P : ℝ) ^ (1 / 4 : ℝ) < (x i : ℝ)) ∧
        (p3_smoothPart Y_nat (powerDiff k r x).natAbs : ℝ) ≤ (P : ℝ) ^ (1 / 16 : ℝ))
    have hcover : S_all ⊆ (S_A ∪ S_B) ∪ S_C := by
      intro x hx
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
      by_cases hsmall : ∃ i, (x i : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hx.1, hx.2, hsmall⟩))
      · push Not at hsmall
        by_cases hsm_big : (P : ℝ) ^ (1 / 16 : ℝ) < (p3_smoothPart Y_nat (powerDiff k r x).natAbs : ℝ)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i =>
              (Finset.mem_filter.mp (hx.1 i)).1), hx.2, hsm_big⟩))
        · push Not at hsm_big
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hx.1, hx.2, hsmall, hsm_big⟩)
    have hsum_union : ∀ (U V : Finset (Fin (2 ^ r) → ℕ)) (f0 : (Fin (2 ^ r) → ℕ) → ℝ),
        (∀ x, 0 ≤ f0 x) → Finset.sum (U ∪ V) f0 ≤ Finset.sum U f0 + Finset.sum V f0 := by
      intro U V f0 hf0
      have h := Finset.sum_union_inter (s₁ := U) (s₂ := V) (f := f0)
      have hinter : 0 ≤ Finset.sum (U ∩ V) f0 := Finset.sum_nonneg (fun x _ => hf0 x)
      linarith
    have hsum_split :
        Finset.sum S_all (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ)) ≤
          Finset.sum S_A (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ)) +
          Finset.sum S_B (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ)) +
          Finset.sum S_C (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ)) := by
      let f0 : (Fin (2 ^ r) → ℕ) → ℝ := fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ)
      have hf0_nn : ∀ x, 0 ≤ f0 x := fun _ => Nat.cast_nonneg _
      calc
        Finset.sum S_all f0
          ≤ Finset.sum ((S_A ∪ S_B) ∪ S_C) f0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun x _ _ => hf0_nn x)
        _ ≤ Finset.sum (S_A ∪ S_B) f0 + Finset.sum S_C f0 :=
            hsum_union (S_A ∪ S_B) S_C f0 hf0_nn
        _ ≤ (Finset.sum S_A f0 + Finset.sum S_B f0) + Finset.sum S_C f0 := by
            have h1 := hsum_union S_A S_B f0 hf0_nn
            linarith
    have hfac_ge1 : (1 : ℝ) ≤ (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) := by
      split_ifs
      · exact one_le_pow₀ (le_of_lt (p3_one_lt_log_of_ge_eight hP8))
      · exact le_rfl
    have hbound_A := hA k r P hkr hP8
    have hbound_B := h8 k r P hkr hP
    have hbound_C := hC k r P hkr hP81 ht1 hY3 hYhi
    have hbound_A' : Finset.sum S_A (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ)) ≤
        K_A * ((P : ℝ) ^ (2 ^ r)) * (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) := by
      calc
        Finset.sum S_A (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ))
          ≤ K_A * ((P : ℝ) ^ (2 ^ r)) := hbound_A
        _ = K_A * ((P : ℝ) ^ (2 ^ r)) * 1 := by ring
        _ ≤ K_A * ((P : ℝ) ^ (2 ^ r)) * (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) :=
            mul_le_mul_of_nonneg_left hfac_ge1 (by positivity)
    have hbound_B' : Finset.sum S_B (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ)) ≤
        K8 * ((P : ℝ) ^ (2 ^ r)) * (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) := by
      calc
        Finset.sum S_B (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ))
          ≤ K8 * ((P : ℝ) ^ (2 ^ r)) := hbound_B
        _ = K8 * ((P : ℝ) ^ (2 ^ r)) * 1 := by ring
        _ ≤ K8 * ((P : ℝ) ^ (2 ^ r)) * (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) :=
            mul_le_mul_of_nonneg_left hfac_ge1 (by positivity)
    have hK_le : K_A + K8 + K_C ≤ K_div := le_max_right _ _
    calc
      Finset.sum S_all (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ))
        ≤ Finset.sum S_A (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ)) +
          Finset.sum S_B (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ)) +
          Finset.sum S_C (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ)) := hsum_split
      _ ≤ K_A * ((P : ℝ) ^ (2 ^ r)) * (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) +
          K8 * ((P : ℝ) ^ (2 ^ r)) * (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) +
          K_C * ((P : ℝ) ^ (2 ^ r)) * (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) := by
          linarith
      _ = (K_A + K8 + K_C) * ((P : ℝ) ^ (2 ^ r)) *
            (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) := by ring
      _ ≤ K_div * ((P : ℝ) ^ (2 ^ r)) *
            (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) := by
          have hfac_nn : 0 ≤ (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1) := by linarith
          gcongr

end Track3

section Track4
structure HypT13 : Prop where
  lemma_2_prime_lower :
    ∃ c0 : ℝ, 0 < c0 ∧ ∃ P0 : ℕ, 3 ≤ P0 ∧ ∀ P : ℕ, P0 ≤ P →
      c0 * (P : ℝ) / Real.log (P : ℝ) ≤ ((primeSet P).card : ℝ)
  lemma_3_selberg_ap :
    ∃ C_AP : ℝ, 0 < C_AP ∧ ∀ P d a : ℕ, 3 ≤ P → 1 ≤ d →
      (d : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) → Nat.Coprime a d →
      (((primeSet P).filter (fun p => Nat.mod p d = Nat.mod a d)).card : ℝ) ≤
        C_AP * (P : ℝ) / ((Nat.totient d : ℝ) * Real.log (P : ℝ))
  lemma_9_prime_div_mean :
    ∃ K_div : ℝ, 0 < K_div ∧ ∀ k r P : ℕ, ValidKR k r → 2 ≤ P →
      Finset.sum ((Fintype.piFinset (fun _ : Fin (2 ^ r) => primeSet P)).filter
          (fun x => powerDiff k r x ≠ 0))
        (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ))
      ≤ K_div * ((P : ℝ) ^ (2 ^ r)) * (if r = 1 then (Real.log (P : ℝ)) ^ (k - 1) else 1)

private lemma p4_ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

private lemma p4_ePhase_conj (t : ℝ) :
    starRingEnd ℂ (ePhase t) = ePhase (-t) := by
  unfold ePhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma p4_ePhase_add (a b : ℝ) :
    ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma p4_ePhase_sub (a b : ℝ) :
    ePhase (a - b) = ePhase a * starRingEnd ℂ (ePhase b) := by
  rw [p4_ePhase_conj, sub_eq_add_neg, p4_ePhase_add]

private lemma p4_ePhase_cont (c : ℝ) :
    Continuous (fun θ : ℝ => ePhase (c * θ)) := by
  unfold ePhase
  fun_prop

private lemma p4_expSum_cont (A : Finset ℕ) (k : ℕ) :
    Continuous (expSum A k) := by
  unfold expSum
  exact continuous_finsetSum _ fun x _ => p4_ePhase_cont ((x ^ k : ℕ) : ℝ)

private lemma p4_neg_pow_inj {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (fun n : ℕ => -((n ^ k : ℕ) : ℤ)) := by
  intro x y h
  exact Nat.pow_left_injective (by omega : k ≠ 0) (Int.ofNat_inj.mp (neg_inj.mp h))

private lemma p4_powerSum_eq_conj (A : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    PrimePowerMoment.powerSum A k θ = starRingEnd ℂ (expSum A k θ) := by
  unfold PrimePowerMoment.powerSum PrimePowerMoment.wave expSum
  rw [Finset.sum_image (p4_neg_pow_inj hk).injOn, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [p4_ePhase_conj]
  unfold ePhase
  congr 1
  push_cast
  ring

private lemma p4_norm_powerSum (A : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    ‖PrimePowerMoment.powerSum A k θ‖ = ‖expSum A k θ‖ := by
  rw [p4_powerSum_eq_conj A hk θ, Complex.norm_conj]

private lemma p4_powMoment_eq_neg (A : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    powMoment A k m =
      intervalIntegral
        (fun α : ℝ =>
          ‖Finset.sum (A.image (fun x => -((x ^ k : ℕ) : ℤ)))
            (fun z => Complex.exp (((2 * Real.pi * (z : ℝ) * α : ℝ) : ℂ) * Complex.I))‖ ^ m)
        (0 : ℝ) 1 MeasureTheory.volume := by
  unfold powMoment
  refine intervalIntegral.integral_congr fun α _ => ?_
  have h := p4_norm_powerSum A hk α
  unfold PrimePowerMoment.powerSum PrimePowerMoment.wave at h
  rw [h]

private lemma p4_powMoment_solutions (A : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    powMoment A k (2 * s) = ((PrimePowerMoment.solutions A k s).card : ℝ) := by
  rw [p4_powMoment_eq_neg A hk (2 * s)]
  exact PrimePowerMoment.powerMoment_eq A k s hk

private lemma p4_powMoment_mono {A B : Finset ℕ} (hAB : A ⊆ B) {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    powMoment A k (2 * s) ≤ powMoment B k (2 * s) := by
  classical
  rw [p4_powMoment_solutions A hk s, p4_powMoment_solutions B hk s]
  exact_mod_cast Finset.card_le_card_of_injOn
    (fun z : PrimePowerMoment.Vec A s × PrimePowerMoment.Vec A s =>
      ((fun i => ⟨(z.1 i : ℕ), hAB (z.1 i).2⟩,
        fun i => ⟨(z.2 i : ℕ), hAB (z.2 i).2⟩) :
        PrimePowerMoment.Vec B s × PrimePowerMoment.Vec B s))
    (fun z hz => by
      rw [Finset.mem_coe, PrimePowerMoment.solutions, Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ _, hz.2⟩)
    (fun z₁ _ z₂ _ heq => by
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      ext i
      · exact congrArg (fun f => (f i : ℕ)) h1
      · exact congrArg (fun f => (f i : ℕ)) h2)

private lemma p4_powMoment_two (A : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) :
    powMoment A k 2 = (A.card : ℝ) := by
  classical
  change powMoment A k (2 * 1) = _
  rw [p4_powMoment_solutions A hk 1]
  have heq : PrimePowerMoment.solutions A k 1 =
      (Finset.univ : Finset (PrimePowerMoment.Vec A 1)).diag := by
    ext z
    simp only [PrimePowerMoment.solutions, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_diag, PrimePowerMoment.score, Fin.sum_univ_one]
    constructor
    · intro h
      funext i
      fin_cases i
      exact Subtype.ext (Nat.pow_left_injective (by omega : k ≠ 0) h)
    · intro h; rw [h]
  rw [heq]
  simp [PrimePowerMoment.Vec]

private lemma p4_powMoment_nonneg (A : Finset ℕ) (k m : ℕ) :
    0 ≤ powMoment A k m :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => pow_nonneg (norm_nonneg _) m

private lemma p4_powMoment_trivial (A : Finset ℕ) (k m : ℕ) :
    powMoment A k m ≤ (A.card : ℝ) ^ m := by
  have hcont : Continuous (fun θ : ℝ => ‖expSum A k θ‖ ^ m) :=
    (p4_expSum_cont A k).norm.pow m
  calc powMoment A k m
      ≤ intervalIntegral (fun _ : ℝ => (A.card : ℝ) ^ m) (0 : ℝ) 1 MeasureTheory.volume := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont.intervalIntegrable 0 1) intervalIntegrable_const fun θ _ => ?_
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ m
        calc ‖expSum A k θ‖
            ≤ Finset.sum A (fun x => ‖ePhase (((x ^ k : ℕ) : ℝ) * θ)‖) := norm_sum_le _ _
          _ = Finset.sum A (fun _ => (1 : ℝ)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [ePhase, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, Complex.I_re, Complex.I_im]
              norm_num
          _ = (A.card : ℝ) := by simp
    _ = (A.card : ℝ) ^ m := by simp

private def p4_hbox (P : ℕ) : Finset ℤ :=
  Finset.Icc (-((P - 1 : ℕ) : ℤ)) ((P - 1 : ℕ) : ℤ)

private lemma p4_hbox_card {P : ℕ} (hP : 1 ≤ P) :
    ((p4_hbox P).card : ℝ) ≤ 2 * (P : ℝ) := by
  have hc : (p4_hbox P).card ≤ 2 * P := by
    unfold p4_hbox
    rw [Int.card_Icc]
    omega
  exact_mod_cast hc

private def p4_childZ (S : Finset ℕ) (h : ℤ) : Finset ℕ :=
  by classical exact S.filter (fun x => ∃ y ∈ S, (y : ℤ) = (x : ℤ) + h)

private lemma p4_childZ_sub (S : Finset ℕ) (h : ℤ) :
    p4_childZ S h ⊆ S := by
  unfold p4_childZ
  exact Finset.filter_subset _ _

private lemma p4_childZ_mono {S T : Finset ℕ} (hST : S ⊆ T) (h : ℤ) :
    p4_childZ S h ⊆ p4_childZ T h := by
  intro x hx
  unfold p4_childZ at hx ⊢
  simp only [Finset.mem_filter] at hx ⊢
  obtain ⟨hxS, y, hyS, hy⟩ := hx
  exact ⟨hST hxS, y, hST hyS, hy⟩

private lemma p4_childZ_neg_mem {S : Finset ℕ} {h : ℤ} {x : ℕ}
    (hx : x ∈ p4_childZ S h) :
    ∃ y ∈ S, (y : ℤ) = (x : ℤ) + (if h < 0 then h else 0) := by
  unfold p4_childZ at hx
  simp only [Finset.mem_filter] at hx
  split_ifs with hlt
  · exact hx.2
  · exact ⟨x, hx.1, by ring⟩

private def p4_dfZ (f : ℤ → ℤ) (h : ℤ) (x : ℤ) : ℤ :=
  f (x + h) - f x

private def p4_f0 (k : ℕ) (x : ℤ) : ℤ :=
  x ^ k

private noncomputable def p4_waveZ (θ : ℝ) (S : Finset ℕ) (f : ℤ → ℤ) : ℂ :=
  Finset.sum S (fun x => ePhase (((f (x : ℤ)) : ℝ) * θ))

private lemma p4_waveZ_f0 (A : Finset ℕ) (k : ℕ) (θ : ℝ) :
    p4_waveZ θ A (p4_f0 k) = expSum A k θ := by
  unfold p4_waveZ expSum p4_f0
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  rfl

private lemma p4_waveZ_zero (θ : ℝ) (S : Finset ℕ) {f : ℤ → ℤ}
    (hf : ∀ x : ℤ, f x = 0) :
    (p4_waveZ θ S f).re = (S.card : ℝ) := by
  unfold p4_waveZ
  simp [hf, p4_ePhase_zero]

private lemma p4_waveZ_cont (S : Finset ℕ) (f : ℤ → ℤ) :
    Continuous (fun θ : ℝ => (p4_waveZ θ S f).re) := by
  unfold p4_waveZ
  exact Complex.continuous_re.comp
    (continuous_finsetSum _ fun x _ => p4_ePhase_cont (f (x : ℤ) : ℝ))

private lemma p4_waveZ_sq {P : ℕ} (_hP : 1 ≤ P) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 P) (f : ℤ → ℤ) (θ : ℝ) :
    ‖p4_waveZ θ S f‖ ^ 2 =
      Finset.sum (p4_hbox P) (fun h => (p4_waveZ θ (p4_childZ S h) (p4_dfZ f h)).re) := by
  classical
  have hpair : ‖p4_waveZ θ S f‖ ^ 2 =
      Finset.sum S (fun x => Finset.sum S (fun y =>
        (ePhase (((f (y : ℤ) - f (x : ℤ) : ℤ) : ℝ) * θ)).re)) := by
    calc ‖p4_waveZ θ S f‖ ^ 2
        = (p4_waveZ θ S f * starRingEnd ℂ (p4_waveZ θ S f)).re := by
            rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      _ = Finset.sum S (fun y => Finset.sum S (fun x =>
            (ePhase (((f (y : ℤ)) : ℝ) * θ) *
              starRingEnd ℂ (ePhase (((f (x : ℤ)) : ℝ) * θ))).re)) := by
            unfold p4_waveZ
            rw [map_sum, Finset.sum_mul, Complex.re_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum, Complex.re_sum]
      _ = Finset.sum S (fun x => Finset.sum S (fun y =>
            (ePhase (((f (y : ℤ) - f (x : ℤ) : ℤ) : ℝ) * θ)).re)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [← p4_ePhase_sub]
            congr 2
            push_cast
            ring
  have hrow : ∀ x ∈ S,
      Finset.sum S (fun y => (ePhase (((f (y : ℤ) - f (x : ℤ) : ℤ) : ℝ) * θ)).re) =
      Finset.sum (p4_hbox P) (fun h =>
        if ∃ y ∈ S, (y : ℤ) = (x : ℤ) + h then
          (ePhase (((p4_dfZ f h (x : ℤ)) : ℝ) * θ)).re
        else 0) := by
    intro x hx
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun y _ => (y : ℤ) - (x : ℤ)) ?_ ?_ ?_ ?_
    · intro y hy
      have hxI := Finset.mem_Icc.mp (hS hx)
      have hyI := Finset.mem_Icc.mp (hS hy)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      exact ⟨y, hy, by omega⟩
    · intro y₁ _ y₂ _ heq
      omega
    · intro h hh
      obtain ⟨_, y, hyS, hyEq⟩ := Finset.mem_filter.mp hh
      exact ⟨y, hyS, by omega⟩
    · intro y _
      unfold p4_dfZ
      have hxy : (x : ℤ) + ((y : ℤ) - (x : ℤ)) = (y : ℤ) := by ring
      rw [hxy]
  rw [hpair, Finset.sum_congr rfl hrow, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold p4_childZ p4_waveZ
  rw [Complex.re_sum, Finset.sum_filter]

private lemma p4_childZ_card_sum {P : ℕ} (hP : 1 ≤ P) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 P) :
    Finset.sum (p4_hbox P) (fun h => ((p4_childZ S h).card : ℝ)) = (S.card : ℝ) ^ 2 := by
  have h := p4_waveZ_sq hP hS (fun _ => 0) 0
  have hlhs : ‖p4_waveZ 0 S (fun _ => 0)‖ ^ 2 = (S.card : ℝ) ^ 2 := by
    unfold p4_waveZ
    simp [p4_ePhase_zero]
  rw [hlhs] at h
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun h' _ => ?_
  exact (p4_waveZ_zero 0 (p4_childZ S h') (fun _ => by unfold p4_dfZ; ring)).symm

private lemma p4_family_cs {ι : Type*} {P : ℕ} (hP : 1 ≤ P)
    (I : Finset ι) (S : ι → Finset ℕ) (f : ι → ℤ → ℤ) {M : ℝ}
    (hICard : (I.card : ℝ) ≤ M)
    (hS : ∀ i ∈ I, S i ⊆ Finset.Icc 1 P) (θ : ℝ) :
    (Finset.sum I (fun i => (p4_waveZ θ (S i) (f i)).re)) ^ 2 ≤
      M * Finset.sum I (fun i =>
        Finset.sum (p4_hbox P) (fun h =>
          (p4_waveZ θ (p4_childZ (S i) h) (p4_dfZ (f i) h)).re)) := by
  have hcs := PrimePowerHua.flatCS I (fun i => p4_waveZ θ (S i) (f i))
  have hnn : 0 ≤ Finset.sum I (fun i => ‖p4_waveZ θ (S i) (f i)‖ ^ 2) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine hcs.trans ?_
  refine (mul_le_mul_of_nonneg_right hICard hnn).trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun i hi => p4_waveZ_sq hP (hS i hi) (f i) θ

private def p4_joinUV {A : Finset ℕ} {r : ℕ} (hr : 1 ≤ r)
    (z : PrimePowerMoment.Vec A (2 ^ (r - 1)) × PrimePowerMoment.Vec A (2 ^ (r - 1))) :
    Fin (2 ^ r) → ℕ :=
  fun i =>
    if hi : i.1 < 2 ^ (r - 1) then
      (z.1 ⟨i.1, hi⟩ : ℕ)
    else
      have h2r : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
        cases r with
        | zero => omega
        | succ r' => simp [pow_succ, Nat.mul_two]
      (z.2 ⟨i.1 - 2 ^ (r - 1), by omega⟩ : ℕ)

private lemma p4_powerDiff_joinUV {A : Finset ℕ} {k r : ℕ} (hr : 1 ≤ r)
    (z : PrimePowerMoment.Vec A (2 ^ (r - 1)) × PrimePowerMoment.Vec A (2 ^ (r - 1))) :
    powerDiff k r (p4_joinUV hr z) = -PrimePowerMoment.diff A k (2 ^ (r - 1)) z := by
  have h2r : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
    cases r with
    | zero => omega
    | succ r' => simp [pow_succ, Nat.mul_two]
  unfold powerDiff PrimePowerMoment.diff PrimePowerMoment.score
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin (2 ^ r))) (fun i : Fin (2 ^ r) => i.1 < 2 ^ (r - 1))
    (fun i : Fin (2 ^ r) =>
      if i.1 < 2 ^ (r - 1) then ((p4_joinUV hr z i ^ k : ℕ) : ℤ)
      else -((p4_joinUV hr z i ^ k : ℕ) : ℤ))).symm
  rw [hsplit]
  have hL : Finset.sum ((Finset.univ : Finset (Fin (2 ^ r))).filter (fun i => i.1 < 2 ^ (r - 1)))
      (fun i => if i.1 < 2 ^ (r - 1) then ((p4_joinUV hr z i ^ k : ℕ) : ℤ)
        else -((p4_joinUV hr z i ^ k : ℕ) : ℤ)) =
      Finset.sum Finset.univ (fun j : Fin (2 ^ (r - 1)) => (((z.1 j : ℕ) ^ k : ℕ) : ℤ)) := by
    refine Finset.sum_bij
      (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (2 ^ (r - 1)))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ heq
      have hv := congrArg Fin.val heq
      exact Fin.ext hv
    · intro j _
      exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro i hi
      have hlt := (Finset.mem_filter.mp hi).2
      simp [p4_joinUV, hlt]
  have hR : Finset.sum ((Finset.univ : Finset (Fin (2 ^ r))).filter (fun i => ¬i.1 < 2 ^ (r - 1)))
      (fun i => if i.1 < 2 ^ (r - 1) then ((p4_joinUV hr z i ^ k : ℕ) : ℤ)
        else -((p4_joinUV hr z i ^ k : ℕ) : ℤ)) =
      Finset.sum Finset.univ (fun j : Fin (2 ^ (r - 1)) => -(((z.2 j : ℕ) ^ k : ℕ) : ℤ)) := by
    refine Finset.sum_bij
      (fun i hi => (⟨i.1 - 2 ^ (r - 1), by
        have hge := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (2 ^ (r - 1)))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨j.1 + 2 ^ (r - 1), by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
      ext; dsimp only; omega
    · intro i hi
      have hge := (Finset.mem_filter.mp hi).2
      simp [p4_joinUV, hge]
  rw [hL, hR, Finset.sum_neg_distrib]
  push_cast
  ring

private lemma p4_atom_integral (A : Finset ℕ) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (m : ℤ) :
    intervalIntegral (fun θ : ℝ => (ePhase ((m : ℝ) * θ)).re * ‖expSum A k θ‖ ^ (2 ^ r))
      (0 : ℝ) 1 MeasureTheory.volume =
    Finset.sum (Fintype.piFinset (fun _ : Fin (2 ^ r) => A))
      (fun y => if m = powerDiff k r y then (1 : ℝ) else 0) := by
  classical
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    cases r with
    | zero => omega
    | succ r' => simp [pow_succ']
  have hint :
      intervalIntegral (fun θ : ℝ => (ePhase ((m : ℝ) * θ)).re * ‖expSum A k θ‖ ^ (2 ^ r))
        (0 : ℝ) 1 MeasureTheory.volume =
      intervalIntegral (fun θ : ℝ =>
        (PrimePowerMoment.E θ (-m)).re *
          ‖PrimePowerMoment.powerSum A k θ‖ ^ (2 * 2 ^ (r - 1)))
        (0 : ℝ) 1 MeasureTheory.volume := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [p4_norm_powerSum A hk θ, ← h2r]
    congr 1
    unfold PrimePowerMoment.E PrimePowerMoment.wave ePhase
    congr 2
    push_cast
    ring
  rw [hint, PrimePowerMoment.mixed_atom A hk (2 ^ (r - 1)) (-m)]
  have h2r' : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by omega
  refine Finset.sum_bij (fun z _ => p4_joinUV hr z) ?_ ?_ ?_ ?_
  · intro z _
    refine Fintype.mem_piFinset.mpr fun i => ?_
    unfold p4_joinUV
    split_ifs with hi
    · exact (z.1 ⟨i.1, hi⟩).2
    · exact (z.2 ⟨i.1 - 2 ^ (r - 1), by omega⟩).2
  · intro z₁ _ z₂ _ heq
    ext i
    · have hv := congrFun heq ⟨i.1, by omega⟩
      simp only [p4_joinUV, i.2, dite_true] at hv
      exact hv
    · have hge : ¬(i.1 + 2 ^ (r - 1)) < 2 ^ (r - 1) := by omega
      have hv := congrFun heq ⟨i.1 + 2 ^ (r - 1), by omega⟩
      simp only [p4_joinUV, hge, dite_false] at hv
      have hidx : (⟨i.1 + 2 ^ (r - 1) - 2 ^ (r - 1), by omega⟩ : Fin (2 ^ (r - 1))) = i := by
        ext; dsimp only; omega
      rw [hidx] at hv
      exact hv
  · intro y hy
    have hyA := Fintype.mem_piFinset.mp hy
    refine ⟨(fun i => ⟨y ⟨i.1, by omega⟩, hyA _⟩,
             fun i => ⟨y ⟨i.1 + 2 ^ (r - 1), by omega⟩, hyA _⟩),
      Finset.mem_univ _, ?_⟩
    funext i
    unfold p4_joinUV
    split_ifs with hi
    · rfl
    · dsimp only
      congr 1
      ext
      dsimp only
      omega
  · intro z _
    rw [p4_powerDiff_joinUV hr z]
    by_cases h : m = -PrimePowerMoment.diff A k (2 ^ (r - 1)) z
    · have h' : -m = PrimePowerMoment.diff A k (2 ^ (r - 1)) z := by omega
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : -m ≠ PrimePowerMoment.diff A k (2 ^ (r - 1)) z := by omega
      rw [ite_eq_right h, ite_eq_right h']

private lemma p4_mixed_sum_eq {ι : Type*} (I : Finset ι)
    (S : ι → Finset ℕ) (f : ι → ℤ → ℤ)
    (A : Finset ℕ) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    intervalIntegral (fun θ : ℝ =>
        (Finset.sum I (fun i => (p4_waveZ θ (S i) (f i)).re)) * ‖expSum A k θ‖ ^ (2 ^ r))
      (0 : ℝ) 1 MeasureTheory.volume =
    Finset.sum (Fintype.piFinset (fun _ : Fin (2 ^ r) => A)) (fun y =>
      Finset.sum I (fun i => Finset.sum (S i) (fun x =>
        if f i (x : ℤ) = powerDiff k r y then (1 : ℝ) else 0))) := by
  have hU : Continuous (fun θ : ℝ => ‖expSum A k θ‖ ^ (2 ^ r)) :=
    (p4_expSum_cont A k).norm.pow (2 ^ r)
  have hatom : ∀ i : ι, ∀ x : ℕ,
      Continuous (fun θ : ℝ => (ePhase (((f i (x : ℤ)) : ℝ) * θ)).re * ‖expSum A k θ‖ ^ (2 ^ r)) :=
    fun i x => (Complex.continuous_re.comp (p4_ePhase_cont (f i (x : ℤ) : ℝ))).mul hU
  have heq : (fun θ : ℝ =>
        (Finset.sum I (fun i => (p4_waveZ θ (S i) (f i)).re)) * ‖expSum A k θ‖ ^ (2 ^ r)) =
      (fun θ : ℝ => Finset.sum I (fun i => Finset.sum (S i) (fun x =>
        (ePhase (((f i (x : ℤ)) : ℝ) * θ)).re * ‖expSum A k θ‖ ^ (2 ^ r)))) := by
    ext θ
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold p4_waveZ
    rw [Complex.re_sum, Finset.sum_mul]
  rw [heq, intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_finsetSum _ fun x _ => hatom i x).intervalIntegrable 0 1]
  have hrow : ∀ i ∈ I,
      intervalIntegral (fun θ : ℝ => Finset.sum (S i) (fun x =>
          (ePhase (((f i (x : ℤ)) : ℝ) * θ)).re * ‖expSum A k θ‖ ^ (2 ^ r)))
        (0 : ℝ) 1 MeasureTheory.volume =
      Finset.sum (Fintype.piFinset (fun _ : Fin (2 ^ r) => A)) (fun y =>
        Finset.sum (S i) (fun x => if f i (x : ℤ) = powerDiff k r y then (1 : ℝ) else 0)) := by
    intro i _
    rw [intervalIntegral.integral_finsetSum fun x _ => (hatom i x).intervalIntegrable 0 1]
    simp_rw [p4_atom_integral A hk hr]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm]

private lemma p4_dfZ_abs (g : ℤ → ℤ) {h : ℤ} (_hh : h ≠ 0) (x : ℤ) :
    p4_dfZ g h x =
      (if h < 0 then (-1 : ℤ) else 1) *
        p4_dfZ g (h.natAbs : ℤ) (x + if h < 0 then h else 0) := by
  unfold p4_dfZ
  split_ifs with hlt
  · have ha : (h.natAbs : ℤ) = -h := Int.ofNat_natAbs_of_nonpos hlt.le
    rw [ha]; ring
  · have ha : (h.natAbs : ℤ) = h := Int.ofNat_natAbs_of_nonneg (not_lt.mp hlt)
    rw [ha]; ring

private lemma p4_dfZ_smul (c : ℤ) (g : ℤ → ℤ) (h x : ℤ) :
    p4_dfZ (fun y => c * g y) h x = c * p4_dfZ g h x := by
  unfold p4_dfZ; ring

private lemma p4_dfZ_shift (d : ℤ) (g : ℤ → ℤ) (h x : ℤ) :
    p4_dfZ (fun y => g (y + d)) h x = p4_dfZ g h (x + d) := by
  unfold p4_dfZ
  dsimp only
  have h1 : x + h + d = x + d + h := by ring
  rw [h1]

private lemma p4_f1_eq_hua (k a u : ℕ) :
    p4_dfZ (p4_f0 k) (a : ℤ) (u : ℤ) = PrimePowerHua.F1 k a u := by
  unfold p4_dfZ p4_f0 PrimePowerHua.F1 PrimePowerHua.df PrimePowerHua.monomial
  push_cast
  rfl

private lemma p4_f2_eq_hua (k a b u : ℕ) :
    p4_dfZ (p4_dfZ (p4_f0 k) (a : ℤ)) (b : ℤ) (u : ℤ) = PrimePowerHua.F2 k (a, b) u := by
  unfold p4_dfZ p4_f0 PrimePowerHua.F2 PrimePowerHua.df PrimePowerHua.monomial
  push_cast
  rfl

private lemma p4_f3_eq_hua (k a b c u : ℕ) :
    p4_dfZ (p4_dfZ (p4_dfZ (p4_f0 k) (a : ℤ)) (b : ℤ)) (c : ℤ) (u : ℤ) =
      PrimePowerHua.F3 k (a, (b, c)) u := by
  unfold p4_dfZ p4_f0 PrimePowerHua.F3 PrimePowerHua.df PrimePowerHua.monomial
  push_cast
  rfl

private lemma p4_f1_pos_dvd {k a : ℕ} (hk : k = 3 ∨ k = 4) (ha : 0 < a) (u : ℕ) :
    0 < PrimePowerHua.F1 k a u ∧ ((a : ℤ) ∣ PrimePowerHua.F1 k a u) := by
  have ha' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  have hu' : (0 : ℤ) ≤ (u : ℤ) := by positivity
  rcases hk with rfl | rfl
  · have hid : PrimePowerHua.F1 3 a u =
        (a : ℤ) * (3 * (u : ℤ) ^ 2 + 3 * (u : ℤ) * (a : ℤ) + (a : ℤ) ^ 2) := by
      unfold PrimePowerHua.F1 PrimePowerHua.df PrimePowerHua.monomial
      push_cast; ring
    rw [hid]
    exact ⟨by positivity, dvd_mul_right _ _⟩
  · have hid : PrimePowerHua.F1 4 a u =
        (a : ℤ) * (4 * (u : ℤ) ^ 3 + 6 * (u : ℤ) ^ 2 * (a : ℤ) +
          4 * (u : ℤ) * (a : ℤ) ^ 2 + (a : ℤ) ^ 3) := by
      unfold PrimePowerHua.F1 PrimePowerHua.df PrimePowerHua.monomial
      push_cast; ring
    rw [hid]
    exact ⟨by positivity, dvd_mul_right _ _⟩

private lemma p4_f2_pos_dvd {k a b : ℕ} (hk : k = 3 ∨ k = 4)
    (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    0 < PrimePowerHua.F2 k (a, b) u ∧ (((a * b : ℕ) : ℤ) ∣ PrimePowerHua.F2 k (a, b) u) := by
  have ha' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  have hb' : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hu' : (0 : ℤ) ≤ (u : ℤ) := by positivity
  rcases hk with rfl | rfl
  · have hid : PrimePowerHua.F2 3 (a, b) u =
        ((a * b : ℕ) : ℤ) * (6 * (u : ℤ) + 3 * (a : ℤ) + 3 * (b : ℤ)) := by
      unfold PrimePowerHua.F2 PrimePowerHua.df PrimePowerHua.monomial
      push_cast; ring
    rw [hid]
    exact ⟨by positivity, dvd_mul_right _ _⟩
  · have hid : PrimePowerHua.F2 4 (a, b) u =
        ((a * b : ℕ) : ℤ) * (12 * (u : ℤ) ^ 2 + 12 * (u : ℤ) * (a : ℤ) +
          12 * (u : ℤ) * (b : ℤ) + 4 * (a : ℤ) ^ 2 +
          6 * (a : ℤ) * (b : ℤ) + 4 * (b : ℤ) ^ 2) := by
      unfold PrimePowerHua.F2 PrimePowerHua.df PrimePowerHua.monomial
      push_cast; ring
    rw [hid]
    exact ⟨by positivity, dvd_mul_right _ _⟩

private lemma p4_f3_pos_dvd {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (u : ℕ) :
    0 < PrimePowerHua.F3 4 (a, (b, c)) u ∧
      (((a * b * c : ℕ) : ℤ) ∣ PrimePowerHua.F3 4 (a, (b, c)) u) := by
  have ha' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  have hb' : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hc' : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc
  have hu' : (0 : ℤ) ≤ (u : ℤ) := by positivity
  have hid : PrimePowerHua.F3 4 (a, (b, c)) u =
      ((a * b * c : ℕ) : ℤ) * (24 * (u : ℤ) + 12 * (a : ℤ) + 12 * (b : ℤ) + 12 * (c : ℤ)) := by
    unfold PrimePowerHua.F3 PrimePowerHua.df PrimePowerHua.monomial
    push_cast; ring
  rw [hid]
  exact ⟨by positivity, dvd_mul_right _ _⟩

private lemma p4_unit_sign_mul_ne_zero {s : ℤ} (hs : s = 1 ∨ s = -1) {v : ℤ} (hv : 0 < v) :
    s * v ≠ 0 := by
  rcases hs with rfl | rfl <;> omega

private lemma p4_unit_sign_natAbs {s : ℤ} (hs : s = 1 ∨ s = -1) {v : ℤ} (_hv : 0 < v) :
    (s * v).natAbs = v.natAbs := by
  rcases hs with rfl | rfl <;> simp

private lemma p4_tauB_two {D : ℕ} (_hD : 1 ≤ D) :
    D.divisors.card = tauB 2 D := by
  simp only [tauB]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := Nat.pos_of_mem_divisors hd |>.ne'
  simp [hd0]

private def p4_divPairs (D : ℕ) : Finset (ℕ × ℕ) :=
  D.divisors.biUnion (fun u => u.divisors.image (fun a => (a, u / a)))

private lemma p4_mem_divPairs {D a b : ℕ} (hD : 1 ≤ D) (hab : a * b ∣ D) :
    (a, b) ∈ p4_divPairs D := by
  have hu_mem : a * b ∈ D.divisors := Nat.mem_divisors.mpr ⟨hab, by omega⟩
  have hu_pos : 0 < a * b := Nat.pos_of_mem_divisors hu_mem
  have ha_pos : 0 < a := Nat.pos_of_mul_pos_right hu_pos
  have ha_mem : a ∈ (a * b).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_mul_right a b, hu_pos.ne'⟩
  unfold p4_divPairs
  refine Finset.mem_biUnion.mpr ⟨a * b, hu_mem, ?_⟩
  refine Finset.mem_image.mpr ⟨a, ha_mem, ?_⟩
  rw [Nat.mul_div_right b ha_pos]

private lemma p4_divPairs_card {D : ℕ} (_hD : 1 ≤ D) :
    (p4_divPairs D).card ≤ tauB 3 D := by
  unfold p4_divPairs
  calc (D.divisors.biUnion (fun u => u.divisors.image (fun a => (a, u / a)))).card
      ≤ Finset.sum D.divisors (fun u => (u.divisors.image (fun a => (a, u / a))).card) :=
        Finset.card_biUnion_le
    _ ≤ Finset.sum D.divisors (fun u => u.divisors.card) :=
        Finset.sum_le_sum fun u _ => Finset.card_image_le
    _ = Finset.sum D.divisors (fun u => tauB 2 u) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        exact p4_tauB_two (Nat.pos_of_mem_divisors hu)
    _ = tauB 3 D := rfl

private def p4_divTriples (D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  D.divisors.biUnion (fun u => (p4_divPairs u).image (fun p => (p.1, p.2, u / (p.1 * p.2))))

private lemma p4_mem_divTriples {D a b c : ℕ} (hD : 1 ≤ D) (habc : a * b * c ∣ D) :
    (a, (b, c)) ∈ p4_divTriples D := by
  have hu_mem : a * b * c ∈ D.divisors := Nat.mem_divisors.mpr ⟨habc, by omega⟩
  have hu_pos : 1 ≤ a * b * c := Nat.pos_of_mem_divisors hu_mem
  have hab_pos : 0 < a * b := Nat.pos_of_mul_pos_right hu_pos
  have hp_mem : (a, b) ∈ p4_divPairs (a * b * c) :=
    p4_mem_divPairs hu_pos (dvd_mul_right (a * b) c)
  unfold p4_divTriples
  refine Finset.mem_biUnion.mpr ⟨a * b * c, hu_mem, ?_⟩
  refine Finset.mem_image.mpr ⟨(a, b), hp_mem, ?_⟩
  dsimp only
  rw [Nat.mul_div_right c hab_pos]

private lemma p4_divTriples_card {D : ℕ} (_hD : 1 ≤ D) :
    (p4_divTriples D).card ≤ tauB 4 D := by
  unfold p4_divTriples
  calc (D.divisors.biUnion
          (fun u => (p4_divPairs u).image (fun p => (p.1, p.2, u / (p.1 * p.2))))).card
      ≤ Finset.sum D.divisors
          (fun u => ((p4_divPairs u).image (fun p => (p.1, p.2, u / (p.1 * p.2)))).card) :=
        Finset.card_biUnion_le
    _ ≤ Finset.sum D.divisors (fun u => (p4_divPairs u).card) :=
        Finset.sum_le_sum fun u _ => Finset.card_image_le
    _ ≤ Finset.sum D.divisors (fun u => tauB 3 u) :=
        Finset.sum_le_sum fun u hu => p4_divPairs_card (Nat.pos_of_mem_divisors hu)
    _ = tauB 4 D := rfl

private lemma p4_natAbs_fiber_one {P a : ℕ} :
    ((p4_hbox P).filter (fun h => h.natAbs = a)).card ≤ 2 := by
  classical
  have hsub : (p4_hbox P).filter (fun h => h.natAbs = a) ⊆ {(a : ℤ), -(a : ℤ)} := by
    intro h hh
    have heq : h.natAbs = a := (Finset.mem_filter.mp hh).2
    rcases Int.natAbs_eq h with h1 | h1 <;> simp [heq] at h1 <;> simp [h1]
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma p4_signed_div_one (P : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    (((p4_hbox P).filter (fun h => h ≠ 0 ∧ h.natAbs ∣ D)).card : ℝ) ≤
      2 * (tauB 2 D : ℝ) := by
  classical
  let Q := (p4_hbox P).filter (fun h => h ≠ 0 ∧ h.natAbs ∣ D)
  have hmaps : Set.MapsTo Int.natAbs (↑Q : Set ℤ) (↑D.divisors : Set ℕ) := by
    intro h hh
    obtain ⟨_, _, hdvd⟩ := Finset.mem_filter.mp hh
    exact Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
  have hcnt : Q.card ≤ 2 * D.divisors.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc Finset.sum D.divisors (fun a => (Q.filter (fun h => h.natAbs = a)).card)
        ≤ Finset.sum D.divisors (fun _ => 2) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hsub : Q.filter (fun h => h.natAbs = a) ⊆ (p4_hbox P).filter (fun h => h.natAbs = a) := by
            intro h hh
            obtain ⟨hhQ, ha⟩ := Finset.mem_filter.mp hh
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hhQ).1, ha⟩
          exact (Finset.card_le_card hsub).trans p4_natAbs_fiber_one
      _ = 2 * D.divisors.card := by simp [Nat.mul_comm]
  rw [← p4_tauB_two hD]
  exact_mod_cast hcnt

private lemma p4_signed_div_two (P : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    ((((p4_hbox P ×ˢ p4_hbox P).filter
        (fun z => z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1.natAbs * z.2.natAbs ∣ D)).card : ℝ)) ≤
      4 * (tauB 3 D : ℝ) := by
  classical
  let Q := (p4_hbox P ×ˢ p4_hbox P).filter
    (fun z => z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1.natAbs * z.2.natAbs ∣ D)
  let φ : ℤ × ℤ → ℕ × ℕ := fun z => (z.1.natAbs, z.2.natAbs)
  have hmaps : Set.MapsTo φ (↑Q : Set (ℤ × ℤ)) (↑(p4_divPairs D) : Set (ℕ × ℕ)) := by
    intro z hz
    obtain ⟨_, _, _, hdvd⟩ := Finset.mem_filter.mp hz
    exact p4_mem_divPairs hD hdvd
  have hcnt : Q.card ≤ 4 * (p4_divPairs D).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc Finset.sum (p4_divPairs D) (fun p => (Q.filter (fun z => φ z = p)).card)
        ≤ Finset.sum (p4_divPairs D) (fun _ => 4) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hsub : Q.filter (fun z => φ z = p) ⊆
              ((p4_hbox P).filter (fun h => h.natAbs = p.1)) ×ˢ
                ((p4_hbox P).filter (fun h => h.natAbs = p.2)) := by
            intro z hz
            obtain ⟨hzQ, hp⟩ := Finset.mem_filter.mp hz
            obtain ⟨hzP, _⟩ := Finset.mem_filter.mp hzQ
            obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzP
            exact Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hz1, congrArg Prod.fst hp⟩,
               Finset.mem_filter.mpr ⟨hz2, congrArg Prod.snd hp⟩⟩
          calc (Q.filter (fun z => φ z = p)).card
              ≤ (((p4_hbox P).filter (fun h => h.natAbs = p.1)) ×ˢ
                  ((p4_hbox P).filter (fun h => h.natAbs = p.2))).card := Finset.card_le_card hsub
            _ = ((p4_hbox P).filter (fun h => h.natAbs = p.1)).card *
                  ((p4_hbox P).filter (fun h => h.natAbs = p.2)).card := Finset.card_product _ _
            _ ≤ 2 * 2 := Nat.mul_le_mul p4_natAbs_fiber_one p4_natAbs_fiber_one
            _ = 4 := rfl
      _ = 4 * (p4_divPairs D).card := by simp [Nat.mul_comm]
  exact_mod_cast hcnt.trans (Nat.mul_le_mul_left 4 (p4_divPairs_card hD))

private lemma p4_signed_div_three (P : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    ((((p4_hbox P ×ˢ (p4_hbox P ×ˢ p4_hbox P)).filter
        (fun z => z.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.2.2 ≠ 0 ∧
          z.1.natAbs * z.2.1.natAbs * z.2.2.natAbs ∣ D)).card : ℝ)) ≤
      8 * (tauB 4 D : ℝ) := by
  classical
  let Q := (p4_hbox P ×ˢ (p4_hbox P ×ˢ p4_hbox P)).filter
    (fun z => z.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.2.2 ≠ 0 ∧
      z.1.natAbs * z.2.1.natAbs * z.2.2.natAbs ∣ D)
  let φ : ℤ × ℤ × ℤ → ℕ × ℕ × ℕ := fun z => (z.1.natAbs, (z.2.1.natAbs, z.2.2.natAbs))
  have hmaps : Set.MapsTo φ (↑Q : Set (ℤ × ℤ × ℤ)) (↑(p4_divTriples D) : Set (ℕ × ℕ × ℕ)) := by
    intro z hz
    obtain ⟨_, _, _, _, hdvd⟩ := Finset.mem_filter.mp hz
    exact p4_mem_divTriples hD hdvd
  have hcnt : Q.card ≤ 8 * (p4_divTriples D).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc Finset.sum (p4_divTriples D) (fun p => (Q.filter (fun z => φ z = p)).card)
        ≤ Finset.sum (p4_divTriples D) (fun _ => 8) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hsub : Q.filter (fun z => φ z = p) ⊆
              ((p4_hbox P).filter (fun h => h.natAbs = p.1)) ×ˢ
                (((p4_hbox P).filter (fun h => h.natAbs = p.2.1)) ×ˢ
                  ((p4_hbox P).filter (fun h => h.natAbs = p.2.2))) := by
            intro z hz
            obtain ⟨hzQ, hp⟩ := Finset.mem_filter.mp hz
            obtain ⟨hzP, _⟩ := Finset.mem_filter.mp hzQ
            obtain ⟨hz1, hz23⟩ := Finset.mem_product.mp hzP
            obtain ⟨hz2, hz3⟩ := Finset.mem_product.mp hz23
            have hp23 := congrArg Prod.snd hp
            exact Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hz1, congrArg Prod.fst hp⟩,
               Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨hz2, congrArg Prod.fst hp23⟩,
                 Finset.mem_filter.mpr ⟨hz3, congrArg Prod.snd hp23⟩⟩⟩
          calc (Q.filter (fun z => φ z = p)).card
              ≤ (((p4_hbox P).filter (fun h => h.natAbs = p.1)) ×ˢ
                  (((p4_hbox P).filter (fun h => h.natAbs = p.2.1)) ×ˢ
                    ((p4_hbox P).filter (fun h => h.natAbs = p.2.2)))).card := Finset.card_le_card hsub
            _ = ((p4_hbox P).filter (fun h => h.natAbs = p.1)).card *
                  (((p4_hbox P).filter (fun h => h.natAbs = p.2.1)).card *
                    ((p4_hbox P).filter (fun h => h.natAbs = p.2.2)).card) := by
                rw [Finset.card_product, Finset.card_product]
            _ ≤ 2 * (2 * 2) :=
                Nat.mul_le_mul p4_natAbs_fiber_one
                  (Nat.mul_le_mul p4_natAbs_fiber_one p4_natAbs_fiber_one)
            _ = 8 := rfl
      _ = 8 * (p4_divTriples D).card := by simp [Nat.mul_comm]
  exact_mod_cast hcnt.trans (Nat.mul_le_mul_left 8 (p4_divTriples_card hD))

private lemma p4_hits_r1 {P k : ℕ} (hk : k = 3 ∨ k = 4) (A : Finset ℕ) (T : ℤ) :
    Finset.sum ((p4_hbox P).filter (fun h => h ≠ 0)) (fun h =>
      Finset.sum (p4_childZ A h) (fun x =>
        if p4_dfZ (p4_f0 k) h (x : ℤ) = T then (1 : ℝ) else 0)) ≤
    if T = 0 then 0 else 2 * (tauB 2 T.natAbs : ℝ) := by
  classical
  let Iz := (p4_hbox P).filter (fun h => h ≠ 0)
  have hval : ∀ h ∈ Iz, ∀ x ∈ p4_childZ A h,
      ∃ u : ℕ, (u : ℤ) = (x : ℤ) + (if h < 0 then h else 0) ∧
        p4_dfZ (p4_f0 k) h (x : ℤ) =
          (if h < 0 then (-1 : ℤ) else 1) * PrimePowerHua.F1 k h.natAbs u := by
    intro h hh x hx
    have hh0 : h ≠ 0 := (Finset.mem_filter.mp hh).2
    obtain ⟨u, _, hu⟩ := p4_childZ_neg_mem hx
    refine ⟨u, hu, ?_⟩
    rw [p4_dfZ_abs (p4_f0 k) hh0 (x : ℤ), ← hu, p4_f1_eq_hua]
  split_ifs with hT0
  · subst T
    refine le_of_eq (Finset.sum_eq_zero fun h hh => Finset.sum_eq_zero fun x hx => ?_)
    have hh0 : h ≠ 0 := (Finset.mem_filter.mp hh).2
    obtain ⟨u, _, hfeq⟩ := hval h hh x hx
    have hpos := (p4_f1_pos_dvd hk (Int.natAbs_pos.mpr hh0) u).1
    have hsgn : (if h < 0 then (-1 : ℤ) else 1) = 1 ∨ (if h < 0 then (-1 : ℤ) else 1) = -1 := by
      split_ifs <;> simp
    rw [hfeq, ite_eq_right (p4_unit_sign_mul_ne_zero hsgn hpos)]
  · have hD : 1 ≤ T.natAbs := Int.natAbs_pos.mpr hT0
    let Q := (p4_hbox P).filter (fun h => h ≠ 0 ∧ h.natAbs ∣ T.natAbs)
    calc Finset.sum Iz (fun h => Finset.sum (p4_childZ A h)
            (fun x => if p4_dfZ (p4_f0 k) h (x : ℤ) = T then (1 : ℝ) else 0))
        ≤ Finset.sum Iz (fun h => if h ∈ Q then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hh0 : h ≠ 0 := (Finset.mem_filter.mp hh).2
          have ha : 0 < h.natAbs := Int.natAbs_pos.mpr hh0
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          by_cases hQ : h ∈ Q
          · rw [ite_eq_left hQ]
            have hle1 : ((p4_childZ A h).filter
                (fun x : ℕ => p4_dfZ (p4_f0 k) h (x : ℤ) = T)).card ≤ 1 := by
              refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => ?_
              obtain ⟨hx₁c, he₁⟩ := Finset.mem_filter.mp hx₁
              obtain ⟨hx₂c, he₂⟩ := Finset.mem_filter.mp hx₂
              obtain ⟨u₁, hu₁, hf₁⟩ := hval h hh x₁ hx₁c
              obtain ⟨u₂, hu₂, hf₂⟩ := hval h hh x₂ hx₂c
              have hsgn : (if h < 0 then (-1 : ℤ) else 1) ≠ 0 := by split_ifs <;> decide
              have hF : PrimePowerHua.F1 k h.natAbs u₁ = PrimePowerHua.F1 k h.natAbs u₂ :=
                mul_left_cancel₀ hsgn (hf₁.symm.trans (he₁.trans (he₂.symm.trans hf₂)))
              have hu_eq : u₁ = u₂ := (PrimePowerHua.first_mono hk ha).injective hF
              omega
            exact_mod_cast hle1
          · rw [ite_eq_right hQ]
            have hemp : (p4_childZ A h).filter
                (fun x : ℕ => p4_dfZ (p4_f0 k) h (x : ℤ) = T) = ∅ := by
              refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hQ ?_
              obtain ⟨hxc, he⟩ := Finset.mem_filter.mp hx
              obtain ⟨u, _, hf⟩ := hval h hh x hxc
              obtain ⟨hpos, hdvd⟩ := p4_f1_pos_dvd hk ha u
              have hsgn : (if h < 0 then (-1 : ℤ) else 1) = 1 ∨
                  (if h < 0 then (-1 : ℤ) else 1) = -1 := by split_ifs <;> simp
              have habs : (PrimePowerHua.F1 k h.natAbs u).natAbs = T.natAbs := by
                rw [← he, hf, p4_unit_sign_natAbs hsgn hpos]
              have hdvd' : h.natAbs ∣ T.natAbs := by
                rw [← habs]; exact Int.natCast_dvd.mp hdvd
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, hh0, hdvd'⟩
            simp [hemp]
      _ ≤ (Q.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_card (fun h hh => (Finset.mem_filter.mp hh).2)
      _ ≤ 2 * (tauB 2 T.natAbs : ℝ) := p4_signed_div_one P hD

private lemma p4_hits_r2 {P k : ℕ} (hk : k = 3 ∨ k = 4) (A : Finset ℕ) (T : ℤ) :
    Finset.sum ((p4_hbox P ×ˢ p4_hbox P).filter (fun z => z.1 ≠ 0 ∧ z.2 ≠ 0)) (fun z =>
      Finset.sum (p4_childZ (p4_childZ A z.1) z.2) (fun x =>
        if p4_dfZ (p4_dfZ (p4_f0 k) z.1) z.2 (x : ℤ) = T then (1 : ℝ) else 0)) ≤
    if T = 0 then 0 else 4 * (tauB 3 T.natAbs : ℝ) := by
  classical
  let Iz := (p4_hbox P ×ˢ p4_hbox P).filter (fun z => z.1 ≠ 0 ∧ z.2 ≠ 0)
  have hval : ∀ z ∈ Iz, ∀ x ∈ p4_childZ (p4_childZ A z.1) z.2,
      ∃ u : ℕ,
        (u : ℤ) = (x : ℤ) + (if z.1 < 0 then z.1 else 0) + (if z.2 < 0 then z.2 else 0) ∧
        p4_dfZ (p4_dfZ (p4_f0 k) z.1) z.2 (x : ℤ) =
          ((if z.1 < 0 then (-1 : ℤ) else 1) * (if z.2 < 0 then (-1 : ℤ) else 1)) *
            PrimePowerHua.F2 k (z.1.natAbs, z.2.natAbs) u := by
    intro z hz x hx
    obtain ⟨_, hz1, hz2⟩ := Finset.mem_filter.mp hz
    obtain ⟨y, hy, hyEq⟩ := p4_childZ_neg_mem hx
    obtain ⟨u, _, huEq⟩ := p4_childZ_neg_mem hy
    refine ⟨u, by linarith, ?_⟩
    have hstep1 : p4_dfZ (p4_f0 k) z.1 = fun w =>
        (if z.1 < 0 then (-1 : ℤ) else 1) *
          p4_dfZ (p4_f0 k) (z.1.natAbs : ℤ) (w + if z.1 < 0 then z.1 else 0) :=
      funext (p4_dfZ_abs (p4_f0 k) hz1)
    rw [hstep1, p4_dfZ_smul, p4_dfZ_shift,
      p4_dfZ_abs (p4_dfZ (p4_f0 k) (z.1.natAbs : ℤ)) hz2]
    have hshift : (x : ℤ) + (if z.1 < 0 then z.1 else 0) + (if z.2 < 0 then z.2 else 0) = (u : ℤ) := by
      linarith
    rw [hshift, p4_f2_eq_hua, mul_assoc]
  split_ifs with hT0
  · subst T
    refine le_of_eq (Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun x hx => ?_)
    obtain ⟨_, hz1, hz2⟩ := Finset.mem_filter.mp hz
    obtain ⟨u, _, hfeq⟩ := hval z hz x hx
    have hpos := (p4_f2_pos_dvd hk (Int.natAbs_pos.mpr hz1) (Int.natAbs_pos.mpr hz2) u).1
    have hsgn : ((if z.1 < 0 then (-1 : ℤ) else 1) * (if z.2 < 0 then (-1 : ℤ) else 1)) = 1 ∨
        ((if z.1 < 0 then (-1 : ℤ) else 1) * (if z.2 < 0 then (-1 : ℤ) else 1)) = -1 := by
      split_ifs <;> simp
    rw [hfeq, ite_eq_right (p4_unit_sign_mul_ne_zero hsgn hpos)]
  · have hD : 1 ≤ T.natAbs := Int.natAbs_pos.mpr hT0
    let Q := (p4_hbox P ×ˢ p4_hbox P).filter
      (fun z => z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1.natAbs * z.2.natAbs ∣ T.natAbs)
    calc Finset.sum Iz (fun z => Finset.sum (p4_childZ (p4_childZ A z.1) z.2)
            (fun x => if p4_dfZ (p4_dfZ (p4_f0 k) z.1) z.2 (x : ℤ) = T then (1 : ℝ) else 0))
        ≤ Finset.sum Iz (fun z => if z ∈ Q then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun z hz => ?_
          obtain ⟨hzP, hz1, hz2⟩ := Finset.mem_filter.mp hz
          have ha : 0 < z.1.natAbs := Int.natAbs_pos.mpr hz1
          have hb : 0 < z.2.natAbs := Int.natAbs_pos.mpr hz2
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          by_cases hQ : z ∈ Q
          · rw [ite_eq_left hQ]
            have hle1 : ((p4_childZ (p4_childZ A z.1) z.2).filter
                (fun x : ℕ => p4_dfZ (p4_dfZ (p4_f0 k) z.1) z.2 (x : ℤ) = T)).card ≤ 1 := by
              refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => ?_
              obtain ⟨hx₁c, he₁⟩ := Finset.mem_filter.mp hx₁
              obtain ⟨hx₂c, he₂⟩ := Finset.mem_filter.mp hx₂
              obtain ⟨u₁, hu₁, hf₁⟩ := hval z hz x₁ hx₁c
              obtain ⟨u₂, hu₂, hf₂⟩ := hval z hz x₂ hx₂c
              have hsgn : ((if z.1 < 0 then (-1 : ℤ) else 1) *
                  (if z.2 < 0 then (-1 : ℤ) else 1)) ≠ 0 := by split_ifs <;> decide
              have hF : PrimePowerHua.F2 k (z.1.natAbs, z.2.natAbs) u₁ =
                  PrimePowerHua.F2 k (z.1.natAbs, z.2.natAbs) u₂ :=
                mul_left_cancel₀ hsgn (hf₁.symm.trans (he₁.trans (he₂.symm.trans hf₂)))
              have hu_eq : u₁ = u₂ := (PrimePowerHua.second_mono hk ha hb).injective hF
              omega
            exact_mod_cast hle1
          · rw [ite_eq_right hQ]
            have hemp : (p4_childZ (p4_childZ A z.1) z.2).filter
                (fun x : ℕ => p4_dfZ (p4_dfZ (p4_f0 k) z.1) z.2 (x : ℤ) = T) = ∅ := by
              refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hQ ?_
              obtain ⟨hxc, he⟩ := Finset.mem_filter.mp hx
              obtain ⟨u, _, hf⟩ := hval z hz x hxc
              obtain ⟨hpos, hdvd⟩ := p4_f2_pos_dvd hk ha hb u
              have hsgn : ((if z.1 < 0 then (-1 : ℤ) else 1) *
                  (if z.2 < 0 then (-1 : ℤ) else 1)) = 1 ∨
                  ((if z.1 < 0 then (-1 : ℤ) else 1) *
                  (if z.2 < 0 then (-1 : ℤ) else 1)) = -1 := by split_ifs <;> simp
              have habs : (PrimePowerHua.F2 k (z.1.natAbs, z.2.natAbs) u).natAbs = T.natAbs := by
                rw [← he, hf, p4_unit_sign_natAbs hsgn hpos]
              have hdvd' : z.1.natAbs * z.2.natAbs ∣ T.natAbs := by
                rw [← habs]; exact Int.natCast_dvd.mp hdvd
              exact Finset.mem_filter.mpr ⟨hzP, hz1, hz2, hdvd'⟩
            simp [hemp]
      _ ≤ (Q.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_card (fun z hz => (Finset.mem_filter.mp hz).2)
      _ ≤ 4 * (tauB 3 T.natAbs : ℝ) := p4_signed_div_two P hD

private lemma p4_hits_r3 {P : ℕ} (A : Finset ℕ) (T : ℤ) :
    Finset.sum ((p4_hbox P ×ˢ (p4_hbox P ×ˢ p4_hbox P)).filter
        (fun z => z.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.2.2 ≠ 0)) (fun z =>
      Finset.sum (p4_childZ (p4_childZ (p4_childZ A z.1) z.2.1) z.2.2) (fun x =>
        if p4_dfZ (p4_dfZ (p4_dfZ (p4_f0 4) z.1) z.2.1) z.2.2 (x : ℤ) = T then (1 : ℝ) else 0)) ≤
    if T = 0 then 0 else 8 * (tauB 4 T.natAbs : ℝ) := by
  classical
  let Iz := (p4_hbox P ×ˢ (p4_hbox P ×ˢ p4_hbox P)).filter
    (fun z => z.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.2.2 ≠ 0)
  have hval : ∀ z ∈ Iz, ∀ x ∈ p4_childZ (p4_childZ (p4_childZ A z.1) z.2.1) z.2.2,
      ∃ u : ℕ,
        (u : ℤ) = (x : ℤ) + (if z.1 < 0 then z.1 else 0) +
          (if z.2.1 < 0 then z.2.1 else 0) + (if z.2.2 < 0 then z.2.2 else 0) ∧
        p4_dfZ (p4_dfZ (p4_dfZ (p4_f0 4) z.1) z.2.1) z.2.2 (x : ℤ) =
          ((if z.1 < 0 then (-1 : ℤ) else 1) * (if z.2.1 < 0 then (-1 : ℤ) else 1) *
            (if z.2.2 < 0 then (-1 : ℤ) else 1)) *
            PrimePowerHua.F3 4 (z.1.natAbs, (z.2.1.natAbs, z.2.2.natAbs)) u := by
    intro z hz x hx
    obtain ⟨_, hz1, hz2, hz3⟩ := Finset.mem_filter.mp hz
    obtain ⟨w, hw, hwEq⟩ := p4_childZ_neg_mem hx
    obtain ⟨y, hy, hyEq⟩ := p4_childZ_neg_mem hw
    obtain ⟨u, _, huEq⟩ := p4_childZ_neg_mem hy
    refine ⟨u, by linarith, ?_⟩
    have hstep1 : p4_dfZ (p4_f0 4) z.1 = fun v =>
        (if z.1 < 0 then (-1 : ℤ) else 1) *
          p4_dfZ (p4_f0 4) (z.1.natAbs : ℤ) (v + if z.1 < 0 then z.1 else 0) :=
      funext (p4_dfZ_abs (p4_f0 4) hz1)
    have hstep2 : p4_dfZ (p4_dfZ (p4_f0 4) z.1) z.2.1 = fun v =>
        ((if z.1 < 0 then (-1 : ℤ) else 1) * (if z.2.1 < 0 then (-1 : ℤ) else 1)) *
          p4_dfZ (p4_dfZ (p4_f0 4) (z.1.natAbs : ℤ)) (z.2.1.natAbs : ℤ)
            (v + ((if z.1 < 0 then z.1 else 0) + (if z.2.1 < 0 then z.2.1 else 0))) := by
      funext v
      rw [hstep1, p4_dfZ_smul, p4_dfZ_shift,
        p4_dfZ_abs (p4_dfZ (p4_f0 4) (z.1.natAbs : ℤ)) hz2, mul_assoc, add_assoc]
    rw [hstep2, p4_dfZ_smul, p4_dfZ_shift,
      p4_dfZ_abs (p4_dfZ (p4_dfZ (p4_f0 4) (z.1.natAbs : ℤ)) (z.2.1.natAbs : ℤ)) hz3]
    have hshift : (x : ℤ) + ((if z.1 < 0 then z.1 else 0) + (if z.2.1 < 0 then z.2.1 else 0)) +
        (if z.2.2 < 0 then z.2.2 else 0) = (u : ℤ) := by
      linarith
    rw [hshift, p4_f3_eq_hua]
    ring
  split_ifs with hT0
  · subst T
    refine le_of_eq (Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun x hx => ?_)
    obtain ⟨_, hz1, hz2, hz3⟩ := Finset.mem_filter.mp hz
    obtain ⟨u, _, hfeq⟩ := hval z hz x hx
    have hpos := (p4_f3_pos_dvd (Int.natAbs_pos.mpr hz1)
      (Int.natAbs_pos.mpr hz2) (Int.natAbs_pos.mpr hz3) u).1
    have hsgn : ((if z.1 < 0 then (-1 : ℤ) else 1) * (if z.2.1 < 0 then (-1 : ℤ) else 1) *
        (if z.2.2 < 0 then (-1 : ℤ) else 1)) = 1 ∨
        ((if z.1 < 0 then (-1 : ℤ) else 1) * (if z.2.1 < 0 then (-1 : ℤ) else 1) *
        (if z.2.2 < 0 then (-1 : ℤ) else 1)) = -1 := by
      split_ifs <;> simp
    rw [hfeq, ite_eq_right (p4_unit_sign_mul_ne_zero hsgn hpos)]
  · have hD : 1 ≤ T.natAbs := Int.natAbs_pos.mpr hT0
    let Q := (p4_hbox P ×ˢ (p4_hbox P ×ˢ p4_hbox P)).filter
      (fun z => z.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.2.2 ≠ 0 ∧
        z.1.natAbs * z.2.1.natAbs * z.2.2.natAbs ∣ T.natAbs)
    calc Finset.sum Iz (fun z =>
            Finset.sum (p4_childZ (p4_childZ (p4_childZ A z.1) z.2.1) z.2.2)
              (fun x => if p4_dfZ (p4_dfZ (p4_dfZ (p4_f0 4) z.1) z.2.1) z.2.2 (x : ℤ) = T
                then (1 : ℝ) else 0))
        ≤ Finset.sum Iz (fun z => if z ∈ Q then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun z hz => ?_
          obtain ⟨hzP, hz1, hz2, hz3⟩ := Finset.mem_filter.mp hz
          have ha : 0 < z.1.natAbs := Int.natAbs_pos.mpr hz1
          have hb : 0 < z.2.1.natAbs := Int.natAbs_pos.mpr hz2
          have hc : 0 < z.2.2.natAbs := Int.natAbs_pos.mpr hz3
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          by_cases hQ : z ∈ Q
          · rw [ite_eq_left hQ]
            have hle1 : ((p4_childZ (p4_childZ (p4_childZ A z.1) z.2.1) z.2.2).filter
                (fun x : ℕ => p4_dfZ (p4_dfZ (p4_dfZ (p4_f0 4) z.1) z.2.1) z.2.2 (x : ℤ) = T)).card ≤ 1 := by
              refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => ?_
              obtain ⟨hx₁c, he₁⟩ := Finset.mem_filter.mp hx₁
              obtain ⟨hx₂c, he₂⟩ := Finset.mem_filter.mp hx₂
              obtain ⟨u₁, hu₁, hf₁⟩ := hval z hz x₁ hx₁c
              obtain ⟨u₂, hu₂, hf₂⟩ := hval z hz x₂ hx₂c
              have hsgn : ((if z.1 < 0 then (-1 : ℤ) else 1) *
                  (if z.2.1 < 0 then (-1 : ℤ) else 1) *
                  (if z.2.2 < 0 then (-1 : ℤ) else 1)) ≠ 0 := by split_ifs <;> decide
              have hF : PrimePowerHua.F3 4 (z.1.natAbs, (z.2.1.natAbs, z.2.2.natAbs)) u₁ =
                  PrimePowerHua.F3 4 (z.1.natAbs, (z.2.1.natAbs, z.2.2.natAbs)) u₂ :=
                mul_left_cancel₀ hsgn (hf₁.symm.trans (he₁.trans (he₂.symm.trans hf₂)))
              have hu_eq : u₁ = u₂ := (PrimePowerHua.third_mono ha hb hc).injective hF
              omega
            exact_mod_cast hle1
          · rw [ite_eq_right hQ]
            have hemp : (p4_childZ (p4_childZ (p4_childZ A z.1) z.2.1) z.2.2).filter
                (fun x : ℕ => p4_dfZ (p4_dfZ (p4_dfZ (p4_f0 4) z.1) z.2.1) z.2.2 (x : ℤ) = T) = ∅ := by
              refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hQ ?_
              obtain ⟨hxc, he⟩ := Finset.mem_filter.mp hx
              obtain ⟨u, _, hf⟩ := hval z hz x hxc
              obtain ⟨hpos, hdvd⟩ := p4_f3_pos_dvd ha hb hc u
              have hsgn : ((if z.1 < 0 then (-1 : ℤ) else 1) *
                  (if z.2.1 < 0 then (-1 : ℤ) else 1) *
                  (if z.2.2 < 0 then (-1 : ℤ) else 1)) = 1 ∨
                  ((if z.1 < 0 then (-1 : ℤ) else 1) *
                  (if z.2.1 < 0 then (-1 : ℤ) else 1) *
                  (if z.2.2 < 0 then (-1 : ℤ) else 1)) = -1 := by split_ifs <;> simp
              have habs : (PrimePowerHua.F3 4 (z.1.natAbs, (z.2.1.natAbs, z.2.2.natAbs)) u).natAbs =
                  T.natAbs := by
                rw [← he, hf, p4_unit_sign_natAbs hsgn hpos]
              have hdvd' : z.1.natAbs * z.2.1.natAbs * z.2.2.natAbs ∣ T.natAbs := by
                rw [← habs]; exact Int.natCast_dvd.mp hdvd
              exact Finset.mem_filter.mpr ⟨hzP, hz1, hz2, hz3, hdvd'⟩
            simp [hemp]
      _ ≤ (Q.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_card (fun z hz => (Finset.mem_filter.mp hz).2)
      _ ≤ 8 * (tauB 4 T.natAbs : ℝ) := p4_signed_div_three P hD

private lemma p4_zero_r1 {P : ℕ} (_hP : 1 ≤ P) (A : Finset ℕ) :
    Finset.sum ((p4_hbox P).filter (fun h => ¬h ≠ 0))
      (fun h => ((p4_childZ A h).card : ℝ)) ≤ (A.card : ℝ) ^ 1 := by
  classical
  rw [pow_one]
  have hsub : (p4_hbox P).filter (fun h => ¬h ≠ 0) ⊆ {0} := by
    intro h hh
    have hz : ¬h ≠ 0 := (Finset.mem_filter.mp hh).2
    simp [not_not.mp hz]
  calc Finset.sum ((p4_hbox P).filter (fun h => ¬h ≠ 0))
          (fun h => ((p4_childZ A h).card : ℝ))
      ≤ Finset.sum ({0} : Finset ℤ) (fun h => ((p4_childZ A h).card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    _ = ((p4_childZ A 0).card : ℝ) := by simp
    _ ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card (p4_childZ_sub A 0)

private lemma p4_sum_union_le {ι : Type*} [DecidableEq ι] (s₁ s₂ : Finset ι)
    (g : ι → ℝ) (hg : ∀ x, 0 ≤ g x) :
    Finset.sum (s₁ ∪ s₂) g ≤ Finset.sum s₁ g + Finset.sum s₂ g := by
  have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := g)
  have h2 : 0 ≤ Finset.sum (s₁ ∩ s₂) g := Finset.sum_nonneg fun x _ => hg x
  linarith

private lemma p4_zero_r2 {P : ℕ} (hP : 1 ≤ P) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 P) :
    Finset.sum ((p4_hbox P ×ˢ p4_hbox P).filter (fun z => ¬(z.1 ≠ 0 ∧ z.2 ≠ 0)))
      (fun z => ((p4_childZ (p4_childZ A z.1) z.2).card : ℝ)) ≤ 2 * (A.card : ℝ) ^ 2 := by
  classical
  let Z1 := (p4_hbox P ×ˢ p4_hbox P).filter (fun z => z.1 = 0)
  let Z2 := (p4_hbox P ×ˢ p4_hbox P).filter (fun z => z.2 = 0)
  have hsub : (p4_hbox P ×ˢ p4_hbox P).filter (fun z => ¬(z.1 ≠ 0 ∧ z.2 ≠ 0)) ⊆ Z1 ∪ Z2 := by
    intro z hz
    obtain ⟨hzP, hnot⟩ := Finset.mem_filter.mp hz
    rw [not_and_or, not_not, not_not] at hnot
    rcases hnot with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzP, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzP, h2⟩)
  have hZ1 : Finset.sum Z1 (fun z => ((p4_childZ (p4_childZ A z.1) z.2).card : ℝ)) ≤
      (A.card : ℝ) ^ 2 := by
    have hsub1 : Z1 ⊆ ({0} : Finset ℤ) ×ˢ p4_hbox P := by
      intro z hz
      obtain ⟨hzP, h1⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_product.mpr ⟨by simp [h1], (Finset.mem_product.mp hzP).2⟩
    calc Finset.sum Z1 (fun z => ((p4_childZ (p4_childZ A z.1) z.2).card : ℝ))
        ≤ Finset.sum (({0} : Finset ℤ) ×ˢ p4_hbox P)
            (fun z => ((p4_childZ (p4_childZ A z.1) z.2).card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => Nat.cast_nonneg _
      _ = Finset.sum (p4_hbox P) (fun h => ((p4_childZ (p4_childZ A 0) h).card : ℝ)) := by
          rw [Finset.sum_product]; simp
      _ ≤ Finset.sum (p4_hbox P) (fun h => ((p4_childZ A h).card : ℝ)) := by
          refine Finset.sum_le_sum fun h _ => ?_
          exact_mod_cast Finset.card_le_card (p4_childZ_mono (p4_childZ_sub A 0) h)
      _ = (A.card : ℝ) ^ 2 := p4_childZ_card_sum hP hA
  have hZ2 : Finset.sum Z2 (fun z => ((p4_childZ (p4_childZ A z.1) z.2).card : ℝ)) ≤
      (A.card : ℝ) ^ 2 := by
    have hsub2 : Z2 ⊆ p4_hbox P ×ˢ ({0} : Finset ℤ) := by
      intro z hz
      obtain ⟨hzP, h2⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hzP).1, by simp [h2]⟩
    calc Finset.sum Z2 (fun z => ((p4_childZ (p4_childZ A z.1) z.2).card : ℝ))
        ≤ Finset.sum (p4_hbox P ×ˢ ({0} : Finset ℤ))
            (fun z => ((p4_childZ (p4_childZ A z.1) z.2).card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => Nat.cast_nonneg _
      _ = Finset.sum (p4_hbox P) (fun h => ((p4_childZ (p4_childZ A h) 0).card : ℝ)) := by
          rw [Finset.sum_product]; simp
      _ ≤ Finset.sum (p4_hbox P) (fun h => ((p4_childZ A h).card : ℝ)) := by
          refine Finset.sum_le_sum fun h _ => ?_
          exact_mod_cast Finset.card_le_card (p4_childZ_sub (p4_childZ A h) 0)
      _ = (A.card : ℝ) ^ 2 := p4_childZ_card_sum hP hA
  calc Finset.sum ((p4_hbox P ×ˢ p4_hbox P).filter (fun z => ¬(z.1 ≠ 0 ∧ z.2 ≠ 0)))
          (fun z => ((p4_childZ (p4_childZ A z.1) z.2).card : ℝ))
      ≤ Finset.sum (Z1 ∪ Z2) (fun z => ((p4_childZ (p4_childZ A z.1) z.2).card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    _ ≤ Finset.sum Z1 (fun z => ((p4_childZ (p4_childZ A z.1) z.2).card : ℝ)) +
        Finset.sum Z2 (fun z => ((p4_childZ (p4_childZ A z.1) z.2).card : ℝ)) :=
        p4_sum_union_le Z1 Z2 _ (fun _ => Nat.cast_nonneg _)
    _ ≤ (A.card : ℝ) ^ 2 + (A.card : ℝ) ^ 2 := (add_le_add hZ1 hZ2)
    _ = 2 * (A.card : ℝ) ^ 2 := by ring

private lemma p4_double_childZ_sum {P : ℕ} (hP : 1 ≤ P) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 P) :
    Finset.sum (p4_hbox P) (fun h₁ =>
      Finset.sum (p4_hbox P) (fun h₂ => ((p4_childZ (p4_childZ A h₁) h₂).card : ℝ))) ≤
    (A.card : ℝ) ^ 3 := by
  calc Finset.sum (p4_hbox P) (fun h₁ =>
          Finset.sum (p4_hbox P) (fun h₂ => ((p4_childZ (p4_childZ A h₁) h₂).card : ℝ)))
      = Finset.sum (p4_hbox P) (fun h₁ => ((p4_childZ A h₁).card : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          exact p4_childZ_card_sum hP ((p4_childZ_sub A h₁).trans hA)
    _ ≤ Finset.sum (p4_hbox P) (fun h₁ => (A.card : ℝ) * ((p4_childZ A h₁).card : ℝ)) := by
          refine Finset.sum_le_sum fun h₁ _ => ?_
          rw [sq]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast Finset.card_le_card (p4_childZ_sub A h₁)
    _ = (A.card : ℝ) * Finset.sum (p4_hbox P) (fun h₁ => ((p4_childZ A h₁).card : ℝ)) := by
          rw [← Finset.mul_sum]
    _ = (A.card : ℝ) ^ 3 := by
          rw [p4_childZ_card_sum hP hA]; ring

private lemma p4_zero_r3 {P : ℕ} (hP : 1 ≤ P) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 P) :
    Finset.sum ((p4_hbox P ×ˢ (p4_hbox P ×ˢ p4_hbox P)).filter
        (fun z => ¬(z.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.2.2 ≠ 0)))
      (fun z => ((p4_childZ (p4_childZ (p4_childZ A z.1) z.2.1) z.2.2).card : ℝ)) ≤
    3 * (A.card : ℝ) ^ 3 := by
  classical
  have h0_mem : (0 : ℤ) ∈ p4_hbox P := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hpt : ∀ h₁ h₂ h₃ : ℤ,
      (if ¬(h₁ ≠ 0 ∧ h₂ ≠ 0 ∧ h₃ ≠ 0) then
        ((p4_childZ (p4_childZ (p4_childZ A h₁) h₂) h₃).card : ℝ) else 0) ≤
      (if h₁ = 0 then ((p4_childZ (p4_childZ A h₂) h₃).card : ℝ) else 0) +
      ((if h₂ = 0 then ((p4_childZ (p4_childZ A h₁) h₃).card : ℝ) else 0) +
       (if h₃ = 0 then ((p4_childZ (p4_childZ A h₁) h₂).card : ℝ) else 0)) := by
    intro h₁ h₂ h₃
    have hnn1 : 0 ≤ (if h₁ = 0 then ((p4_childZ (p4_childZ A h₂) h₃).card : ℝ) else 0) := by
      split_ifs <;> positivity
    have hnn2 : 0 ≤ (if h₂ = 0 then ((p4_childZ (p4_childZ A h₁) h₃).card : ℝ) else 0) := by
      split_ifs <;> positivity
    have hnn3 : 0 ≤ (if h₃ = 0 then ((p4_childZ (p4_childZ A h₁) h₂).card : ℝ) else 0) := by
      split_ifs <;> positivity
    by_cases hc : ¬(h₁ ≠ 0 ∧ h₂ ≠ 0 ∧ h₃ ≠ 0)
    · rw [ite_eq_left hc]
      by_cases h1 : h₁ = 0
      · subst h₁
        rw [ite_eq_left rfl]
        have hc1 : ((p4_childZ (p4_childZ (p4_childZ A 0) h₂) h₃).card : ℝ) ≤
            ((p4_childZ (p4_childZ A h₂) h₃).card : ℝ) := by
          exact_mod_cast Finset.card_le_card
            (p4_childZ_mono (p4_childZ_mono (p4_childZ_sub A 0) h₂) h₃)
        linarith
      by_cases h2 : h₂ = 0
      · subst h₂
        rw [ite_eq_left rfl]
        have hc2 : ((p4_childZ (p4_childZ (p4_childZ A h₁) 0) h₃).card : ℝ) ≤
            ((p4_childZ (p4_childZ A h₁) h₃).card : ℝ) := by
          exact_mod_cast Finset.card_le_card
            (p4_childZ_mono (p4_childZ_sub (p4_childZ A h₁) 0) h₃)
        linarith
      have h3 : h₃ = 0 := by
        rcases not_and_or.mp hc with h1' | h23
        · exact absurd (not_not.mp h1') h1
        rcases not_and_or.mp h23 with h2' | h3'
        · exact absurd (not_not.mp h2') h2
        exact not_not.mp h3'
      subst h₃
      rw [ite_eq_left rfl]
      have hc3 : ((p4_childZ (p4_childZ (p4_childZ A h₁) h₂) 0).card : ℝ) ≤
          ((p4_childZ (p4_childZ A h₁) h₂).card : ℝ) := by
        exact_mod_cast Finset.card_le_card
          (p4_childZ_sub (p4_childZ (p4_childZ A h₁) h₂) 0)
      linarith
    · rw [ite_eq_right hc]
      linarith
  have hS1 : Finset.sum (p4_hbox P) (fun h₁ => Finset.sum (p4_hbox P) (fun h₂ =>
      Finset.sum (p4_hbox P) (fun h₃ =>
        if h₁ = 0 then ((p4_childZ (p4_childZ A h₂) h₃).card : ℝ) else 0))) ≤ (A.card : ℝ) ^ 3 := by
    have he : Finset.sum (p4_hbox P) (fun h₁ => Finset.sum (p4_hbox P) (fun h₂ =>
        Finset.sum (p4_hbox P) (fun h₃ =>
          if h₁ = 0 then ((p4_childZ (p4_childZ A h₂) h₃).card : ℝ) else 0))) =
      Finset.sum (p4_hbox P) (fun h₁ =>
        if h₁ = 0 then Finset.sum (p4_hbox P) (fun h₂ => Finset.sum (p4_hbox P) (fun h₃ =>
          ((p4_childZ (p4_childZ A h₂) h₃).card : ℝ))) else 0) := by
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      by_cases h1 : h₁ = 0
      · simp only [h1, ite_true]
      · simp only [h1, ite_false, Finset.sum_const_zero]
    rw [he, Finset.sum_ite_eq', ite_eq_left h0_mem]
    exact p4_double_childZ_sum hP hA
  have hS2 : Finset.sum (p4_hbox P) (fun h₁ => Finset.sum (p4_hbox P) (fun h₂ =>
      Finset.sum (p4_hbox P) (fun h₃ =>
        if h₂ = 0 then ((p4_childZ (p4_childZ A h₁) h₃).card : ℝ) else 0))) ≤ (A.card : ℝ) ^ 3 := by
    have he : Finset.sum (p4_hbox P) (fun h₁ => Finset.sum (p4_hbox P) (fun h₂ =>
        Finset.sum (p4_hbox P) (fun h₃ =>
          if h₂ = 0 then ((p4_childZ (p4_childZ A h₁) h₃).card : ℝ) else 0))) =
      Finset.sum (p4_hbox P) (fun h₁ => Finset.sum (p4_hbox P) (fun h₃ =>
        ((p4_childZ (p4_childZ A h₁) h₃).card : ℝ))) := by
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      have he2 : Finset.sum (p4_hbox P) (fun h₂ =>
          Finset.sum (p4_hbox P) (fun h₃ =>
            if h₂ = 0 then ((p4_childZ (p4_childZ A h₁) h₃).card : ℝ) else 0)) =
        Finset.sum (p4_hbox P) (fun h₂ =>
          if h₂ = 0 then Finset.sum (p4_hbox P) (fun h₃ =>
            ((p4_childZ (p4_childZ A h₁) h₃).card : ℝ)) else 0) := by
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        by_cases h2 : h₂ = 0
        · simp only [h2, ite_true]
        · simp only [h2, ite_false, Finset.sum_const_zero]
      rw [he2, Finset.sum_ite_eq', ite_eq_left h0_mem]
    rw [he]
    exact p4_double_childZ_sum hP hA
  have hS3 : Finset.sum (p4_hbox P) (fun h₁ => Finset.sum (p4_hbox P) (fun h₂ =>
      Finset.sum (p4_hbox P) (fun h₃ =>
        if h₃ = 0 then ((p4_childZ (p4_childZ A h₁) h₂).card : ℝ) else 0))) ≤ (A.card : ℝ) ^ 3 := by
    have he : Finset.sum (p4_hbox P) (fun h₁ => Finset.sum (p4_hbox P) (fun h₂ =>
        Finset.sum (p4_hbox P) (fun h₃ =>
          if h₃ = 0 then ((p4_childZ (p4_childZ A h₁) h₂).card : ℝ) else 0))) =
      Finset.sum (p4_hbox P) (fun h₁ => Finset.sum (p4_hbox P) (fun h₂ =>
        ((p4_childZ (p4_childZ A h₁) h₂).card : ℝ))) := by
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.sum_ite_eq', ite_eq_left h0_mem]
    rw [he]
    exact p4_double_childZ_sum hP hA
  rw [Finset.sum_filter, Finset.sum_product]
  have hrew : Finset.sum (p4_hbox P) (fun h₁ =>
        Finset.sum (p4_hbox P ×ˢ p4_hbox P) (fun w =>
          if ¬(h₁ ≠ 0 ∧ w.1 ≠ 0 ∧ w.2 ≠ 0) then
            ((p4_childZ (p4_childZ (p4_childZ A h₁) w.1) w.2).card : ℝ) else 0)) =
      Finset.sum (p4_hbox P) (fun h₁ => Finset.sum (p4_hbox P) (fun h₂ =>
        Finset.sum (p4_hbox P) (fun h₃ =>
          if ¬(h₁ ≠ 0 ∧ h₂ ≠ 0 ∧ h₃ ≠ 0) then
            ((p4_childZ (p4_childZ (p4_childZ A h₁) h₂) h₃).card : ℝ) else 0))) := by
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_product]
  rw [hrew]
  calc Finset.sum (p4_hbox P) (fun h₁ => Finset.sum (p4_hbox P) (fun h₂ =>
          Finset.sum (p4_hbox P) (fun h₃ =>
            if ¬(h₁ ≠ 0 ∧ h₂ ≠ 0 ∧ h₃ ≠ 0) then
              ((p4_childZ (p4_childZ (p4_childZ A h₁) h₂) h₃).card : ℝ) else 0)))
      ≤ Finset.sum (p4_hbox P) (fun h₁ => Finset.sum (p4_hbox P) (fun h₂ =>
          Finset.sum (p4_hbox P) (fun h₃ =>
            (if h₁ = 0 then ((p4_childZ (p4_childZ A h₂) h₃).card : ℝ) else 0) +
            ((if h₂ = 0 then ((p4_childZ (p4_childZ A h₁) h₃).card : ℝ) else 0) +
             (if h₃ = 0 then ((p4_childZ (p4_childZ A h₁) h₂).card : ℝ) else 0))))) :=
        Finset.sum_le_sum fun h₁ _ => Finset.sum_le_sum fun h₂ _ =>
          Finset.sum_le_sum fun h₃ _ => hpt h₁ h₂ h₃
    _ = Finset.sum (p4_hbox P) (fun h₁ => Finset.sum (p4_hbox P) (fun h₂ =>
          Finset.sum (p4_hbox P) (fun h₃ =>
            if h₁ = 0 then ((p4_childZ (p4_childZ A h₂) h₃).card : ℝ) else 0))) +
        (Finset.sum (p4_hbox P) (fun h₁ => Finset.sum (p4_hbox P) (fun h₂ =>
          Finset.sum (p4_hbox P) (fun h₃ =>
            if h₂ = 0 then ((p4_childZ (p4_childZ A h₁) h₃).card : ℝ) else 0))) +
         Finset.sum (p4_hbox P) (fun h₁ => Finset.sum (p4_hbox P) (fun h₂ =>
          Finset.sum (p4_hbox P) (fun h₃ =>
            if h₃ = 0 then ((p4_childZ (p4_childZ A h₁) h₂).card : ℝ) else 0)))) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (A.card : ℝ) ^ 3 + ((A.card : ℝ) ^ 3 + (A.card : ℝ) ^ 3) :=
        (add_le_add hS1 (add_le_add hS2 hS3))
    _ = 3 * (A.card : ℝ) ^ 3 := by ring

private lemma p4_step_combine {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (P_nz : ι → Prop) [DecidablePred P_nz]
    (S : ι → Finset ℕ) (f : ι → ℤ → ℤ)
    (A : Finset ℕ) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {C_scale Z_cnt : ℝ} (hC : 0 ≤ C_scale)
    (hpt : ∀ θ : ℝ, ‖expSum A k θ‖ ^ (2 ^ r) ≤
      C_scale * Finset.sum I (fun i => (p4_waveZ θ (S i) (f i)).re))
    (hf_zero : ∀ i ∈ I.filter (fun i => ¬P_nz i), ∀ x : ℤ, f i x = 0)
    (hz_card : Finset.sum (I.filter (fun i => ¬P_nz i)) (fun i => ((S i).card : ℝ)) ≤ Z_cnt)
    (hnz_hits : ∀ T : ℤ,
      Finset.sum (I.filter P_nz) (fun i =>
        Finset.sum (S i) (fun x => if f i (x : ℤ) = T then (1 : ℝ) else 0)) ≤
      if T = 0 then 0 else ((2 ^ r : ℕ) : ℝ) * (tauB (r + 1) T.natAbs : ℝ)) :
    powMoment A k (2 * 2 ^ r) ≤
      C_scale * (Z_cnt * powMoment A k (2 ^ r) +
        ((2 ^ r : ℕ) : ℝ) *
          Finset.sum ((Fintype.piFinset (fun _ : Fin (2 ^ r) => A)).filter
              (fun y => powerDiff k r y ≠ 0))
            (fun y => (tauB (r + 1) (powerDiff k r y).natAbs : ℝ))) := by
  let U : ℝ → ℝ := fun θ => ‖expSum A k θ‖ ^ (2 ^ r)
  let Gz : ℝ → ℝ := fun θ =>
    Finset.sum (I.filter (fun i => ¬P_nz i)) (fun i => (p4_waveZ θ (S i) (f i)).re)
  let Gnz : ℝ → ℝ := fun θ =>
    Finset.sum (I.filter P_nz) (fun i => (p4_waveZ θ (S i) (f i)).re)
  have hU_cont : Continuous U := (p4_expSum_cont A k).norm.pow (2 ^ r)
  have hGz_cont : Continuous Gz :=
    continuous_finsetSum _ fun i _ => p4_waveZ_cont (S i) (f i)
  have hGnz_cont : Continuous Gnz :=
    continuous_finsetSum _ fun i _ => p4_waveZ_cont (S i) (f i)
  have h2J : Continuous (fun θ : ℝ => ‖expSum A k θ‖ ^ (2 * 2 ^ r)) :=
    (p4_expSum_cont A k).norm.pow (2 * 2 ^ r)
  have hGz_const : ∀ θ : ℝ, Gz θ =
      Finset.sum (I.filter (fun i => ¬P_nz i)) (fun i => ((S i).card : ℝ)) := by
    intro θ
    exact Finset.sum_congr rfl fun i hi => p4_waveZ_zero θ (S i) (hf_zero i hi)
  have hmono : powMoment A k (2 * 2 ^ r) ≤
      C_scale * (intervalIntegral (fun θ : ℝ => Gz θ * U θ) (0 : ℝ) 1 MeasureTheory.volume +
        intervalIntegral (fun θ : ℝ => Gnz θ * U θ) (0 : ℝ) 1 MeasureTheory.volume) := by
    unfold powMoment
    calc intervalIntegral (fun θ : ℝ => ‖expSum A k θ‖ ^ (2 * 2 ^ r)) (0 : ℝ) 1 MeasureTheory.volume
        ≤ intervalIntegral (fun θ : ℝ => C_scale * ((Gz θ + Gnz θ) * U θ))
            (0 : ℝ) 1 MeasureTheory.volume := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (h2J.intervalIntegrable 0 1)
            ((continuous_const.mul ((hGz_cont.add hGnz_cont).mul hU_cont)).intervalIntegrable 0 1)
            fun θ _ => ?_
          have hsplit := (Finset.sum_filter_add_sum_filter_not I P_nz
            (fun i => (p4_waveZ θ (S i) (f i)).re)).symm
          have h2 : 2 * 2 ^ r = 2 ^ r + 2 ^ r := Nat.two_mul _
          rw [h2, pow_add]
          dsimp only [Gz, Gnz, U]
          rw [add_comm (Gz θ) (Gnz θ), ← hsplit, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hpt θ) (pow_nonneg (norm_nonneg _) _)
      _ = C_scale * (intervalIntegral (fun θ : ℝ => Gz θ * U θ) (0 : ℝ) 1 MeasureTheory.volume +
            intervalIntegral (fun θ : ℝ => Gnz θ * U θ) (0 : ℝ) 1 MeasureTheory.volume) := by
          simp_rw [add_mul]
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add
              (f := fun θ => Gz θ * U θ) (g := fun θ => Gnz θ * U θ)
              ((hGz_cont.mul hU_cont).intervalIntegrable 0 1)
              ((hGnz_cont.mul hU_cont).intervalIntegrable 0 1)]
  refine hmono.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC)
  · simp_rw [hGz_const]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_right hz_card (p4_powMoment_nonneg A k (2 ^ r))
  · dsimp only [Gnz, U]
    rw [p4_mixed_sum_eq (I.filter P_nz) S f A hk hr]
    calc Finset.sum (Fintype.piFinset (fun _ : Fin (2 ^ r) => A)) (fun y =>
            Finset.sum (I.filter P_nz) (fun i => Finset.sum (S i) (fun x =>
              if f i (x : ℤ) = powerDiff k r y then (1 : ℝ) else 0)))
        ≤ Finset.sum (Fintype.piFinset (fun _ : Fin (2 ^ r) => A)) (fun y =>
            if powerDiff k r y = 0 then (0 : ℝ)
            else ((2 ^ r : ℕ) : ℝ) * (tauB (r + 1) (powerDiff k r y).natAbs : ℝ)) :=
          Finset.sum_le_sum fun y _ => hnz_hits (powerDiff k r y)
      _ = ((2 ^ r : ℕ) : ℝ) *
            Finset.sum ((Fintype.piFinset (fun _ : Fin (2 ^ r) => A)).filter
                (fun y => powerDiff k r y ≠ 0))
              (fun y => (tauB (r + 1) (powerDiff k r y).natAbs : ℝ)) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : powerDiff k r y = 0 <;> simp [hy]

theorem lemma_10_weyl_diff (k r P : ℕ) (hkr : ValidKR k r) (hP : 1 ≤ P)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 P) :
    powMoment A k (2 * 2 ^ r) ≤
      ((2 * (P : ℝ)) ^ (2 ^ r - r - 1)) *
        ((r : ℝ) * ((A.card : ℝ) ^ r) * powMoment A k (2 ^ r) +
          ((2 ^ r : ℕ) : ℝ) *
            Finset.sum ((Fintype.piFinset (fun _ : Fin (2 ^ r) => A)).filter
                (fun x => powerDiff k r x ≠ 0))
              (fun x => (tauB (r + 1) (powerDiff k r x).natAbs : ℝ))) := by
  classical
  have hk34 : k = 3 ∨ k = 4 := by
    rcases hkr with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hk1 : 1 ≤ k := by rcases hk34 with rfl | rfl <;> decide
  have h2P_nn : 0 ≤ 2 * (P : ℝ) := by positivity
  have hp1 : ∀ θ : ℝ, ‖expSum A k θ‖ ^ 2 =
      Finset.sum (p4_hbox P) (fun h => (p4_waveZ θ (p4_childZ A h) (p4_dfZ (p4_f0 k) h)).re) := by
    intro θ
    rw [← p4_waveZ_f0 A k θ]
    exact p4_waveZ_sq hP hA (p4_f0 k) θ
  have hp2 : ∀ θ : ℝ, ‖expSum A k θ‖ ^ 4 ≤
      (2 * (P : ℝ)) * Finset.sum (p4_hbox P ×ˢ p4_hbox P) (fun z =>
        (p4_waveZ θ (p4_childZ (p4_childZ A z.1) z.2) (p4_dfZ (p4_dfZ (p4_f0 k) z.1) z.2)).re) := by
    intro θ
    calc ‖expSum A k θ‖ ^ 4
        = (‖expSum A k θ‖ ^ 2) ^ 2 := by ring
      _ = (Finset.sum (p4_hbox P) (fun h =>
            (p4_waveZ θ (p4_childZ A h) (p4_dfZ (p4_f0 k) h)).re)) ^ 2 := by rw [hp1 θ]
      _ ≤ (2 * (P : ℝ)) * Finset.sum (p4_hbox P) (fun h₁ =>
            Finset.sum (p4_hbox P) (fun h₂ =>
              (p4_waveZ θ (p4_childZ (p4_childZ A h₁) h₂)
                (p4_dfZ (p4_dfZ (p4_f0 k) h₁) h₂)).re)) :=
          p4_family_cs hP (p4_hbox P) (fun h => p4_childZ A h) (fun h => p4_dfZ (p4_f0 k) h)
            (p4_hbox_card hP) (fun h _ => (p4_childZ_sub A h).trans hA) θ
      _ = _ := by rw [Finset.sum_product]
  rcases hkr with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · simpa using p4_step_combine (p4_hbox P) (fun h => h ≠ 0)
      (fun h => p4_childZ A h) (fun h => p4_dfZ (p4_f0 3) h) A hk1 le_rfl zero_le_one
      (fun θ => by simpa using (hp1 θ).le)
      (fun h hh x => by
        have hz : h = 0 := not_not.mp (Finset.mem_filter.mp hh).2
        subst h; unfold p4_dfZ p4_f0; ring)
      (by simpa using p4_zero_r1 hP A)
      (p4_hits_r1 (Or.inl rfl) A)
  · simpa using p4_step_combine (p4_hbox P ×ˢ p4_hbox P) (fun z => z.1 ≠ 0 ∧ z.2 ≠ 0)
      (fun z => p4_childZ (p4_childZ A z.1) z.2)
      (fun z => p4_dfZ (p4_dfZ (p4_f0 3) z.1) z.2) A hk1 (by decide) h2P_nn
      hp2
      (fun z hz x => by
        have hnot := (Finset.mem_filter.mp hz).2
        rw [not_and_or, not_not, not_not] at hnot
        rcases hnot with h1 | h2 <;> [rw [h1]; rw [h2]] <;> unfold p4_dfZ p4_f0 <;> ring)
      (p4_zero_r2 hP hA)
      (p4_hits_r2 (Or.inl rfl) A)
  · simpa using p4_step_combine (p4_hbox P) (fun h => h ≠ 0)
      (fun h => p4_childZ A h) (fun h => p4_dfZ (p4_f0 4) h) A hk1 le_rfl zero_le_one
      (fun θ => by simpa using (hp1 θ).le)
      (fun h hh x => by
        have hz : h = 0 := not_not.mp (Finset.mem_filter.mp hh).2
        subst h; unfold p4_dfZ p4_f0; ring)
      (by simpa using p4_zero_r1 hP A)
      (p4_hits_r1 (Or.inr rfl) A)
  · simpa using p4_step_combine (p4_hbox P ×ˢ p4_hbox P) (fun z => z.1 ≠ 0 ∧ z.2 ≠ 0)
      (fun z => p4_childZ (p4_childZ A z.1) z.2)
      (fun z => p4_dfZ (p4_dfZ (p4_f0 4) z.1) z.2) A hk1 (by decide) h2P_nn
      hp2
      (fun z hz x => by
        have hnot := (Finset.mem_filter.mp hz).2
        rw [not_and_or, not_not, not_not] at hnot
        rcases hnot with h1 | h2 <;> [rw [h1]; rw [h2]] <;> unfold p4_dfZ p4_f0 <;> ring)
      (p4_zero_r2 hP hA)
      (p4_hits_r2 (Or.inr rfl) A)
  · have hp3 : ∀ θ : ℝ, ‖expSum A 4 θ‖ ^ 8 ≤
        ((2 * (P : ℝ)) ^ 4) * Finset.sum (p4_hbox P ×ˢ (p4_hbox P ×ˢ p4_hbox P)) (fun z =>
          (p4_waveZ θ (p4_childZ (p4_childZ (p4_childZ A z.1) z.2.1) z.2.2)
            (p4_dfZ (p4_dfZ (p4_dfZ (p4_f0 4) z.1) z.2.1) z.2.2)).re) := by
      intro θ
      have hcard2 : ((p4_hbox P ×ˢ p4_hbox P).card : ℝ) ≤ (2 * (P : ℝ)) ^ 2 := by
        rw [Finset.card_product, Nat.cast_mul, sq]
        exact mul_le_mul (p4_hbox_card hP) (p4_hbox_card hP) (Nat.cast_nonneg _) h2P_nn
      have hcs2 := p4_family_cs hP (p4_hbox P ×ˢ p4_hbox P)
        (fun z => p4_childZ (p4_childZ A z.1) z.2)
        (fun z => p4_dfZ (p4_dfZ (p4_f0 4) z.1) z.2) hcard2
        (fun z _ => (p4_childZ_sub _ _).trans ((p4_childZ_sub _ _).trans hA)) θ
      calc ‖expSum A 4 θ‖ ^ 8
          = (‖expSum A 4 θ‖ ^ 4) ^ 2 := by ring
        _ ≤ ((2 * (P : ℝ)) * Finset.sum (p4_hbox P ×ˢ p4_hbox P) (fun z =>
              (p4_waveZ θ (p4_childZ (p4_childZ A z.1) z.2)
                (p4_dfZ (p4_dfZ (p4_f0 4) z.1) z.2)).re)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hp2 θ) 2
        _ = ((2 * (P : ℝ)) ^ 2) * (Finset.sum (p4_hbox P ×ˢ p4_hbox P) (fun z =>
              (p4_waveZ θ (p4_childZ (p4_childZ A z.1) z.2)
                (p4_dfZ (p4_dfZ (p4_f0 4) z.1) z.2)).re)) ^ 2 := by ring
        _ ≤ ((2 * (P : ℝ)) ^ 2) * (((2 * (P : ℝ)) ^ 2) *
              Finset.sum (p4_hbox P ×ˢ p4_hbox P) (fun z =>
                Finset.sum (p4_hbox P) (fun h₃ =>
                  (p4_waveZ θ (p4_childZ (p4_childZ (p4_childZ A z.1) z.2) h₃)
                    (p4_dfZ (p4_dfZ (p4_dfZ (p4_f0 4) z.1) z.2) h₃)).re))) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = _ := by
            rw [← mul_assoc, show (2 * (P : ℝ)) ^ 2 * (2 * (P : ℝ)) ^ 2 = (2 * (P : ℝ)) ^ 4 by ring]
            refine congrArg (((2 * (P : ℝ)) ^ 4) * ·) ?_
            rw [Finset.sum_product, Finset.sum_product]
            refine Finset.sum_congr rfl fun h₁ _ => ?_
            rw [Finset.sum_product]
    simpa using p4_step_combine (p4_hbox P ×ˢ (p4_hbox P ×ˢ p4_hbox P))
      (fun z => z.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.2.2 ≠ 0)
      (fun z => p4_childZ (p4_childZ (p4_childZ A z.1) z.2.1) z.2.2)
      (fun z => p4_dfZ (p4_dfZ (p4_dfZ (p4_f0 4) z.1) z.2.1) z.2.2) A hk1 (by decide)
      (pow_nonneg h2P_nn 4) hp3
      (fun z hz x => by
        have hnot := (Finset.mem_filter.mp hz).2
        by_cases h1 : z.1 = 0
        · rw [h1]; unfold p4_dfZ p4_f0; ring
        by_cases h2 : z.2.1 = 0
        · rw [h2]; unfold p4_dfZ p4_f0; ring
        have h3 : z.2.2 = 0 := by
          rcases not_and_or.mp hnot with h1' | h23
          · exact absurd (not_not.mp h1') h1
          rcases not_and_or.mp h23 with h2' | h3'
          · exact absurd (not_not.mp h2') h2
          exact not_not.mp h3'
        rw [h3]; unfold p4_dfZ p4_f0; ring)
      (p4_zero_r3 hP hA)
      (p4_hits_r3 A)

private lemma p4_primeSet_sub (P : ℕ) : primeSet P ⊆ Finset.Icc 1 P :=
  Finset.filter_subset _ _

private lemma p4_primeSet_upper (H : HypT13) :
    ∃ C_AP : ℝ, 0 < C_AP ∧ ∀ P : ℕ, 3 ≤ P →
      ((primeSet P).card : ℝ) ≤ C_AP * (P : ℝ) / Real.log (P : ℝ) := by
  obtain ⟨C_AP, hC_pos, hAP⟩ := H.lemma_3_selberg_ap
  refine ⟨C_AP, hC_pos, fun P hP3 => ?_⟩
  have h1P : (1 : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ P by omega)) (by norm_num)
  have hcop : Nat.Coprime 0 1 := (Nat.coprime_zero_left 1).mpr rfl
  have h := hAP P 1 0 hP3 le_rfl h1P hcop
  have hflt : (primeSet P).filter (fun p => Nat.mod p 1 = Nat.mod 0 1) = primeSet P := by
    refine Finset.filter_eq_self.mpr fun p _ => ?_
    exact (Nat.mod_one p).trans (Nat.mod_one 0).symm
  rw [hflt, Nat.totient_one, Nat.cast_one, one_mul] at h
  exact h

private lemma p4_log_ge_one {P : ℕ} (hP : 3 ≤ P) : 1 ≤ Real.log (P : ℝ) := by
  have hexp : Real.exp 1 ≤ (P : ℝ) := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    linarith
  have h := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at h

theorem lemma_11_endpoint_moments (H : HypT13) :
    ∃ K3 K4 : ℝ, 0 < K3 ∧ 0 < K4 ∧ ∀ P : ℕ, 1 ≤ P → ∀ A : Finset ℕ, A ⊆ primeSet P →
      powMoment A 3 8 ≤ K3 * (P : ℝ) ^ 5 ∧
      powMoment A 4 16 ≤ K4 * (P : ℝ) ^ 12 ∧
      intervalIntegral (fun α : ℝ =>
        ‖Finset.sum (A.image (fun x => -((x ^ 3 : ℕ) : ℤ)))
          (fun m => Complex.exp (((2 * Real.pi * (m : ℝ) * α : ℝ) : ℂ) * Complex.I))‖ ^ 8)
        (0 : ℝ) 1 MeasureTheory.volume ≤ K3 * (P : ℝ) ^ 5 ∧
      intervalIntegral (fun α : ℝ =>
        ‖Finset.sum (A.image (fun x => -((x ^ 4 : ℕ) : ℤ)))
          (fun m => Complex.exp (((2 * Real.pi * (m : ℝ) * α : ℝ) : ℂ) * Complex.I))‖ ^ 16)
        (0 : ℝ) 1 MeasureTheory.volume ≤ K4 * (P : ℝ) ^ 12 := by
  obtain ⟨C_AP, hCAP, hpi⟩ := p4_primeSet_upper H
  obtain ⟨K_div, hKdiv, hdiv⟩ := H.lemma_9_prime_div_mean
  let C34 : ℝ := C_AP ^ 2 + 2 * K_div
  let K3 : ℝ := max 8 (4 * C_AP ^ 2 * C34 + 8 * K_div)
  let C48 : ℝ := 4 * C_AP ^ 2 * C34 + 8 * K_div
  let K4 : ℝ := max 16 (16 * (3 * C_AP ^ 3 * C48 + 8 * K_div))
  have hK3_pos : 0 < K3 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hK4_pos : 0 < K4 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨K3, K4, hK3_pos, hK4_pos, ?_⟩
  intro P hP1 A hA
  have hmono3 : powMoment A 3 8 ≤ powMoment (primeSet P) 3 8 :=
    p4_powMoment_mono hA (by decide) 4
  have hmono4 : powMoment A 4 16 ≤ powMoment (primeSet P) 4 16 :=
    p4_powMoment_mono hA (by decide) 8
  have hmain : powMoment (primeSet P) 3 8 ≤ K3 * (P : ℝ) ^ 5 ∧
      powMoment (primeSet P) 4 16 ≤ K4 * (P : ℝ) ^ 12 := by
    by_cases hP3 : 3 ≤ P
    · set B := primeSet P
      set E : ℝ := (B.card : ℝ)
      set L : ℝ := Real.log (P : ℝ)
      have hL1 : 1 ≤ L := p4_log_ge_one hP3
      have hL0 : 0 < L := by linarith
      have hP2 : 2 ≤ P := by omega
      have hP_nn : 0 ≤ (P : ℝ) := Nat.cast_nonneg P
      have hE_nn : 0 ≤ E := Nat.cast_nonneg _
      have hE_ub : E ≤ C_AP * (P : ℝ) / L := hpi P hP3
      have hB_sub : B ⊆ Finset.Icc 1 P := p4_primeSet_sub P
      have hEL_le : E * E ≤ C_AP ^ 2 * (P : ℝ) ^ 2 / L ^ 2 := by
        calc E * E ≤ (C_AP * (P : ℝ) / L) * (C_AP * (P : ℝ) / L) :=
              mul_le_mul hE_ub hE_ub hE_nn (by positivity)
          _ = C_AP ^ 2 * (P : ℝ) ^ 2 / L ^ 2 := by ring
      have hinvL2 : 1 / L ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hL1) (sq_nonneg L)
      have hI3_4 : powMoment B 3 4 ≤ C34 * (P : ℝ) ^ 2 * L ^ 2 := by
        have hw := lemma_10_weyl_diff 3 1 P (Or.inl ⟨rfl, Or.inl rfl⟩) hP1 B hB_sub
        have hd := hdiv 3 1 P (Or.inl ⟨rfl, Or.inl rfl⟩) hP2
        simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, pow_zero, one_mul, Nat.cast_one,
          pow_one, ite_true] at hw hd
        rw [p4_powMoment_two B (by decide)] at hw
        have h1 : E * E ≤ C_AP ^ 2 * (P : ℝ) ^ 2 * L ^ 2 := by
          calc E * E ≤ C_AP ^ 2 * (P : ℝ) ^ 2 * (1 / L ^ 2) := by
                simpa [div_eq_mul_inv] using hEL_le
            _ ≤ C_AP ^ 2 * (P : ℝ) ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left hinvL2 (by positivity)
            _ ≤ C_AP ^ 2 * (P : ℝ) ^ 2 * L ^ 2 :=
                mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by positivity)
        calc powMoment B 3 4
            ≤ E * E + 2 * (K_div * (P : ℝ) ^ 2 * L ^ 2) :=
              hw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by norm_num)))
          _ ≤ C_AP ^ 2 * (P : ℝ) ^ 2 * L ^ 2 + 2 * (K_div * (P : ℝ) ^ 2 * L ^ 2) :=
              (add_le_add h1 le_rfl)
          _ = C34 * (P : ℝ) ^ 2 * L ^ 2 := by dsimp only [C34]; ring
      have hI3_8 : powMoment B 3 8 ≤ K3 * (P : ℝ) ^ 5 := by
        have hw := lemma_10_weyl_diff 3 2 P (Or.inl ⟨rfl, Or.inr rfl⟩) hP1 B hB_sub
        have hd := hdiv 3 2 P (Or.inl ⟨rfl, Or.inr rfl⟩) hP2
        have hv2 : ¬(2 : ℕ) = 1 := by decide
        simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, pow_one, Nat.cast_ofNat, hv2,
          ite_false, mul_one] at hw hd
        have hE2 : E ^ 2 ≤ C_AP ^ 2 * (P : ℝ) ^ 2 / L ^ 2 := by simpa only [sq] using hEL_le
        have hprod : E ^ 2 * powMoment B 3 4 ≤ C_AP ^ 2 * C34 * (P : ℝ) ^ 4 := by
          calc E ^ 2 * powMoment B 3 4
              ≤ (C_AP ^ 2 * (P : ℝ) ^ 2 / L ^ 2) * (C34 * (P : ℝ) ^ 2 * L ^ 2) :=
                mul_le_mul hE2 hI3_4 (p4_powMoment_nonneg B 3 4) (by positivity)
            _ = C_AP ^ 2 * C34 * (P : ℝ) ^ 4 := by field_simp [hL0.ne']
        calc powMoment B 3 8
            ≤ 2 * (P : ℝ) * (2 * (C_AP ^ 2 * C34 * (P : ℝ) ^ 4) + 4 * (K_div * (P : ℝ) ^ 4)) := by
              refine hw.trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ 2 * (P : ℝ) by positivity))
              nlinarith [hprod, hd]
          _ = (4 * C_AP ^ 2 * C34 + 8 * K_div) * (P : ℝ) ^ 5 := by ring
          _ ≤ K3 * (P : ℝ) ^ 5 :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have hI4_4 : powMoment B 4 4 ≤ C34 * (P : ℝ) ^ 2 * L ^ 3 := by
        have hw := lemma_10_weyl_diff 4 1 P (Or.inr ⟨rfl, Or.inl rfl⟩) hP1 B hB_sub
        have hd := hdiv 4 1 P (Or.inr ⟨rfl, Or.inl rfl⟩) hP2
        simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, pow_zero, one_mul, Nat.cast_one,
          pow_one, ite_true] at hw hd
        rw [p4_powMoment_two B (by decide)] at hw
        have h1 : E * E ≤ C_AP ^ 2 * (P : ℝ) ^ 2 * L ^ 3 := by
          calc E * E ≤ C_AP ^ 2 * (P : ℝ) ^ 2 * (1 / L ^ 2) := by
                simpa [div_eq_mul_inv] using hEL_le
            _ ≤ C_AP ^ 2 * (P : ℝ) ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left hinvL2 (by positivity)
            _ ≤ C_AP ^ 2 * (P : ℝ) ^ 2 * L ^ 3 :=
                mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by positivity)
        calc powMoment B 4 4
            ≤ E * E + 2 * (K_div * (P : ℝ) ^ 2 * L ^ 3) :=
              hw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by norm_num)))
          _ ≤ C_AP ^ 2 * (P : ℝ) ^ 2 * L ^ 3 + 2 * (K_div * (P : ℝ) ^ 2 * L ^ 3) :=
              (add_le_add h1 le_rfl)
          _ = C34 * (P : ℝ) ^ 2 * L ^ 3 := by dsimp only [C34]; ring
      have hI4_8 : powMoment B 4 8 ≤ C48 * (P : ℝ) ^ 5 * L := by
        have hw := lemma_10_weyl_diff 4 2 P (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩) hP1 B hB_sub
        have hd := hdiv 4 2 P (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩) hP2
        have hv2 : ¬(2 : ℕ) = 1 := by decide
        simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, pow_one, Nat.cast_ofNat, hv2,
          ite_false, mul_one] at hw hd
        have hE2 : E ^ 2 ≤ C_AP ^ 2 * (P : ℝ) ^ 2 / L ^ 2 := by simpa only [sq] using hEL_le
        have hprod : E ^ 2 * powMoment B 4 4 ≤ C_AP ^ 2 * C34 * (P : ℝ) ^ 4 * L := by
          calc E ^ 2 * powMoment B 4 4
              ≤ (C_AP ^ 2 * (P : ℝ) ^ 2 / L ^ 2) * (C34 * (P : ℝ) ^ 2 * L ^ 3) :=
                mul_le_mul hE2 hI4_4 (p4_powMoment_nonneg B 4 4) (by positivity)
            _ = C_AP ^ 2 * C34 * (P : ℝ) ^ 4 * L := by field_simp [hL0.ne']
        have hdL : K_div * (P : ℝ) ^ 4 ≤ K_div * (P : ℝ) ^ 4 * L :=
          le_mul_of_one_le_right (by positivity) hL1
        calc powMoment B 4 8
            ≤ 2 * (P : ℝ) * (2 * (C_AP ^ 2 * C34 * (P : ℝ) ^ 4 * L) +
                4 * (K_div * (P : ℝ) ^ 4 * L)) := by
              refine hw.trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ 2 * (P : ℝ) by positivity))
              nlinarith [hprod, hd, hdL]
          _ = C48 * (P : ℝ) ^ 5 * L := by dsimp only [C48]; ring
      have hI4_16 : powMoment B 4 16 ≤ K4 * (P : ℝ) ^ 12 := by
        have hw := lemma_10_weyl_diff 4 3 P (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩) hP1 B hB_sub
        have hd := hdiv 4 3 P (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩) hP2
        have hv3 : ¬(3 : ℕ) = 1 := by decide
        simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat, hv3, ite_false,
          mul_one] at hw hd
        have hE3 : E ^ 3 ≤ C_AP ^ 3 * (P : ℝ) ^ 3 / L ^ 3 := by
          calc E ^ 3 ≤ (C_AP * (P : ℝ) / L) ^ 3 := pow_le_pow_left₀ hE_nn hE_ub 3
            _ = C_AP ^ 3 * (P : ℝ) ^ 3 / L ^ 3 := by ring
        have hprod : E ^ 3 * powMoment B 4 8 ≤ C_AP ^ 3 * C48 * (P : ℝ) ^ 8 := by
          calc E ^ 3 * powMoment B 4 8
              ≤ (C_AP ^ 3 * (P : ℝ) ^ 3 / L ^ 3) * (C48 * (P : ℝ) ^ 5 * L) :=
                mul_le_mul hE3 hI4_8 (p4_powMoment_nonneg B 4 8) (by positivity)
            _ = C_AP ^ 3 * C48 * (P : ℝ) ^ 8 * (1 / L ^ 2) := by field_simp [hL0.ne']
            _ ≤ C_AP ^ 3 * C48 * (P : ℝ) ^ 8 * 1 :=
                mul_le_mul_of_nonneg_left hinvL2 (by positivity)
            _ = C_AP ^ 3 * C48 * (P : ℝ) ^ 8 := mul_one _
        calc powMoment B 4 16
            ≤ (2 * (P : ℝ)) ^ 4 * (3 * (C_AP ^ 3 * C48 * (P : ℝ) ^ 8) +
                8 * (K_div * (P : ℝ) ^ 8)) := by
              refine hw.trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ (2 * (P : ℝ)) ^ 4 by positivity))
              nlinarith [hprod, hd]
          _ = 16 * (3 * C_AP ^ 3 * C48 + 8 * K_div) * (P : ℝ) ^ 12 := by ring
          _ ≤ K4 * (P : ℝ) ^ 12 :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      exact ⟨hI3_8, hI4_16⟩
    · have hP2 : P ≤ 2 := by omega
      have hPR2 : (P : ℝ) ≤ 2 := by exact_mod_cast hP2
      have hcard : ((primeSet P).card : ℝ) ≤ (P : ℝ) := by
        have hc : (primeSet P).card ≤ P := by
          simpa [Nat.card_Icc] using Finset.card_le_card (p4_primeSet_sub P)
        exact_mod_cast hc
      have h8 : powMoment (primeSet P) 3 8 ≤ K3 * (P : ℝ) ^ 5 := by
        calc powMoment (primeSet P) 3 8
            ≤ ((primeSet P).card : ℝ) ^ 8 := p4_powMoment_trivial _ 3 8
          _ ≤ (P : ℝ) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 8
          _ = (P : ℝ) ^ 3 * (P : ℝ) ^ 5 := by ring
          _ ≤ 8 * (P : ℝ) ^ 5 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc (P : ℝ) ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hPR2 3
                _ = 8 := by norm_num
          _ ≤ K3 * (P : ℝ) ^ 5 :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h16 : powMoment (primeSet P) 4 16 ≤ K4 * (P : ℝ) ^ 12 := by
        calc powMoment (primeSet P) 4 16
            ≤ ((primeSet P).card : ℝ) ^ 16 := p4_powMoment_trivial _ 4 16
          _ ≤ (P : ℝ) ^ 16 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 16
          _ = (P : ℝ) ^ 4 * (P : ℝ) ^ 12 := by ring
          _ ≤ 16 * (P : ℝ) ^ 12 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc (P : ℝ) ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hPR2 4
                _ = 16 := by norm_num
          _ ≤ K4 * (P : ℝ) ^ 12 :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      exact ⟨h8, h16⟩
  have hb3 : powMoment A 3 8 ≤ K3 * (P : ℝ) ^ 5 := hmono3.trans hmain.1
  have hb4 : powMoment A 4 16 ≤ K4 * (P : ℝ) ^ 12 := hmono4.trans hmain.2
  refine ⟨hb3, hb4, ?_, ?_⟩
  · exact (p4_powMoment_eq_neg A (by decide : 1 ≤ 3) 8).symm.trans_le hb3
  · exact (p4_powMoment_eq_neg A (by decide : 1 ≤ 4) 16).symm.trans_le hb4

private lemma p4_shift_card (B : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (B.image (fun l => -((l ^ k : ℕ) : ℤ))).card = B.card :=
  Finset.card_image_of_injective B (p4_neg_pow_inj hk)

private lemma p4_bad_shift_box {M k : ℕ}
    (B : Finset ℕ) (hB : B ⊆ primeSet M) :
    ∀ z ∈ B.image (fun l => -((l ^ k : ℕ) : ℤ)),
      -((M ^ k : ℕ) : ℤ) ≤ z ∧ z ≤ ((M ^ k : ℕ) : ℤ) := by
  intro z hz
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
  have hlM : l ≤ M := (Finset.mem_Icc.mp (p4_primeSet_sub M (hB hl))).2
  have hpow : l ^ k ≤ M ^ k := Nat.pow_le_pow_left hlM k
  omega

private lemma p4_bad_shift_miss {N M k : ℕ}
    [DecidablePred (fun l : ℕ => ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ k)] :
    ∀ z ∈ (((Finset.Icc 1 M).filter Nat.Prime).filter
        (fun l => ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ k)).image
        (fun l => -((l ^ k : ℕ) : ℤ)),
      ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧
        ((p₁ : ℤ) + (p₂ : ℤ) = (N : ℤ) + (2 : ℤ) * z) := by
  intro z hz
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
  rintro ⟨p₁, p₂, hp₁, hp₂, he⟩
  refine (Finset.mem_filter.mp hl).2 ⟨p₁, p₂, hp₁, hp₂, ?_⟩
  have hcast : (N : ℤ) = (p₁ : ℤ) + (p₂ : ℤ) + 2 * ((l ^ k : ℕ) : ℤ) := by linarith
  exact_mod_cast hcast

private lemma p4_close_k3 {b p m c0 K3 B4 C L V w : ℝ}
    (_hb_nn : 0 ≤ b) (hp_nn : 0 ≤ p) (hm_pos : 0 < m)
    (hc0 : 0 < c0) (hK3 : 0 < K3) (hB4 : 0 < B4) (hC : 0 < C)
    (hL_pos : 0 < L) (hV_pos : 0 < V) (hw_pos : 0 < w)
    (hC8 : B4 * K3 * 8 * (13 / c0) ^ (8 : ℕ) ≤ C ^ (8 : ℕ))
    (hY_half : L ^ (6 : ℝ) * V ^ ((16 : ℝ) / 3) * w / 2 ≤ m)
    (hP_lb : (c0 / 13) * m / V ≤ p)
    (hstep : b ^ (8 : ℕ) ≤ B4 * K3 * L ^ (9 : ℕ) * m ^ ((3 : ℝ) / 2) * m ^ (5 : ℕ)) :
    b ≤ C * w ^ (-(3 : ℝ) / 16) * p := by
  let R3 : ℝ := B4 * K3 * 8 * (13 / c0) ^ (8 : ℕ)
  have hm32_lb : (1 / 8 : ℝ) * L ^ 9 * V ^ 8 * w ^ ((3 : ℝ) / 2) ≤ m ^ ((3 : ℝ) / 2) := by
    have hp := Real.rpow_le_rpow (by positivity) hY_half (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)
    have hhalf : (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) := by
      refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    have hexp : (L ^ (6 : ℝ) * V ^ ((16 : ℝ) / 3) * w / 2) ^ ((3 : ℝ) / 2) =
        (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * L ^ 9 * V ^ 8 * w ^ ((3 : ℝ) / 2) := by
      rw [show L ^ (6 : ℝ) * V ^ ((16 : ℝ) / 3) * w / 2 =
          (1 / 2 : ℝ) * (L ^ (6 : ℝ) * (V ^ ((16 : ℝ) / 3) * w)) by ring,
        Real.mul_rpow (by norm_num) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hw_pos.le,
        ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hV_pos.le,
        show (6 : ℝ) * ((3 : ℝ) / 2) = ((9 : ℕ) : ℝ) by norm_num,
        show ((16 : ℝ) / 3) * ((3 : ℝ) / 2) = ((8 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
      ring
    rw [hexp] at hp
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hhalf (by positivity)) (by positivity))
      (by positivity)).trans hp
  have hm_split : m ^ ((3 : ℝ) / 2) * (m ^ ((3 : ℝ) / 2) * m ^ 5) = m ^ 8 := by
    rw [← mul_assoc, ← Real.rpow_add hm_pos,
      show (3 : ℝ) / 2 + (3 : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    ring
  have hm8_ub : m ^ 8 ≤ (13 / c0) ^ 8 * V ^ 8 * p ^ 8 := by
    have hm_le : m ≤ (13 / c0) * V * p := by
      have h1 := (div_le_iff₀ hV_pos).mp hP_lb
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 13 / c0 by positivity)
      calc m = (13 / c0) * ((c0 / 13) * m) := by field_simp [hc0.ne']
        _ ≤ (13 / c0) * (p * V) := h2
        _ = (13 / c0) * V * p := by ring
    calc m ^ 8 ≤ ((13 / c0) * V * p) ^ 8 := pow_le_pow_left₀ hm_pos.le hm_le 8
      _ = (13 / c0) ^ 8 * V ^ 8 * p ^ 8 := by ring
  have hw_cancel : w ^ ((3 : ℝ) / 2) * (w ^ (-(3 : ℝ) / 16)) ^ (8 : ℕ) = 1 := by
    rw [← Real.rpow_mul_natCast hw_pos.le, ← Real.rpow_add hw_pos,
      show (3 : ℝ) / 2 + (-(3 : ℝ) / 16) * ((8 : ℕ) : ℝ) = 0 by norm_num,
      Real.rpow_zero]
  have hpow8 : b ^ 8 ≤ (C * w ^ (-(3 : ℝ) / 16) * p) ^ 8 := by
    have hpos_den : 0 < (1 / 8 : ℝ) * L ^ 9 * V ^ 8 * w ^ ((3 : ℝ) / 2) := by positivity
    suffices hmul : ((1 / 8 : ℝ) * L ^ 9 * V ^ 8 * w ^ ((3 : ℝ) / 2)) * b ^ 8 ≤
        ((1 / 8 : ℝ) * L ^ 9 * V ^ 8 * w ^ ((3 : ℝ) / 2)) *
          (C * w ^ (-(3 : ℝ) / 16) * p) ^ 8 from
      le_of_mul_le_mul_left hmul hpos_den
    calc ((1 / 8 : ℝ) * L ^ 9 * V ^ 8 * w ^ ((3 : ℝ) / 2)) * b ^ 8
        ≤ m ^ ((3 : ℝ) / 2) * (B4 * K3 * L ^ 9 * m ^ ((3 : ℝ) / 2) * m ^ 5) :=
          mul_le_mul hm32_lb hstep (by positivity) (by positivity)
      _ = B4 * K3 * L ^ 9 * (m ^ ((3 : ℝ) / 2) * (m ^ ((3 : ℝ) / 2) * m ^ 5)) := by ring
      _ = B4 * K3 * L ^ 9 * m ^ 8 := by rw [hm_split]
      _ ≤ B4 * K3 * L ^ 9 * ((13 / c0) ^ 8 * V ^ 8 * p ^ 8) :=
          mul_le_mul_of_nonneg_left hm8_ub (by positivity)
      _ = ((1 / 8 : ℝ) * L ^ 9 * V ^ 8 * 1) * (R3 * p ^ 8) := by
          dsimp only [R3]; ring
      _ = ((1 / 8 : ℝ) * L ^ 9 * V ^ 8 *
            (w ^ ((3 : ℝ) / 2) * (w ^ (-(3 : ℝ) / 16)) ^ (8 : ℕ))) * (R3 * p ^ 8) := by
          rw [hw_cancel]
      _ ≤ ((1 / 8 : ℝ) * L ^ 9 * V ^ 8 *
            (w ^ ((3 : ℝ) / 2) * (w ^ (-(3 : ℝ) / 16)) ^ (8 : ℕ))) * (C ^ 8 * p ^ 8) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hC8 (pow_nonneg hp_nn 8)) (by positivity)
      _ = ((1 / 8 : ℝ) * L ^ 9 * V ^ 8 * w ^ ((3 : ℝ) / 2)) *
            (C * w ^ (-(3 : ℝ) / 16) * p) ^ 8 := by ring
  exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity) hpow8

private lemma p4_close_k4 {b p m c0 K4 B8 C L V w : ℝ}
    (_hb_nn : 0 ≤ b) (hp_nn : 0 ≤ p) (hm_pos : 0 < m)
    (hc0 : 0 < c0) (hK4 : 0 < K4) (hB8 : 0 < B8) (hC : 0 < C)
    (hL_pos : 0 < L) (hV_pos : 0 < V) (hw_pos : 0 < w)
    (hC16 : B8 * K4 * 4 * (18 / c0) ^ (16 : ℕ) ≤ C ^ (16 : ℕ))
    (hY_half : L ^ ((17 : ℝ) / 2) * V ^ (8 : ℝ) * w / 2 ≤ m)
    (hP_lb : (c0 / 18) * m / V ≤ p)
    (hstep : b ^ (16 : ℕ) ≤ B8 * K4 * L ^ (17 : ℕ) * m ^ (14 : ℕ)) :
    b ≤ C * w ^ (-(1 : ℝ) / 8) * p := by
  let R4 : ℝ := B8 * K4 * 4 * (18 / c0) ^ (16 : ℕ)
  have hm2_lb : (1 / 4 : ℝ) * L ^ 17 * V ^ 16 * w ^ 2 ≤ m ^ 2 := by
    have hp := pow_le_pow_left₀ (by positivity) hY_half 2
    have hL17 : (L ^ ((17 : ℝ) / 2)) ^ (2 : ℕ) = L ^ 17 := by
      rw [← Real.rpow_mul_natCast hL_pos.le,
        show ((17 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((17 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hV16 : (V ^ (8 : ℝ)) ^ (2 : ℕ) = V ^ 16 := by
      rw [← Real.rpow_mul_natCast hV_pos.le,
        show (8 : ℝ) * ((2 : ℕ) : ℝ) = ((16 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hexp : (L ^ ((17 : ℝ) / 2) * V ^ (8 : ℝ) * w / 2) ^ 2 =
        (1 / 4 : ℝ) * L ^ 17 * V ^ 16 * w ^ 2 := by
      calc (L ^ ((17 : ℝ) / 2) * V ^ (8 : ℝ) * w / 2) ^ 2
          = (1 / 4 : ℝ) * (L ^ ((17 : ℝ) / 2)) ^ (2 : ℕ) * (V ^ (8 : ℝ)) ^ (2 : ℕ) * w ^ 2 := by ring
        _ = (1 / 4 : ℝ) * L ^ 17 * V ^ 16 * w ^ 2 := by rw [hL17, hV16]
    rwa [hexp] at hp
  have hm16_ub : m ^ 16 ≤ (18 / c0) ^ 16 * V ^ 16 * p ^ 16 := by
    have hm_le : m ≤ (18 / c0) * V * p := by
      have h1 := (div_le_iff₀ hV_pos).mp hP_lb
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 18 / c0 by positivity)
      calc m = (18 / c0) * ((c0 / 18) * m) := by field_simp [hc0.ne']
        _ ≤ (18 / c0) * (p * V) := h2
        _ = (18 / c0) * V * p := by ring
    calc m ^ 16 ≤ ((18 / c0) * V * p) ^ 16 := pow_le_pow_left₀ hm_pos.le hm_le 16
      _ = (18 / c0) ^ 16 * V ^ 16 * p ^ 16 := by ring
  have hw_cancel : w ^ 2 * (w ^ (-(1 : ℝ) / 8)) ^ (16 : ℕ) = 1 := by
    rw [← Real.rpow_natCast w 2, ← Real.rpow_mul_natCast hw_pos.le, ← Real.rpow_add hw_pos,
      show ((2 : ℕ) : ℝ) + (-(1 : ℝ) / 8) * ((16 : ℕ) : ℝ) = 0 by norm_num,
      Real.rpow_zero]
  have hpow16 : b ^ 16 ≤ (C * w ^ (-(1 : ℝ) / 8) * p) ^ 16 := by
    have hpos_den : 0 < (1 / 4 : ℝ) * L ^ 17 * V ^ 16 * w ^ 2 := by positivity
    suffices hmul : ((1 / 4 : ℝ) * L ^ 17 * V ^ 16 * w ^ 2) * b ^ 16 ≤
        ((1 / 4 : ℝ) * L ^ 17 * V ^ 16 * w ^ 2) *
          (C * w ^ (-(1 : ℝ) / 8) * p) ^ 16 from
      le_of_mul_le_mul_left hmul hpos_den
    calc ((1 / 4 : ℝ) * L ^ 17 * V ^ 16 * w ^ 2) * b ^ 16
        ≤ m ^ 2 * (B8 * K4 * L ^ 17 * m ^ 14) :=
          mul_le_mul hm2_lb hstep (by positivity) (by positivity)
      _ = B8 * K4 * L ^ 17 * m ^ 16 := by ring
      _ ≤ B8 * K4 * L ^ 17 * ((18 / c0) ^ 16 * V ^ 16 * p ^ 16) :=
          mul_le_mul_of_nonneg_left hm16_ub (by positivity)
      _ = ((1 / 4 : ℝ) * L ^ 17 * V ^ 16 * 1) * (R4 * p ^ 16) := by
          dsimp only [R4]; ring
      _ = ((1 / 4 : ℝ) * L ^ 17 * V ^ 16 * (w ^ 2 * (w ^ (-(1 : ℝ) / 8)) ^ (16 : ℕ))) *
            (R4 * p ^ 16) := by rw [hw_cancel]
      _ ≤ ((1 / 4 : ℝ) * L ^ 17 * V ^ 16 * (w ^ 2 * (w ^ (-(1 : ℝ) / 8)) ^ (16 : ℕ))) *
            (C ^ 16 * p ^ 16) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hC16 (pow_nonneg hp_nn 16)) (by positivity)
      _ = ((1 / 4 : ℝ) * L ^ 17 * V ^ 16 * w ^ 2) *
            (C * w ^ (-(1 : ℝ) / 8) * p) ^ 16 := by ring
  exact le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) (by positivity) hpow16

theorem lemma_14_assembly (H : HypT13) : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∃ C : ℝ, 0 < C ∧ ∀ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop → (∀ᶠ N : ℕ in Filter.atTop, 1 ≤ ω N ∧ ω N ≤ Real.log (N : ℝ)) → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (let M₃ : ℕ := ⌊(Real.log (N : ℝ)) ^ (6 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ ((16 : ℝ) / 3) * ω N⌋₊; let P₃ := (Finset.Icc 1 M₃).filter Nat.Prime; let Bad₃ := P₃.filter (fun l => ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ 3); (Bad₃.card : ℝ) ≤ C * (ω N) ^ (-(3 : ℝ) / 16) * (P₃.card : ℝ)) ∧ (let M₄ : ℕ := ⌊(Real.log (N : ℝ)) ^ ((17 : ℝ) / 2) * (Real.log (Real.log (N : ℝ))) ^ (8 : ℝ) * ω N⌋₊; let P₄ := (Finset.Icc 1 M₄).filter Nat.Prime; let Bad₄ := P₄.filter (fun l => ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ 4); (Bad₄.card : ℝ) ≤ C * (ω N) ^ (-(1 : ℝ) / 8) * (P₄.card : ℝ))) := by
  classical
  intro hGRH
  obtain ⟨c0, hc0, P0, hP0_3, hprime_lb⟩ := H.lemma_2_prime_lower
  obtain ⟨K3, K4, hK3, hK4, hmom⟩ := lemma_11_endpoint_moments H
  obtain ⟨B4, hB4, X4, hE4⟩ := Conjectures.Goldbach.SingleNGeneral2sEnergyGrh hGRH (4 : ℝ) (by norm_num)
  obtain ⟨B8, hB8, X8, hE8⟩ := Conjectures.Goldbach.SingleNGeneral2sEnergyGrh hGRH (8 : ℝ) (by norm_num)
  let R3 : ℝ := B4 * K3 * 8 * (13 / c0) ^ (8 : ℕ)
  let R4 : ℝ := B8 * K4 * 4 * (18 / c0) ^ (16 : ℕ)
  let C : ℝ := max 1 (max (R3 ^ ((1 : ℝ) / 8)) (R4 ^ ((1 : ℝ) / 16)))
  have hR3_pos : 0 < R3 := by dsimp only [R3]; positivity
  have hR4_pos : 0 < R4 := by dsimp only [R4]; positivity
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC8 : R3 ≤ C ^ (8 : ℕ) := by
    have hle : R3 ^ ((1 : ℝ) / 8) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc R3 = (R3 ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) := by
          rw [← Real.rpow_mul_natCast hR3_pos.le]
          norm_num
      _ ≤ C ^ (8 : ℕ) := pow_le_pow_left₀ (by positivity) hle 8
  have hC16 : R4 ≤ C ^ (16 : ℕ) := by
    have hle : R4 ^ ((1 : ℝ) / 16) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc R4 = (R4 ^ ((1 : ℝ) / 16)) ^ (16 : ℕ) := by
          rw [← Real.rpow_mul_natCast hR4_pos.le]
          norm_num
      _ ≤ C ^ (16 : ℕ) := pow_le_pow_left₀ (by positivity) hle 16
  have htend_log : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have htend_ll : Filter.Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp htend_log
  have htend_l6 : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (6 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 6)).comp htend_log
  have hev_size : ∀ᶠ N : ℕ in Filter.atTop,
      2 ≤ N ∧ X4 ≤ N ∧ X8 ≤ N ∧
      1 ≤ Real.log (Real.log (N : ℝ)) ∧
      (P0 : ℝ) + 2 ≤ (Real.log (N : ℝ)) ^ (6 : ℝ) ∧
      (Real.log (N : ℝ)) ^ (72 : ℝ) ≤ (1 / 4000 : ℝ) * (N : ℝ) ∧
      (Real.log (N : ℝ)) ^ (76 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2,
      Filter.eventually_ge_atTop X4,
      Filter.eventually_ge_atTop X8,
      htend_ll.eventually_ge_atTop 1,
      htend_l6.eventually_ge_atTop ((P0 : ℝ) + 2),
      PrimePowerShift.log_power_small 72 (1 / 4000) (by norm_num),
      PrimePowerShift.log_power_small 76 (1 / 2) (by norm_num)]
      with N h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨N_size, hN_size⟩ := Filter.eventually_atTop.mp hev_size
  refine ⟨C, hC_pos, ?_⟩
  intro ω _hω_tend hω_ev
  obtain ⟨N_ω, hN_ω⟩ := Filter.eventually_atTop.mp hω_ev
  refine ⟨max N_size N_ω, ?_⟩
  intro N hN0 hEven
  obtain ⟨hN2, hNX4, hNX8, hV1, hL6P0, hL72, hL76⟩ :=
    hN_size N ((le_max_left _ _).trans hN0)
  obtain ⟨hw1, hwL⟩ := hN_ω N ((le_max_right _ _).trans hN0)
  set L : ℝ := Real.log (N : ℝ)
  set V : ℝ := Real.log L
  set w : ℝ := ω N
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hL1 : 1 ≤ L := by
    by_contra hlt
    push Not at hlt
    have hle0 : V ≤ 0 := Real.log_nonpos hL_pos.le hlt.le
    linarith
  have hVL : V ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
  have hV_pos : 0 < V := by linarith
  have hw_pos : 0 < w := by linarith
  let Y3 : ℝ := L ^ (6 : ℝ) * V ^ ((16 : ℝ) / 3) * w
  let Y4 : ℝ := L ^ ((17 : ℝ) / 2) * V ^ (8 : ℝ) * w
  let M₃ : ℕ := ⌊Y3⌋₊
  let M₄ : ℕ := ⌊Y4⌋₊
  let P₃ : Finset ℕ := (Finset.Icc 1 M₃).filter Nat.Prime
  let P₄ : Finset ℕ := (Finset.Icc 1 M₄).filter Nat.Prime
  let Bad₃ : Finset ℕ := P₃.filter (fun l => ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ 3)
  let Bad₄ : Finset ℕ := P₄.filter (fun l => ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ 4)
  have hY3_lb : (P0 : ℝ) + 2 ≤ Y3 := by
    have hVpow : 1 ≤ V ^ ((16 : ℝ) / 3) := Real.one_le_rpow hV1 (by norm_num)
    calc (P0 : ℝ) + 2 ≤ L ^ (6 : ℝ) := hL6P0
      _ = L ^ (6 : ℝ) * 1 * 1 := by ring
      _ ≤ L ^ (6 : ℝ) * V ^ ((16 : ℝ) / 3) * w := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hVpow (by positivity)) hw1 zero_le_one (by positivity)
  have hY4_lb : (P0 : ℝ) + 2 ≤ Y4 := by
    have hLpow : L ^ (6 : ℝ) ≤ L ^ ((17 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hVpow : 1 ≤ V ^ (8 : ℝ) := Real.one_le_rpow hV1 (by norm_num)
    calc (P0 : ℝ) + 2 ≤ L ^ (6 : ℝ) := hL6P0
      _ ≤ L ^ ((17 : ℝ) / 2) := hLpow
      _ = L ^ ((17 : ℝ) / 2) * 1 * 1 := by ring
      _ ≤ L ^ ((17 : ℝ) / 2) * V ^ (8 : ℝ) * w := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hVpow (by positivity)) hw1 zero_le_one (by positivity)
  have hM3_P0 : P0 ≤ M₃ := Nat.le_floor (by linarith)
  have hM4_P0 : P0 ≤ M₄ := Nat.le_floor (by linarith)
  have hM3_3 : 3 ≤ M₃ := hP0_3.trans hM3_P0
  have hM4_3 : 3 ≤ M₄ := hP0_3.trans hM4_P0
  have hM3_1 : 1 ≤ M₃ := by omega
  have hM4_1 : 1 ≤ M₄ := by omega
  have hM3_pos : 0 < (M₃ : ℝ) := by exact_mod_cast hM3_1
  have hM4_pos : 0 < (M₄ : ℝ) := by exact_mod_cast hM4_1
  have hM3_le_Y3 : (M₃ : ℝ) ≤ Y3 := Nat.floor_le (by positivity)
  have hM4_le_Y4 : (M₄ : ℝ) ≤ Y4 := Nat.floor_le (by positivity)
  have hY3_le_2M3 : Y3 / 2 ≤ (M₃ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (M₃ : ℝ) := by exact_mod_cast hM3_1
    have h2 : Y3 < (M₃ : ℝ) + 1 := Nat.lt_floor_add_one Y3
    linarith
  have hY4_le_2M4 : Y4 / 2 ≤ (M₄ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (M₄ : ℝ) := by exact_mod_cast hM4_1
    have h2 : Y4 < (M₄ : ℝ) + 1 := Nat.lt_floor_add_one Y4
    linarith
  have hY3_ub : Y3 ≤ L ^ (13 : ℝ) := by
    have hVpow : V ^ ((16 : ℝ) / 3) ≤ L ^ ((16 : ℝ) / 3) :=
      Real.rpow_le_rpow hV_pos.le hVL (by norm_num)
    calc Y3 = L ^ (6 : ℝ) * V ^ ((16 : ℝ) / 3) * w := rfl
      _ ≤ L ^ (6 : ℝ) * L ^ ((16 : ℝ) / 3) * L := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hVpow (by positivity)) hwL hw_pos.le (by positivity)
      _ = L ^ ((37 : ℝ) / 3) := by
          conv_lhs => arg 2; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
          congr 1; norm_num
      _ ≤ L ^ (13 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hY4_ub : Y4 ≤ L ^ (18 : ℝ) := by
    have hVpow : V ^ (8 : ℝ) ≤ L ^ (8 : ℝ) :=
      Real.rpow_le_rpow hV_pos.le hVL (by norm_num)
    calc Y4 = L ^ ((17 : ℝ) / 2) * V ^ (8 : ℝ) * w := rfl
      _ ≤ L ^ ((17 : ℝ) / 2) * L ^ (8 : ℝ) * L := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hVpow (by positivity)) hwL hw_pos.le (by positivity)
      _ = L ^ ((35 : ℝ) / 2) := by
          conv_lhs => arg 2; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
          congr 1; norm_num
      _ ≤ L ^ (18 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hM3_ub : (M₃ : ℝ) ≤ L ^ (13 : ℝ) := hM3_le_Y3.trans hY3_ub
  have hM4_ub : (M₄ : ℝ) ≤ L ^ (18 : ℝ) := hM4_le_Y4.trans hY4_ub
  have hlogM3 : Real.log (M₃ : ℝ) ≤ 13 * V := by
    calc Real.log (M₃ : ℝ) ≤ Real.log (L ^ (13 : ℝ)) := Real.log_le_log hM3_pos hM3_ub
      _ = 13 * V := Real.log_rpow hL_pos 13
  have hlogM4 : Real.log (M₄ : ℝ) ≤ 18 * V := by
    calc Real.log (M₄ : ℝ) ≤ Real.log (L ^ (18 : ℝ)) := Real.log_le_log hM4_pos hM4_ub
      _ = 18 * V := Real.log_rpow hL_pos 18
  have hP3_lb : (c0 / 13) * (M₃ : ℝ) / V ≤ (P₃.card : ℝ) := by
    have hlog_pos : 0 < Real.log (M₃ : ℝ) := p4_log_ge_one hM3_3 |> lt_of_lt_of_le zero_lt_one
    have h1 := hprime_lb M₃ hM3_P0
    calc (c0 / 13) * (M₃ : ℝ) / V
        = c0 * (M₃ : ℝ) / (13 * V) := by ring
      _ ≤ c0 * (M₃ : ℝ) / Real.log (M₃ : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlog_pos hlogM3
      _ ≤ (P₃.card : ℝ) := h1
  have hP4_lb : (c0 / 18) * (M₄ : ℝ) / V ≤ (P₄.card : ℝ) := by
    have hlog_pos : 0 < Real.log (M₄ : ℝ) := p4_log_ge_one hM4_3 |> lt_of_lt_of_le zero_lt_one
    have h1 := hprime_lb M₄ hM4_P0
    calc (c0 / 18) * (M₄ : ℝ) / V
        = c0 * (M₄ : ℝ) / (18 * V) := by ring
      _ ≤ c0 * (M₄ : ℝ) / Real.log (M₄ : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlog_pos hlogM4
      _ ≤ (P₄.card : ℝ) := h1
  have hH3_ub : ((M₃ ^ 3 : ℕ) : ℝ) ≤ L ^ (72 : ℝ) := by
    calc ((M₃ ^ 3 : ℕ) : ℝ) = (M₃ : ℝ) ^ (3 : ℕ) := Nat.cast_pow M₃ 3
      _ ≤ (L ^ (13 : ℝ)) ^ (3 : ℕ) := pow_le_pow_left₀ hM3_pos.le hM3_ub 3
      _ = L ^ (39 : ℝ) := by rw [← Real.rpow_mul_natCast hL_pos.le]; norm_num
      _ ≤ L ^ (72 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hH4_ub : ((M₄ ^ 4 : ℕ) : ℝ) ≤ L ^ (72 : ℝ) := by
    calc ((M₄ ^ 4 : ℕ) : ℝ) = (M₄ : ℝ) ^ (4 : ℕ) := Nat.cast_pow M₄ 4
      _ ≤ (L ^ (18 : ℝ)) ^ (4 : ℕ) := pow_le_pow_left₀ hM4_pos.le hM4_ub 4
      _ = L ^ (72 : ℝ) := by rw [← Real.rpow_mul_natCast hL_pos.le]; norm_num
  have h2000_3 : 2000 * 2 * (M₃ ^ 3) ≤ N := by
    have hr : (4000 : ℝ) * ((M₃ ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast (show (2000 * 2 * (M₃ ^ 3) : ℕ) ≤ N by exact_mod_cast hr)
  have h2000_4 : 2000 * 2 * (M₄ ^ 4) ≤ N := by
    have hr : (4000 : ℝ) * ((M₄ ^ 4 : ℕ) : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast (show (2000 * 2 * (M₄ ^ 4) : ℕ) ≤ N by exact_mod_cast hr)
  have hsqrt_3 : (2 : ℝ) * Real.sqrt ((M₃ ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) / L ^ 4 := by
    have hge1 : (1 : ℝ) ≤ ((M₃ ^ 3 : ℕ) : ℝ) := by exact_mod_cast one_le_pow₀ hM3_1
    have hs : Real.sqrt ((M₃ ^ 3 : ℕ) : ℝ) ≤ L ^ (72 : ℝ) :=
      (Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hge1 (by decide)⟩).trans hH3_ub
    have hm := mul_le_mul_of_nonneg_right hs (pow_nonneg hL_pos.le 4)
    have h76 : L ^ (72 : ℝ) * L ^ 4 = L ^ (76 : ℝ) := by
      rw [← Real.rpow_natCast L 4, ← Real.rpow_add hL_pos]; norm_num
    rw [h76] at hm
    rw [le_div_iff₀ (pow_pos hL_pos 4)]
    linarith
  have hsqrt_4 : (2 : ℝ) * Real.sqrt ((M₄ ^ 4 : ℕ) : ℝ) ≤ (N : ℝ) / L ^ 4 := by
    have hge1 : (1 : ℝ) ≤ ((M₄ ^ 4 : ℕ) : ℝ) := by exact_mod_cast one_le_pow₀ hM4_1
    have hs : Real.sqrt ((M₄ ^ 4 : ℕ) : ℝ) ≤ L ^ (72 : ℝ) :=
      (Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hge1 (by decide)⟩).trans hH4_ub
    have hm := mul_le_mul_of_nonneg_right hs (pow_nonneg hL_pos.le 4)
    have h76 : L ^ (72 : ℝ) * L ^ 4 = L ^ (76 : ℝ) := by
      rw [← Real.rpow_natCast L 4, ← Real.rpow_add hL_pos]; norm_num
    rw [h76] at hm
    rw [le_div_iff₀ (pow_pos hL_pos 4)]
    linarith
  constructor
  · change (Bad₃.card : ℝ) ≤ C * w ^ (-(3 : ℝ) / 16) * (P₃.card : ℝ)
    let D3 := Bad₃.image (fun l => -((l ^ 3 : ℕ) : ℤ))
    have hBad3_sub : Bad₃ ⊆ primeSet M₃ := Finset.filter_subset _ _
    have he3 := hE4 N N 2 (M₃ ^ 3) hNX4 (by omega) le_rfl hEven le_rfl (by decide)
      (one_le_pow₀ hM3_1) h2000_3 hsqrt_3 D3
      (p4_bad_shift_box Bad₃ hBad3_sub) p4_bad_shift_miss
    have hmom3 := (hmom M₃ hM3_1 Bad₃ hBad3_sub).2.2.1
    rw [p4_shift_card Bad₃ (by decide),
      show (2 : ℝ) * (4 : ℝ) + 1 = ((9 : ℕ) : ℝ) by norm_num,
      show (2 : ℝ) * (4 : ℝ) = ((8 : ℕ) : ℝ) by norm_num] at he3
    simp only [Real.rpow_natCast] at he3
    have hsqrtM3 : Real.sqrt ((M₃ ^ 3 : ℕ) : ℝ) = (M₃ : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, Nat.cast_pow, ← Real.rpow_natCast_mul hM3_pos.le]
      norm_num
    have hstep1 : (Bad₃.card : ℝ) ^ 8 ≤
        B4 * K3 * L ^ 9 * (M₃ : ℝ) ^ ((3 : ℝ) / 2) * (M₃ : ℝ) ^ 5 := by
      calc (Bad₃.card : ℝ) ^ 8
          ≤ B4 * L ^ 9 * Real.sqrt ((M₃ ^ 3 : ℕ) : ℝ) * (K3 * (M₃ : ℝ) ^ 5) :=
            he3.trans (mul_le_mul_of_nonneg_left hmom3 (by positivity))
        _ = B4 * K3 * L ^ 9 * (M₃ : ℝ) ^ ((3 : ℝ) / 2) * (M₃ : ℝ) ^ 5 := by
            rw [hsqrtM3]; ring
    exact p4_close_k3 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hM3_pos hc0 hK3 hB4 hC_pos
      hL_pos hV_pos hw_pos hC8 hY3_le_2M3 hP3_lb hstep1
  · change (Bad₄.card : ℝ) ≤ C * w ^ (-(1 : ℝ) / 8) * (P₄.card : ℝ)
    let D4 := Bad₄.image (fun l => -((l ^ 4 : ℕ) : ℤ))
    have hBad4_sub : Bad₄ ⊆ primeSet M₄ := Finset.filter_subset _ _
    have he4 := hE8 N N 2 (M₄ ^ 4) hNX8 (by omega) le_rfl hEven le_rfl (by decide)
      (one_le_pow₀ hM4_1) h2000_4 hsqrt_4 D4
      (p4_bad_shift_box Bad₄ hBad4_sub) p4_bad_shift_miss
    have hmom4 := (hmom M₄ hM4_1 Bad₄ hBad4_sub).2.2.2
    rw [p4_shift_card Bad₄ (by decide),
      show (2 : ℝ) * (8 : ℝ) + 1 = ((17 : ℕ) : ℝ) by norm_num,
      show (2 : ℝ) * (8 : ℝ) = ((16 : ℕ) : ℝ) by norm_num] at he4
    simp only [Real.rpow_natCast] at he4
    have hsqrtM4 : Real.sqrt ((M₄ ^ 4 : ℕ) : ℝ) = (M₄ : ℝ) ^ 2 := by
      rw [show ((M₄ ^ 4 : ℕ) : ℝ) = ((M₄ : ℝ) ^ 2) ^ 2 by push_cast; ring,
        Real.sqrt_sq (by positivity)]
    have hstep1 : (Bad₄.card : ℝ) ^ 16 ≤ B8 * K4 * L ^ 17 * (M₄ : ℝ) ^ 14 := by
      calc (Bad₄.card : ℝ) ^ 16
          ≤ B8 * L ^ 17 * Real.sqrt ((M₄ ^ 4 : ℕ) : ℝ) * (K4 * (M₄ : ℝ) ^ 12) :=
            he4.trans (mul_le_mul_of_nonneg_left hmom4 (by positivity))
        _ = B8 * K4 * L ^ 17 * (M₄ : ℝ) ^ 14 := by rw [hsqrtM4]; ring
    exact p4_close_k4 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hM4_pos hc0 hK4 hB8 hC_pos
      hL_pos hV_pos hw_pos hC16 hY4_le_2M4 hP4_lb hstep1

end Track4

end SingleNK3K4Proof

theorem Conjectures.Goldbach.SingleNPrimeK3K4LoglogGrh : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∃ C : ℝ, 0 < C ∧ ∀ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop → (∀ᶠ N : ℕ in Filter.atTop, 1 ≤ ω N ∧ ω N ≤ Real.log (N : ℝ)) → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (let M₃ : ℕ := ⌊(Real.log (N : ℝ)) ^ (6 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ ((16 : ℝ) / 3) * ω N⌋₊; let P₃ := (Finset.Icc 1 M₃).filter Nat.Prime; let Bad₃ := P₃.filter (fun l => ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ 3); (Bad₃.card : ℝ) ≤ C * (ω N) ^ (-(3 : ℝ) / 16) * (P₃.card : ℝ)) ∧ (let M₄ : ℕ := ⌊(Real.log (N : ℝ)) ^ ((17 : ℝ) / 2) * (Real.log (Real.log (N : ℝ))) ^ (8 : ℝ) * ω N⌋₊; let P₄ := (Finset.Icc 1 M₄).filter Nat.Prime; let Bad₄ := P₄.filter (fun l => ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ 4); (Bad₄.card : ℝ) ≤ C * (ω N) ^ (-(1 : ℝ) / 8) * (P₄.card : ℝ))) := by
  have h12 : SingleNK3K4Proof.HypT12 := {
    lemma_1a_mertens := SingleNK3K4Proof.lemma_1a_mertens
    lemma_1b_tau_mul := SingleNK3K4Proof.lemma_1b_tau_mul
    lemma_1b_tau_submul := SingleNK3K4Proof.lemma_1b_tau_submul
    lemma_1b_tau_prime_pow := SingleNK3K4Proof.lemma_1b_tau_prime_pow
    lemma_1b_tau_pos := SingleNK3K4Proof.lemma_1b_tau_pos
    lemma_1b_tau_rpow := SingleNK3K4Proof.lemma_1b_tau_rpow
    lemma_1c_poly_le_exp := SingleNK3K4Proof.lemma_1c_poly_le_exp
    lemma_3_selberg_ap := SingleNK3K4Proof.lemma_3_selberg_ap
    lemma_4_rho_one := SingleNK3K4Proof.lemma_4_rho_one
    lemma_4_rho_nonneg := SingleNK3K4Proof.lemma_4_rho_nonneg
    lemma_4_rho_mul := SingleNK3K4Proof.lemma_4_rho_mul
    lemma_4_rho_units_prime := SingleNK3K4Proof.lemma_4_rho_units_prime
    lemma_5_rho_prime_pow := SingleNK3K4Proof.lemma_5_rho_prime_pow
    lemma_6_divisor_trunc := SingleNK3K4Proof.lemma_6_divisor_trunc
  }
  have h13 : SingleNK3K4Proof.HypT13 := {
    lemma_2_prime_lower := SingleNK3K4Proof.lemma_2_prime_lower
    lemma_3_selberg_ap := SingleNK3K4Proof.lemma_3_selberg_ap
    lemma_9_prime_div_mean := SingleNK3K4Proof.lemma_9_prime_div_mean h12
  }
  exact SingleNK3K4Proof.lemma_14_assembly h13
