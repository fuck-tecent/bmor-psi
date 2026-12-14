import Mathlib

/-!
# Smooth Numbers, Canonical Factorization, and Divisor Bounds

Foundational combinatorics for Wooley (1992) smooth Weyl sums:
- `smoothSet P R`: `R`-smooth positive integers up to `P`.
- `smoothDivisor M n`: minimal divisor of `n` exceeding `M`, yielding a canonical
  disjoint partition of `smoothSet P R \ smoothSet M R` by `d ∈ (M, M * R]`.
- Classical divisor bound `τ(n) ≤ C * n^ε` and prime-factor count bound `B^{ω(n)} ≤ C * n^ε`.
-/

open Finset

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound

/-- Helper: real power distributes over a finite product of nonnegative reals. -/
theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Real.mul_rpow hfa (Finset.prod_nonneg hfs), ih hfs]

/-- The finite set of `R`-smooth integers in `[1, P]`. -/
def smoothSet (P R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 P).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ R)

theorem mem_smoothSet {P R n : ℕ} :
    n ∈ smoothSet P R ↔ 1 ≤ n ∧ n ≤ P ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ R := by
  simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun p hp hd => h3 p ⟨hp, hd, by omega⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun p ⟨hp, hd, _⟩ => h3 p hp hd⟩

theorem smoothSet_mono_left {P₁ P₂ R : ℕ} (h : P₁ ≤ P₂) :
    smoothSet P₁ R ⊆ smoothSet P₂ R := by
  intro n hn
  rw [mem_smoothSet] at hn ⊢
  exact ⟨hn.1, hn.2.1.trans h, hn.2.2⟩

theorem smoothSet_mono_right {P R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    smoothSet P R₁ ⊆ smoothSet P R₂ := by
  intro n hn
  rw [mem_smoothSet] at hn ⊢
  exact ⟨hn.1, hn.2.1, fun p hp hd => (hn.2.2 p hp hd).trans h⟩

theorem one_mem_smoothSet {P R : ℕ} (hP : 1 ≤ P) : 1 ∈ smoothSet P R := by
  rw [mem_smoothSet]
  refine ⟨le_rfl, hP, fun p hp hd => ?_⟩
  exact absurd (Nat.dvd_one.mp hd) hp.ne_one

theorem mul_mem_smoothSet {P₁ P₂ P R a b : ℕ}
    (ha : a ∈ smoothSet P₁ R) (hb : b ∈ smoothSet P₂ R) (hab : a * b ≤ P) :
    a * b ∈ smoothSet P R := by
  rw [mem_smoothSet] at ha hb ⊢
  refine ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)), hab, fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with hda | hdb
  · exact ha.2.2 p hp hda
  · exact hb.2.2 p hp hdb

theorem dvd_mem_smoothSet {P R n d : ℕ} (hn : n ∈ smoothSet P R) (hd : d ∣ n) (hd1 : 1 ≤ d) :
    d ∈ smoothSet P R := by
  rw [mem_smoothSet] at hn ⊢
  refine ⟨hd1, (Nat.le_of_dvd (by omega) hd).trans hn.2.1, fun p hp hpd => ?_⟩
  exact hn.2.2 p hp (hpd.trans hd)

/-- Minimal divisor of `n` strictly greater than `M` (returns `0` if none exists). -/
def smoothDivisor (M n : ℕ) : ℕ :=
  let S := n.divisors.filter (fun d => M < d)
  if h : S.Nonempty then S.min' h else 0

theorem smoothDivisor_spec {M n : ℕ} (hn : 0 < n) (hMn : M < n) :
    smoothDivisor M n ∣ n ∧ M < smoothDivisor M n ∧
      ∀ d : ℕ, d ∣ n → d < smoothDivisor M n → d ≤ M := by
  let S := n.divisors.filter (fun d => M < d)
  have hne : S.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩, hMn⟩⟩
  have hdef : smoothDivisor M n = S.min' hne := by simp [smoothDivisor, S, hne]
  rw [hdef]
  have hmem := Finset.min'_mem S hne
  rw [Finset.mem_filter, Nat.mem_divisors] at hmem
  refine ⟨hmem.1.1, hmem.2, fun d hd hlt => ?_⟩
  by_contra hgt
  have hgt' : M < d := Nat.lt_of_not_ge hgt
  have hdS : d ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩, hgt'⟩
  exact not_le_of_gt hlt (Finset.min'_le S d hdS)

theorem smoothDivisor_le_mul {P R M n : ℕ} (hn : n ∈ smoothSet P R)
    (hM : 1 ≤ M) (hMn : M < n) :
    smoothDivisor M n ≤ M * R := by
  rw [mem_smoothSet] at hn
  obtain ⟨hdvd, hlt, hmin⟩ := smoothDivisor_spec (by omega : 0 < n) hMn
  set d := smoothDivisor M n
  have hd1 : 1 < d := lt_of_le_of_lt hM hlt
  have hp_prime : d.minFac.Prime := Nat.minFac_prime hd1.ne'
  have hp_dvd_d : d.minFac ∣ d := Nat.minFac_dvd d
  have hp_le_R : d.minFac ≤ R := hn.2.2 d.minFac hp_prime (hp_dvd_d.trans hdvd)
  have hq_dvd_d : d / d.minFac ∣ d := Nat.div_dvd_of_dvd hp_dvd_d
  have hq_lt_d : d / d.minFac < d := Nat.div_lt_self (by omega) hp_prime.one_lt
  have hq_le_M : d / d.minFac ≤ M := hmin (d / d.minFac) (hq_dvd_d.trans hdvd) hq_lt_d
  calc
    d = d / d.minFac * d.minFac := (Nat.div_mul_cancel hp_dvd_d).symm
    _ ≤ M * R := Nat.mul_le_mul hq_le_M hp_le_R

theorem smoothDivisor_mem_smoothSet {P R M n : ℕ} (hn : n ∈ smoothSet P R)
    (hM : 1 ≤ M) (hMn : M < n) :
    smoothDivisor M n ∈ smoothSet (M * R) R := by
  have hn' := mem_smoothSet.mp hn
  obtain ⟨hdvd, hlt, _⟩ := smoothDivisor_spec (by omega : 0 < n) hMn
  rw [mem_smoothSet]
  refine ⟨by omega, smoothDivisor_le_mul hn hM hMn, fun p hp hpd => hn'.2.2 p hp (hpd.trans hdvd)⟩

theorem div_smoothDivisor_mem_smoothSet {P R M n : ℕ} (hn : n ∈ smoothSet P R)
    (hM : 1 ≤ M) (hMn : M < n) :
    n / smoothDivisor M n ∈ smoothSet (P / smoothDivisor M n) R := by
  have hn' := mem_smoothSet.mp hn
  obtain ⟨hdvd, hlt, _⟩ := smoothDivisor_spec (by omega : 0 < n) hMn
  have hd_pos : 0 < smoothDivisor M n := by omega
  have hq_pos : 1 ≤ n / smoothDivisor M n :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
  have hq_dvd : n / smoothDivisor M n ∣ n := Nat.div_dvd_of_dvd hdvd
  rw [mem_smoothSet]
  exact ⟨hq_pos, Nat.div_le_div_right hn'.2.1, fun p hp hpq => hn'.2.2 p hp (hpq.trans hq_dvd)⟩

/-- The fiber of quotients `n / d` for `n ∈ smoothSet P R` with `M < n` and `smoothDivisor M n = d`. -/
def smoothFiber (P M R d : ℕ) : Finset ℕ :=
  ((smoothSet P R).filter (fun n => M < n ∧ smoothDivisor M n = d)).image (fun n => n / d)

theorem smoothFiber_subset {P M R d : ℕ} (hM : 1 ≤ M) :
    smoothFiber P M R d ⊆ smoothSet (P / d) R := by
  intro u hu
  rw [smoothFiber, Finset.mem_image] at hu
  obtain ⟨n, hn, rfl⟩ := hu
  rw [Finset.mem_filter] at hn
  rw [← hn.2.2]
  exact div_smoothDivisor_mem_smoothSet hn.1 hM hn.2.1

/-- Canonical partition of a sum over `smoothSet P R` into `n ≤ M` and fibers over `d ∈ (M, M * R]`. -/
theorem sum_smoothSet_partition {α : Type*} [AddCommMonoid α] (P M R : ℕ) (hM : 1 ≤ M) (F : ℕ → α) :
    ∑ n ∈ smoothSet P R, F n =
      (∑ n ∈ smoothSet (min P M) R, F n) +
      ∑ d ∈ (smoothSet (M * R) R).filter (fun d => M < d),
        ∑ u ∈ smoothFiber P M R d, F (d * u) := by
  have hsplit : smoothSet P R =
      (smoothSet P R).filter (fun n => n ≤ M) ∪ (smoothSet P R).filter (fun n => M < n) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hn
      rcases le_or_gt n M with h | h
      · exact Or.inl ⟨hn, h⟩
      · exact Or.inr ⟨hn, h⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hdisj : Disjoint ((smoothSet P R).filter (fun n => n ≤ M))
      ((smoothSet P R).filter (fun n => M < n)) := by
    rw [Finset.disjoint_filter]
    intro n _ h1 h2
    omega
  have hle_eq : (smoothSet P R).filter (fun n => n ≤ M) = smoothSet (min P M) R := by
    ext n
    simp only [Finset.mem_filter, mem_smoothSet, le_min_iff]
    tauto
  rw [hsplit, Finset.sum_union hdisj, hle_eq]
  congr 1
  let D := (smoothSet (M * R) R).filter (fun d => M < d)
  rw [← Finset.sum_fiberwise_of_maps_to (g := smoothDivisor M) (t := D)]
  · apply Finset.sum_congr rfl
    intro d _
    have hfib : ((smoothSet P R).filter (fun n => M < n)).filter (fun n => smoothDivisor M n = d) =
        (smoothSet P R).filter (fun n => M < n ∧ smoothDivisor M n = d) := by
      ext n
      simp [and_assoc]
    rw [hfib, smoothFiber, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_filter] at hn
      have hn' := mem_smoothSet.mp hn.1
      have hdvd := (smoothDivisor_spec (by omega : 0 < n) hn.2.1).1
      rw [hn.2.2] at hdvd
      rw [Nat.mul_div_cancel' hdvd]
    · intro a ha b hb hab
      have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      have hda := (smoothDivisor_spec (by have := (mem_smoothSet.mp ha'.1).1; omega) ha'.2.1).1
      have hdb := (smoothDivisor_spec (by have := (mem_smoothSet.mp hb'.1).1; omega) hb'.2.1).1
      rw [ha'.2.2] at hda
      rw [hb'.2.2] at hdb
      dsimp only at hab
      calc
        a = d * (a / d) := (Nat.mul_div_cancel' hda).symm
        _ = d * (b / d) := by rw [hab]
        _ = b := Nat.mul_div_cancel' hdb
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨smoothDivisor_mem_smoothSet hn.1 hM hn.2,
      (smoothDivisor_spec (by have := (mem_smoothSet.mp hn.1).1; omega) hn.2).2.1⟩

/-- Elementary bound: for any `B ≥ 1` and `ε > 0`, `B^{ω(n)} ≤ C * n^ε` for all `n ≥ 1`. -/
theorem pow_card_primeFactors_le_rpow {B : ℕ} (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((B : ℝ) ^ n.primeFactors.card) ≤ C * (n : ℝ) ^ ε := by
  let P0 : ℕ := ⌈((B : ℝ) ^ (1 / ε))⌉₊ + 1
  refine ⟨((B : ℝ) ^ P0), pow_pos (by exact_mod_cast (by omega : 0 < B)) P0, fun n hn => ?_⟩
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  let S_small := n.primeFactors.filter (fun p => p < P0)
  let S_big := n.primeFactors.filter (fun p => P0 ≤ p)
  have hcard : n.primeFactors.card = S_small.card + S_big.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [S_small, S_big, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases lt_or_ge p P0 with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · rw [Finset.disjoint_filter]
      intro p _ h1 h2
      omega
  have hsmall_le : S_small.card ≤ P0 := by
    calc
      S_small.card ≤ (Finset.range P0).card := Finset.card_le_card (fun p hp => by
        rw [Finset.mem_filter] at hp
        exact Finset.mem_range.mpr hp.2)
      _ = P0 := Finset.card_range P0
  have hprod_dvd : ∏ p ∈ S_big, p ∣ n := by
    have hsub : S_big ⊆ n.primeFactors := Finset.filter_subset _ _
    have hprod_pf : ∏ p ∈ n.primeFactors, p ∣ n := Nat.prod_primeFactors_dvd n
    exact (Finset.prod_dvd_prod_of_subset S_big n.primeFactors id hsub).trans hprod_pf
  have hprod_le_n : (∏ p ∈ S_big, (p : ℝ)) ≤ (n : ℝ) := by
    have hnat : ∏ p ∈ S_big, p ≤ n := Nat.le_of_dvd (by omega : 0 < n) hprod_dvd
    have hcast : ((∏ p ∈ S_big, p : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnat
    simpa [Nat.cast_prod] using hcast
  have hbig_bound : (B : ℝ) ^ S_big.card ≤ (∏ p ∈ S_big, (p : ℝ)) ^ ε := by
    rw [finset_prod_rpow S_big _ ε (fun p _ => Nat.cast_nonneg p)]
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => hB_pos.le)
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp_ge : (B : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
      have hceil : (B : ℝ) ^ (1 / ε) ≤ (⌈(B : ℝ) ^ (1 / ε)⌉₊ : ℝ) := Nat.le_ceil _
      have hP0_le : (⌈(B : ℝ) ^ (1 / ε)⌉₊ : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (by omega : ⌈(B : ℝ) ^ (1 / ε)⌉₊ ≤ p)
      exact hceil.trans hP0_le
    calc
      (B : ℝ) = ((B : ℝ) ^ (1 / ε)) ^ ε := by
        rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hp_ge hε.le
  have hprod_nonneg : (0 : ℝ) ≤ ∏ p ∈ S_big, (p : ℝ) :=
    Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  have hrpow_le : (∏ p ∈ S_big, (p : ℝ)) ^ ε ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow hprod_nonneg hprod_le_n hε.le
  rw [hcard, pow_add]
  exact mul_le_mul (pow_le_pow_right₀ hB1 hsmall_le) (hbig_bound.trans hrpow_le)
    (pow_nonneg hB_pos.le _) (pow_nonneg hB_pos.le _)

/-- Classical divisor bound: `τ(n) ≤ C * n^ε` for all `n ≥ 1`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let P0 : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ + 1
  let M : ℝ := 4 / ε + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hε]
  have hprime_small : ∀ (p a : ℕ), p.Prime →
      ((a + 1 : ℕ) : ℝ) ≤ M * ((p : ℝ) ^ a) ^ ε := by
    intro p a hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hae : (0 : ℝ) ≤ (a : ℝ) * ε := mul_nonneg ha hε.le
    have hexp : 1 + (a : ℝ) * (ε / 2) ≤ (2 : ℝ) ^ ((a : ℝ) * ε) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := Real.add_one_le_exp (Real.log 2 * ((a : ℝ) * ε))
      nlinarith
    have hp_rpow : (2 : ℝ) ^ ((a : ℝ) * ε) ≤ ((p : ℝ) ^ a) ^ ε := by
      rw [← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
    have hlin : ((a + 1 : ℕ) : ℝ) ≤ M * (1 + (a : ℝ) * (ε / 2)) := by
      dsimp [M]
      push_cast
      have hcancel : (4 / ε) * ((a : ℝ) * (ε / 2)) = 2 * (a : ℝ) := by field_simp [hε.ne']; ring
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hε]
    exact hlin.trans (mul_le_mul_of_nonneg_left (hexp.trans hp_rpow) hM_pos.le)
  have hprime_big : ∀ (p a : ℕ), p.Prime → P0 ≤ p →
      ((a + 1 : ℕ) : ℝ) ≤ ((p : ℝ) ^ a) ^ ε := by
    intro p a _ hp0
    have hp_ge : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
      have hceil : (2 : ℝ) ^ (1 / ε) ≤ (⌈(2 : ℝ) ^ (1 / ε)⌉₊ : ℝ) := Nat.le_ceil _
      have hle : (⌈(2 : ℝ) ^ (1 / ε)⌉₊ : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (by omega : ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p)
      exact hceil.trans hle
    have h2_le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc
        (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hp_ge hε.le
    calc
      ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
        induction a with
        | zero => norm_num
        | succ m ih =>
          push_cast at ih ⊢
          rw [pow_succ]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ (by norm_num) h2_le a
      _ = ((p : ℝ) ^ a) ^ ε := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ ε) a, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm ε (a : ℝ), Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  refine ⟨M ^ P0, pow_pos hM_pos P0, fun n hn => ?_⟩
  have hdiv_prod : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors (by omega : n ≠ 0)
  have hn_prod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    have h : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
    have hcast : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast h
    simpa [Nat.cast_prod] using hcast.symm
  rw [hdiv_prod, hn_prod, finset_prod_rpow n.primeFactors _ ε (fun p _ => by positivity)]
  let S_small := n.primeFactors.filter (fun p => p < P0)
  let S_big := n.primeFactors.filter (fun p => P0 ≤ p)
  have hdisj : Disjoint S_small S_big := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega
  have hunion : S_small ∪ S_big = n.primeFactors := by
    ext p
    simp only [S_small, S_big, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases lt_or_ge p P0 with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  rw [← hunion, Finset.prod_union hdisj, Finset.prod_union hdisj]
  have hsmall_card : S_small.card ≤ P0 := by
    calc
      S_small.card ≤ (Finset.range P0).card := Finset.card_le_card (fun p hp => by
        rw [Finset.mem_filter] at hp
        exact Finset.mem_range.mpr hp.2)
      _ = P0 := Finset.card_range P0
  have h1 : ∏ p ∈ S_small, ((n.factorization p + 1 : ℕ) : ℝ) ≤
      M ^ P0 * ∏ p ∈ S_small, ((p : ℝ) ^ n.factorization p) ^ ε := by
    calc
      ∏ p ∈ S_small, ((n.factorization p + 1 : ℕ) : ℝ)
          ≤ ∏ p ∈ S_small, (M * ((p : ℝ) ^ n.factorization p) ^ ε) := by
            apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
            intro p hp
            exact hprime_small p (n.factorization p) (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      _ = M ^ S_small.card * ∏ p ∈ S_small, ((p : ℝ) ^ n.factorization p) ^ ε := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ M ^ P0 * ∏ p ∈ S_small, ((p : ℝ) ^ n.factorization p) ^ ε := by
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hsmall_card)
              (Finset.prod_nonneg (fun _ _ => by positivity))
  have h2 : ∏ p ∈ S_big, ((n.factorization p + 1 : ℕ) : ℝ) ≤
      ∏ p ∈ S_big, ((p : ℝ) ^ n.factorization p) ^ ε := by
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro p hp
    rw [Finset.mem_filter] at hp
    exact hprime_big p (n.factorization p) (Nat.prime_of_mem_primeFactors hp.1) hp.2
  calc
    (∏ p ∈ S_small, ((n.factorization p + 1 : ℕ) : ℝ)) *
        (∏ p ∈ S_big, ((n.factorization p + 1 : ℕ) : ℝ))
        ≤ (M ^ P0 * ∏ p ∈ S_small, ((p : ℝ) ^ n.factorization p) ^ ε) *
            (∏ p ∈ S_big, ((p : ℝ) ^ n.factorization p) ^ ε) :=
          mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = M ^ P0 * ((∏ p ∈ S_small, ((p : ℝ) ^ n.factorization p) ^ ε) *
          (∏ p ∈ S_big, ((p : ℝ) ^ n.factorization p) ^ ε)) := by ring

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound
