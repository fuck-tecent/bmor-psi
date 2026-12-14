import Mathlib

/- SixSieveSelbergInput. Adapted from Migrated/lixiang90, SieveMethods/SelbergSieve.lean, through the first moment truncation bound. -/
section
noncomputable section

open Finset Filter Asymptotics BoundingSieve
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical

namespace AnalyticNumberTheory.SieveMethods

section SelbergBridge

def selbergPrimeFinset (z : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊z⌋₊

def selbergPrimeProd (z : ℝ) : ℕ :=
  primorial ⌊z⌋₊

theorem selbergPrimeProd_pos (z : ℝ) : 0 < selbergPrimeProd z :=
  primorial_pos _

theorem selbergPrimeProd_ne_zero (z : ℝ) : selbergPrimeProd z ≠ 0 :=
  (selbergPrimeProd_pos z).ne'

theorem selbergPrimeProd_squarefree (z : ℝ) : Squarefree (selbergPrimeProd z) :=
  squarefree_primorial _

theorem primeFactors_selbergPrimeProd (z : ℝ) :
    (selbergPrimeProd z).primeFactors = selbergPrimeFinset z := by
  rw [selbergPrimeProd, primeFactors_primorial, selbergPrimeFinset]

theorem mem_selbergPrimeFinset_iff {z : ℝ} {p : ℕ} :
    p ∈ selbergPrimeFinset z ↔ p.Prime ∧ (p : ℝ) ≤ z := by
  unfold selbergPrimeFinset
  rw [Nat.mem_primesLE]
  constructor
  · rintro ⟨hp_le, hp⟩
    refine ⟨hp, ?_⟩
    have hfl : (⌊z⌋₊ : ℝ) ≤ z := by
      by_cases hz : 0 ≤ z
      · exact Nat.floor_le hz
      · have h0 : ⌊z⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hz)
        exfalso
        exact hp.ne_zero (Nat.le_zero.mp (h0 ▸ hp_le))
    exact (by exact_mod_cast hp_le : (p : ℝ) ≤ (⌊z⌋₊ : ℝ)).trans hfl
  · rintro ⟨hp, hpz⟩
    exact ⟨Nat.le_floor hpz, hp⟩

theorem prime_dvd_selbergPrimeProd_iff {z : ℝ} {p : ℕ} (hp : p.Prime) :
    p ∣ selbergPrimeProd z ↔ (p : ℝ) ≤ z := by
  have hmem : p ∈ selbergPrimeFinset z ↔ (p : ℝ) ≤ z := by
    simp [mem_selbergPrimeFinset_iff, hp]
  rw [← hmem, ← primeFactors_selbergPrimeProd, Nat.mem_primeFactors]
  simp [hp, selbergPrimeProd_ne_zero z]

theorem coprime_selbergPrimeProd_of_prime_gt {z : ℝ} {p : ℕ} (hp : p.Prime) (hpz : z < (p : ℝ)) :
    Nat.Coprime (selbergPrimeProd z) p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have hle : (p : ℝ) ≤ z := (prime_dvd_selbergPrimeProd_iff hp).mp hdvd
  linarith

def selbergEulerProd (s : BoundingSieve) : ℝ :=
  ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)

theorem one_sub_nu_pos_of_mem_primeFactors (s : BoundingSieve) {p : ℕ}
    (hp : p ∈ s.prodPrimes.primeFactors) : 0 < 1 - s.nu p := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  exact sub_pos.mpr (s.nu_lt_one_of_prime p hp_prime hp_dvd)

theorem selbergEulerProd_pos (s : BoundingSieve) : 0 < selbergEulerProd s :=
  Finset.prod_pos fun _ hp => one_sub_nu_pos_of_mem_primeFactors s hp

theorem selbergEulerProd_le_one (s : BoundingSieve) : selbergEulerProd s ≤ 1 := by
  refine Finset.prod_le_one₀ (fun p hp => (one_sub_nu_pos_of_mem_primeFactors s hp).le)
    (fun p hp => ?_)
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  linarith [s.nu_pos_of_prime p hp_prime hp_dvd]

def selbergDensityOmega (ω : ArithmeticFunction ℝ) : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else ω d / (d : ℝ)
  map_zero' := by simp

@[simp]
theorem selbergDensityOmega_apply {ω : ArithmeticFunction ℝ} {d : ℕ} (hd : d ≠ 0) :
    selbergDensityOmega ω d = ω d / (d : ℝ) := by
  simp [selbergDensityOmega, hd]

theorem selbergDensityOmega_isMultiplicative {ω : ArithmeticFunction ℝ}
    (hω : ω.IsMultiplicative) : (selbergDensityOmega ω).IsMultiplicative := by
  constructor
  · simp [selbergDensityOmega, hω.1]
  · intro m n hcop
    by_cases hm0 : m = 0
    · subst hm0; simp [selbergDensityOmega]
    by_cases hn0 : n = 0
    · subst hn0; simp [selbergDensityOmega]
    have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
    simp only [selbergDensityOmega, ArithmeticFunction.coe_mk, hmn0, hm0, hn0, ↓reduceIte,
      Nat.cast_mul, hω.2 hcop]
    ring

def mkBoundingSieveOfOmega (A : Finset ℕ) (P : ℕ) (hP : Squarefree P) (X : ℝ)
    (ω : ArithmeticFunction ℝ) (hω_mult : ω.IsMultiplicative)
    (hω_pos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ω p)
    (hω_lt : ∀ p : ℕ, p.Prime → p ∣ P → ω p < (p : ℝ)) : BoundingSieve where
  support := A
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := X
  nu := selbergDensityOmega ω
  nu_mult := selbergDensityOmega_isMultiplicative hω_mult
  nu_pos_of_prime p hp hpP := by
    rw [selbergDensityOmega_apply hp.ne_zero]
    exact div_pos (hω_pos p hp hpP) (Nat.cast_pos.mpr hp.pos)
  nu_lt_one_of_prime p hp hpP := by
    rw [selbergDensityOmega_apply hp.ne_zero, div_lt_one (Nat.cast_pos.mpr hp.pos)]
    exact hω_lt p hp hpP

def mkSelbergSieveOfOmega (A : Finset ℕ) (P : ℕ) (hP : Squarefree P) (X : ℝ)
    (ω : ArithmeticFunction ℝ) (hω_mult : ω.IsMultiplicative)
    (hω_pos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ω p)
    (hω_lt : ∀ p : ℕ, p.Prime → p ∣ P → ω p < (p : ℝ))
    (y : ℝ) (hy : 1 ≤ y) : SelbergSieve :=
  { mkBoundingSieveOfOmega A P hP X ω hω_mult hω_pos hω_lt with
    level := y
    one_le_level := hy }

theorem siftedSum_eq_card_of_weights_one {s : BoundingSieve} (hw : ∀ n, s.weights n = 1) :
    s.siftedSum = ((s.support.filter (fun n => Nat.Coprime s.prodPrimes n)).card : ℝ) := by
  unfold BoundingSieve.siftedSum
  simp_rw [hw, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem multSum_eq_card_of_weights_one {s : BoundingSieve} (hw : ∀ n, s.weights n = 1) (d : ℕ) :
    s.multSum d = ((s.support.filter (fun n => d ∣ n)).card : ℝ) := by
  unfold BoundingSieve.multSum
  simp_rw [hw, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

end SelbergBridge

section OptimalSelbergSieve

private lemma sum_divisors_moebius_eq_ite {m : ℕ} (hm : m ≠ 0) :
    ∑ r ∈ m.divisors, (μ r : ℝ) = if m = 1 then 1 else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hzeta := congrArg (fun f : ArithmeticFunction ℤ => f m)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hzeta
  have hsum : ∑ x ∈ m.divisorsAntidiagonal,
      (μ x.1 : ℤ) * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ d ∈ m.divisors, (μ d : ℤ) := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx
      exact Nat.fst_mem_divisors_of_mem_antidiagonal hx
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := Nat.mem_divisorsAntidiagonal.mp hx₁
      have h2 := Nat.mem_divisorsAntidiagonal.mp hx₂
      have hx1_nz : x₁.1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h1
        exact hm h1.1.symm
      have hsnd : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx1_nz)
        (h1.1.trans (heq ▸ h2.1.symm))
      exact Prod.ext heq hsnd
    · intro d hd
      have hdm := Nat.dvd_of_mem_divisors hd
      exact ⟨(d, m / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hdm, hm⟩, rfl⟩
    · intro x hx
      have hx2_nz : x.2 ≠ 0 := by
        intro h0
        have h1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
        rw [h0, mul_zero] at h1
        exact hm h1.symm
      have hζ : (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 = 1 := by
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2_nz]
      rw [hζ, mul_one]
  rw [hsum] at hzeta
  have hcast := congrArg (fun k : ℤ => (k : ℝ)) hzeta
  push_cast at hcast
  exact hcast

def selbergG (s : BoundingSieve) (z : ℝ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z), s.selbergTerms d

def selbergGCoprime (s : BoundingSieve) (d : ℕ) (u : ℝ) : ℝ :=
  ∑ m ∈ s.prodPrimes.divisors.filter (fun m : ℕ => m.Coprime d ∧ (m : ℝ) ≤ u),
    s.selbergTerms m

theorem selbergTerms_nonneg_of_mem {s : BoundingSieve} {d : ℕ}
    (hd : d ∈ s.prodPrimes.divisors) : 0 ≤ s.selbergTerms d :=
  (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le

theorem selbergG_nonneg (s : BoundingSieve) (z : ℝ) : 0 ≤ selbergG s z :=
  Finset.sum_nonneg fun _ hd => selbergTerms_nonneg_of_mem (Finset.mem_filter.mp hd).1

theorem selbergGCoprime_nonneg (s : BoundingSieve) (d : ℕ) (u : ℝ) :
    0 ≤ selbergGCoprime s d u :=
  Finset.sum_nonneg fun _ hm => selbergTerms_nonneg_of_mem (Finset.mem_filter.mp hm).1

theorem selbergG_ge_one {s : BoundingSieve} {z : ℝ} (hz : 1 ≤ z) : 1 ≤ selbergG s z := by
  have h1_mem : 1 ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z) := by
    refine Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr s.prodPrimes_ne_zero, ?_⟩
    exact_mod_cast hz
  have h1_eq : s.selbergTerms 1 = 1 := s.selbergTerms_isMultiplicative.1
  calc
    (1 : ℝ) = s.selbergTerms 1 := h1_eq.symm
    _ ≤ selbergG s z := Finset.single_le_sum
        (fun d hd => selbergTerms_nonneg_of_mem (Finset.mem_filter.mp hd).1) h1_mem

theorem selbergG_pos {s : BoundingSieve} {z : ℝ} (hz : 1 ≤ z) : 0 < selbergG s z :=
  lt_of_lt_of_le zero_lt_one (selbergG_ge_one hz)

theorem selbergG_mono {s : BoundingSieve} {w z : ℝ} (hwz : w ≤ z) :
    selbergG s w ≤ selbergG s z := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d hd _ =>
    selbergTerms_nonneg_of_mem (Finset.mem_filter.mp hd).1)
  intro d hd
  have hd' := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hd'.1, hd'.2.trans hwz⟩

@[simp]
theorem selbergGCoprime_one (s : BoundingSieve) (u : ℝ) :
    selbergGCoprime s 1 u = selbergG s u := by
  unfold selbergGCoprime selbergG
  congr 1
  ext m
  simp

theorem sum_divisors_selbergTerms_eq_prod (s : BoundingSieve) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    ∑ r ∈ d.divisors, s.selbergTerms r = ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ := by
  have hd_nz : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd
  have hsum := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
  have hflt : s.prodPrimes.divisors.filter (· ∣ d) = d.divisors := by
    rw [Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd]
  rw [← Finset.sum_filter, hflt] at hsum
  rw [hsum, s.selbergTerms_apply d]
  have hnu : s.nu d ≠ 0 := s.nu_ne_zero hd
  field_simp [hnu]

def selbergOptW (s : BoundingSieve) (z : ℝ) (d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes ∧ (d : ℝ) ≤ z then
    ((μ d : ℝ) / (s.nu d * selbergG s z)) *
      ∑ k ∈ s.prodPrimes.divisors.filter (fun k : ℕ => d ∣ k ∧ (k : ℝ) ≤ z), s.selbergTerms k
  else 0

theorem selbergOptW_eq_zero_of_not {s : BoundingSieve} {z : ℝ} {d : ℕ}
    (h : ¬ (d ∣ s.prodPrimes ∧ (d : ℝ) ≤ z)) : selbergOptW s z d = 0 := by
  simp [selbergOptW, h]

theorem selbergOptW_eq_G_coprime {s : BoundingSieve} {z : ℝ} (hz : 1 ≤ z) {d : ℕ}
    (hd : d ∣ s.prodPrimes) (hdz : (d : ℝ) ≤ z) :
    selbergOptW s z d =
      (μ d : ℝ) * (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) *
        selbergGCoprime s d (z / d) / selbergG s z := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hsum_eq :
      ∑ k ∈ s.prodPrimes.divisors.filter (fun k : ℕ => d ∣ k ∧ (k : ℝ) ≤ z), s.selbergTerms k =
        s.selbergTerms d * selbergGCoprime s d (z / d) := by
    unfold selbergGCoprime
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_).symm
    · intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hmP : m ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hm'.1
      have hdm_dvd : d * m ∣ s.prodPrimes := hm'.2.1.symm.mul_dvd_of_dvd_of_dvd hd hmP
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdm_dvd, s.prodPrimes_ne_zero⟩,
        dvd_mul_right d m, ?_⟩
      push_cast
      rw [← le_div_iff₀' hdR_pos]
      exact hm'.2.2
    · intro m₁ _ m₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hd_pos heq
    · intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hkP : k ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hk'.1
      have hdk : d ∣ k := hk'.2.1
      let m := k / d
      have hdm : d * m = k := Nat.mul_div_cancel' hdk
      have hmP : m ∣ s.prodPrimes := (Nat.div_dvd_of_dvd hdk).trans hkP
      have hcop : d.Coprime m :=
        (Nat.squarefree_mul_iff.mp (hdm.symm ▸ s.squarefree_of_dvd_prodPrimes hkP)).1
      have hm_le : (m : ℝ) ≤ z / (d : ℝ) := by
        rw [le_div_iff₀' hdR_pos]
        have hcast : ((d * m : ℕ) : ℝ) = (d : ℝ) * (m : ℝ) := by push_cast; rfl
        rw [← hcast, hdm]
        exact hk'.2.2
      exact ⟨m, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hmP, s.prodPrimes_ne_zero⟩, hcop.symm, hm_le⟩, hdm⟩
    · intro m hm
      have hcop : d.Coprime m := (Finset.mem_filter.mp hm).2.1.symm
      exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
  have hcond : d ∣ s.prodPrimes ∧ (d : ℝ) ≤ z := ⟨hd, hdz⟩
  rw [selbergOptW, ite_eq_left_iff.mpr (fun h => (h hcond).elim), hsum_eq, s.selbergTerms_apply d]
  have hnu : s.nu d ≠ 0 := s.nu_ne_zero hd
  have hG : selbergG s z ≠ 0 := (selbergG_pos hz).ne'
  field_simp [hnu, hG]

theorem selbergOptW_one {s : BoundingSieve} {z : ℝ} (hz : 1 ≤ z) :
    selbergOptW s z 1 = 1 := by
  have h1_le : ((1 : ℕ) : ℝ) ≤ z := by exact_mod_cast hz
  rw [selbergOptW_eq_G_coprime hz (one_dvd _) h1_le]
  have hG : selbergG s z ≠ 0 := (selbergG_pos hz).ne'
  simp [div_self hG]

theorem selbergOptW_abs_le_one {s : BoundingSieve} {z : ℝ} (hz : 1 ≤ z) (d : ℕ) :
    |selbergOptW s z d| ≤ 1 := by
  by_cases hd : d ∣ s.prodPrimes ∧ (d : ℝ) ≤ z
  · rw [selbergOptW_eq_G_coprime hz hd.1 hd.2]
    have hd_nz : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd.1
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_nz
    have hμ_abs : |(μ d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hprod_nn : 0 ≤ ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ := by
      refine Finset.prod_nonneg fun p hp => inv_nonneg.mpr ?_
      exact (one_sub_nu_pos_of_mem_primeFactors s
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          (Nat.dvd_of_mem_primeFactors hp).trans hd.1, s.prodPrimes_ne_zero⟩)).le
    have hGc_nn : 0 ≤ selbergGCoprime s d (z / d) := selbergGCoprime_nonneg s d (z / d)
    have hG_pos : 0 < selbergG s z := selbergG_pos hz
    have hnum_le :
        (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) * selbergGCoprime s d (z / d) ≤ selbergG s z := by
      rw [← sum_divisors_selbergTerms_eq_prod s hd.1]
      unfold selbergGCoprime selbergG
      let T := s.prodPrimes.divisors.filter (fun m : ℕ => m.Coprime d ∧ (m : ℝ) ≤ z / d)
      rw [Finset.sum_mul_sum]
      rw [← Finset.sum_product']
      have himg_inj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((d.divisors ×ˢ T : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro ⟨r₁, m₁⟩ h₁ ⟨r₂, m₂⟩ h₂ heq
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors, T,
          Finset.mem_filter] at h₁ h₂
        have hr₁d : r₁ ∣ d := h₁.1.1
        have hr₂d : r₂ ∣ d := h₂.1.1
        have hm₁d : m₁.Coprime d := h₁.2.2.1
        have hm₂d : m₂.Coprime d := h₂.2.2.1
        have hgcd1 : Nat.gcd (r₁ * m₁) d = r₁ := by
          have hc : m₁.Coprime (d / r₁) := hm₁d.coprime_dvd_right (Nat.div_dvd_of_dvd hr₁d)
          conv_rhs => rw [← mul_one r₁, ← hc.gcd_eq_one, ← Nat.gcd_mul_left,
            Nat.mul_div_cancel' hr₁d]
        have hgcd2 : Nat.gcd (r₂ * m₂) d = r₂ := by
          have hc : m₂.Coprime (d / r₂) := hm₂d.coprime_dvd_right (Nat.div_dvd_of_dvd hr₂d)
          conv_rhs => rw [← mul_one r₂, ← hc.gcd_eq_one, ← Nat.gcd_mul_left,
            Nat.mul_div_cancel' hr₂d]
        have hr_eq : r₁ = r₂ := hgcd1.symm.trans (congrArg (fun k => Nat.gcd k d) heq |>.trans hgcd2)
        have hr₁_pos : 0 < r₁ := Nat.pos_of_dvd_of_pos hr₁d hd_pos
        have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hr₁_pos (hr_eq ▸ heq)
        exact Prod.ext hr_eq hm_eq
      have hterm_eq : ∀ x ∈ d.divisors ×ˢ T,
          s.selbergTerms x.1 * s.selbergTerms x.2 = s.selbergTerms (x.1 * x.2) := by
        intro ⟨r, m⟩ hx
        have hx' := Finset.mem_product.mp hx
        have hrd : r ∣ d := Nat.dvd_of_mem_divisors hx'.1
        have hmd : m.Coprime d := (Finset.mem_filter.mp hx'.2).2.1
        have hcop : r.Coprime m := (hmd.coprime_dvd_right hrd).symm
        exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
      have hsub : (d.divisors ×ˢ T).image (fun x : ℕ × ℕ => x.1 * x.2) ⊆
          s.prodPrimes.divisors.filter (fun k : ℕ => (k : ℝ) ≤ z) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨⟨r, m⟩, hx, rfl⟩
        have hx' := Finset.mem_product.mp hx
        have hrd : r ∣ d := Nat.dvd_of_mem_divisors hx'.1
        have hm' := Finset.mem_filter.mp hx'.2
        have hmP : m ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hm'.1
        have hmd : m.Coprime d := hm'.2.1
        have hcop : r.Coprime m := (hmd.coprime_dvd_right hrd).symm
        have hkP : r * m ∣ s.prodPrimes := hcop.mul_dvd_of_dvd_of_dvd (hrd.trans hd.1) hmP
        have hr_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_dvd hd_pos hrd
        have hk_le : ((r * m : ℕ) : ℝ) ≤ z := by
          have hm_le : (m : ℝ) ≤ z / (d : ℝ) := hm'.2.2
          have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
          have hdm_le : (d : ℝ) * (m : ℝ) ≤ z := (le_div_iff₀' hdR_pos).mp hm_le
          push_cast
          exact (mul_le_mul_of_nonneg_right hr_le (Nat.cast_nonneg _)).trans hdm_le
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkP, s.prodPrimes_ne_zero⟩, hk_le⟩
      calc
        ∑ x ∈ d.divisors ×ˢ T, s.selbergTerms x.1 * s.selbergTerms x.2
            = ∑ x ∈ d.divisors ×ˢ T, s.selbergTerms (x.1 * x.2) :=
                Finset.sum_congr rfl hterm_eq
        _ = ∑ k ∈ (d.divisors ×ˢ T).image (fun x : ℕ × ℕ => x.1 * x.2), s.selbergTerms k :=
                (Finset.sum_image himg_inj).symm
        _ ≤ ∑ k ∈ s.prodPrimes.divisors.filter (fun k : ℕ => (k : ℝ) ≤ z), s.selbergTerms k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun k hk _ => selbergTerms_nonneg_of_mem (Finset.mem_filter.mp hk).1)
    calc
      |(μ d : ℝ) * (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) * selbergGCoprime s d (z / d) /
          selbergG s z|
          = |(μ d : ℝ)| * ((∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) *
              selbergGCoprime s d (z / d)) / selbergG s z := by
              rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hprod_nn, abs_of_nonneg hGc_nn,
                abs_of_pos hG_pos]
              ring
      _ ≤ 1 * selbergG s z / selbergG s z := by
              gcongr
      _ = 1 := by rw [one_mul, div_self hG_pos.ne']
  · rw [selbergOptW_eq_zero_of_not hd, abs_zero]
    exact zero_le_one

private lemma sum_divisors_moebius_filter_dvd {s : BoundingSieve} {l k : ℕ}
    (hl : l ∣ k) (hk : k ∣ s.prodPrimes) :
    ∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ k), (μ d : ℝ) =
      if k = l then (μ l : ℝ) else 0 := by
  have hk_sq : Squarefree k := s.squarefree_of_dvd_prodPrimes hk
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_sq.ne_zero
  have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos hl hk_pos
  let m := k / l
  have hkm : l * m = k := Nat.mul_div_cancel' hl
  have hm_nz : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hkm
    exact hk_pos.ne' hkm.symm
  have hcop_lm : l.Coprime m := (Nat.squarefree_mul_iff.mp (hkm.symm ▸ hk_sq)).1
  have hbij :
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ k), (μ d : ℝ) =
        ∑ r ∈ m.divisors, (μ l : ℝ) * (μ r : ℝ) := by
    refine (Finset.sum_bij (fun r _ => l * r) ?_ ?_ ?_ ?_).symm
    · intro r hr
      have hrm : r ∣ m := Nat.dvd_of_mem_divisors hr
      have hlr_k : l * r ∣ k := hkm ▸ Nat.mul_dvd_mul_left l hrm
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hlr_k.trans hk, s.prodPrimes_ne_zero⟩, dvd_mul_right l r, hlr_k⟩
    · intro r₁ _ r₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hl_pos heq
    · intro d hd
      have hd' := Finset.mem_filter.mp hd
      let r := d / l
      have hdr : l * r = d := Nat.mul_div_cancel' hd'.2.1
      have hrm : r ∣ m := by
        have : l * r ∣ l * m := hdr.symm ▸ hkm.symm ▸ hd'.2.2
        exact Nat.dvd_of_mul_dvd_mul_left hl_pos this
      exact ⟨r, Nat.mem_divisors.mpr ⟨hrm, hm_nz⟩, hdr⟩
    · intro r hr
      have hrm : r ∣ m := Nat.dvd_of_mem_divisors hr
      have hcop_lr : l.Coprime r := hcop_lm.coprime_dvd_right hrm
      have hμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_lr
      exact_mod_cast hμ.symm
  rw [hbij, ← Finset.mul_sum, sum_divisors_moebius_eq_ite hm_nz]
  have hm_eq_one : m = 1 ↔ k = l := by
    constructor
    · intro hm1; rw [← hkm, hm1, mul_one]
    · intro hkl; apply Nat.eq_of_mul_eq_mul_left hl_pos; rw [hkm, hkl, mul_one]
  simp only [hm_eq_one]
  split_ifs <;> ring

theorem selbergOptW_sum_divisors_mul_nu {s : BoundingSieve} {z : ℝ} (_hz : 1 ≤ z) {l : ℕ}
    (hl : l ∣ s.prodPrimes) :
    ∑ d ∈ s.prodPrimes.divisors, (if l ∣ d then s.nu d * selbergOptW s z d else 0) =
      if (l : ℝ) ≤ z then (μ l : ℝ) * s.selbergTerms l / selbergG s z else 0 := by
  have hrewrite :
      ∑ d ∈ s.prodPrimes.divisors, (if l ∣ d then s.nu d * selbergOptW s z d else 0) =
        ∑ d ∈ s.prodPrimes.divisors,
          ∑ k ∈ s.prodPrimes.divisors.filter (fun k : ℕ => (k : ℝ) ≤ z),
            if l ∣ d ∧ d ∣ k then (μ d : ℝ) * s.selbergTerms k / selbergG s z else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hdP)
    by_cases hld : l ∣ d
    · by_cases hdz : (d : ℝ) ≤ z
      · have hnu : s.nu d ≠ 0 := s.nu_ne_zero hdP
        have hcond : d ∣ s.prodPrimes ∧ (d : ℝ) ≤ z := ⟨hdP, hdz⟩
        conv_lhs => simp only [hld, ↓reduceIte, selbergOptW, hcond, and_self]
        have hterm : s.nu d * (((μ d : ℝ) / (s.nu d * selbergG s z)) *
            ∑ k ∈ s.prodPrimes.divisors.filter (fun k : ℕ => d ∣ k ∧ (k : ℝ) ≤ z),
              s.selbergTerms k) =
            ∑ k ∈ s.prodPrimes.divisors.filter (fun k : ℕ => d ∣ k ∧ (k : ℝ) ≤ z),
              (μ d : ℝ) * s.selbergTerms k / selbergG s z := by
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp [hnu]
        have hrhs :
            (∑ k ∈ s.prodPrimes.divisors.filter (fun k : ℕ => (k : ℝ) ≤ z),
              if l ∣ d ∧ d ∣ k then (μ d : ℝ) * s.selbergTerms k / selbergG s z else 0) =
            ∑ k ∈ (s.prodPrimes.divisors.filter (fun k : ℕ => (k : ℝ) ≤ z)).filter
              (fun k : ℕ => l ∣ d ∧ d ∣ k), (μ d : ℝ) * s.selbergTerms k / selbergG s z :=
          (Finset.sum_filter _ _).symm
        rw [hterm, hrhs, Finset.filter_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k
        simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, hld, true_and]
        tauto
      · conv_lhs => simp only [hld, ↓reduceIte]
        rw [selbergOptW_eq_zero_of_not (fun h => hdz h.2), mul_zero]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := Finset.mem_filter.mp hk
        have hnot : ¬ (l ∣ d ∧ d ∣ k) := by
          rintro ⟨_, hdk⟩
          have hk_pos : 0 < k := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero
            (Nat.dvd_of_mem_divisors hk'.1))
          have hdk_le : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_dvd hk_pos hdk
          exact hdz (hdk_le.trans hk'.2)
        rw [ite_eq_right_iff]
        intro h
        exact (hnot h).elim
    · conv_lhs => simp only [hld, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      have hnot : ¬ (l ∣ d ∧ d ∣ k) := fun h => hld h.1
      rw [ite_eq_right_iff]
      intro h
      exact (hnot h).elim
  rw [hrewrite, Finset.sum_comm]
  have hcollapse :
      ∑ k ∈ s.prodPrimes.divisors.filter (fun k : ℕ => (k : ℝ) ≤ z),
        ∑ d ∈ s.prodPrimes.divisors,
          (if l ∣ d ∧ d ∣ k then (μ d : ℝ) * s.selbergTerms k / selbergG s z else 0) =
      ∑ k ∈ s.prodPrimes.divisors.filter (fun k : ℕ => (k : ℝ) ≤ z),
        (if k = l then (μ l : ℝ) * s.selbergTerms l / selbergG s z else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkP : k ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1
    by_cases hlk : l ∣ k
    · have hinner :
          ∑ d ∈ s.prodPrimes.divisors,
            (if l ∣ d ∧ d ∣ k then (μ d : ℝ) * s.selbergTerms k / selbergG s z else 0) =
          (∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ k), (μ d : ℝ)) *
            (s.selbergTerms k / selbergG s z) := by
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [hinner, sum_divisors_moebius_filter_dvd hlk hkP]
      split_ifs with hkl
      · subst hkl; ring
      · simp
    · have hzero :
          ∑ d ∈ s.prodPrimes.divisors,
            (if l ∣ d ∧ d ∣ k then (μ d : ℝ) * s.selbergTerms k / selbergG s z else 0) = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        have hnot : ¬ (l ∣ d ∧ d ∣ k) := fun h => hlk (h.1.trans h.2)
        simp only [eq_false hnot, ↓reduceIte]
      have hne : k ≠ l := fun hkl => hlk (hkl ▸ dvd_rfl)
      simp only [hzero, eq_false hne, ↓reduceIte]
  rw [hcollapse]
  by_cases hlz : (l : ℝ) ≤ z
  · simp only [hlz, ↓reduceIte]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_filter, Nat.mem_divisors, hl, hlz, s.prodPrimes_ne_zero]
  · simp only [hlz, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hne : k ≠ l := by
      rintro rfl
      exact hlz (Finset.mem_filter.mp hk).2
    simp only [eq_false hne, ↓reduceIte]

theorem selbergOptW_mainSum_eq_inv_G {s : BoundingSieve} {z : ℝ} (hz : 1 ≤ z) :
    s.mainSum (lambdaSquared (selbergOptW s z)) = (selbergG s z)⁻¹ := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq (selbergOptW s z)]
  have hG_pos : 0 < selbergG s z := selbergG_pos hz
  have hterm :
      ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergOptW s z d else 0) ^ 2 =
      ∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ z),
        s.selbergTerms l / (selbergG s z) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (s.prodPrimes.divisors) (fun l : ℕ => (l : ℝ) ≤ z)]
    have hnot :
        ∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => ¬ (l : ℝ) ≤ z), (s.selbergTerms l)⁻¹ *
          (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergOptW s z d else 0) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hl' := Finset.mem_filter.mp hl
      have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl'.1
      rw [selbergOptW_sum_divisors_mul_nu hz hlP]
      simp only [hl'.2, ↓reduceIte]
      simp
    rw [hnot, add_zero]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_filter.mp hl
    have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl'.1
    have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
    have hμ_sq : ((μ l : ℝ) ^ 2) = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hl_sq
    have hg : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
    rw [selbergOptW_sum_divisors_mul_nu hz hlP]
    simp only [hl'.2, ↓reduceIte]
    calc
      (s.selbergTerms l)⁻¹ * ((μ l : ℝ) * s.selbergTerms l / selbergG s z) ^ 2
          = (μ l : ℝ) ^ 2 * (s.selbergTerms l * (s.selbergTerms l)⁻¹) * s.selbergTerms l /
              (selbergG s z) ^ 2 := by ring
      _ = 1 * 1 * s.selbergTerms l / (selbergG s z) ^ 2 := by
              rw [hμ_sq, mul_inv_cancel₀ hg]
      _ = s.selbergTerms l / (selbergG s z) ^ 2 := by ring
  rw [hterm, ← Finset.sum_div]
  change selbergG s z / (selbergG s z) ^ 2 = (selbergG s z)⁻¹
  field_simp [hG_pos.ne']

theorem selbergOptW_double_sum_diag {s : BoundingSieve} {z : ℝ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
      ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
        selbergOptW s z d₁ * selbergOptW s z d₂ * s.nu (d₁.lcm d₂) = (selbergG s z)⁻¹ := by
  have hmain := s.mainSum_lambdaSquared_eq_sum_sum_mul (selbergOptW s z)
  rw [selbergOptW_mainSum_eq_inv_G hz] at hmain
  rw [hmain]
  have hrestrict :
      ∑ d₁ ∈ s.prodPrimes.divisors, ∑ d₂ ∈ s.prodPrimes.divisors,
        s.nu d₁ * selbergOptW s z d₁ * s.nu d₂ * selbergOptW s z d₂ * (s.nu (d₁.gcd d₂))⁻¹ =
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
          s.nu d₁ * selbergOptW s z d₁ * s.nu d₂ * selbergOptW s z d₂ * (s.nu (d₁.gcd d₂))⁻¹ := by
    simp_rw [← Finset.sum_filter_add_sum_filter_not s.prodPrimes.divisors (fun d : ℕ => (d : ℝ) ≤ z)]
    have h1 :
        ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ z),
          (∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
            s.nu d₁ * selbergOptW s z d₁ * s.nu d₂ * selbergOptW s z d₂ * (s.nu (d₁.gcd d₂))⁻¹ +
           ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ z),
            s.nu d₁ * selbergOptW s z d₁ * s.nu d₂ * selbergOptW s z d₂ *
              (s.nu (d₁.gcd d₂))⁻¹) = 0 := by
      refine Finset.sum_eq_zero fun d₁ hd₁ => ?_
      have hd₁' := (Finset.mem_filter.mp hd₁).2
      have hw1 : selbergOptW s z d₁ = 0 := selbergOptW_eq_zero_of_not (fun h => hd₁' h.2)
      simp [hw1]
    rw [h1, add_zero]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    have h2 :
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ z),
          s.nu d₁ * selbergOptW s z d₁ * s.nu d₂ * selbergOptW s z d₂ * (s.nu (d₁.gcd d₂))⁻¹ = 0 := by
      refine Finset.sum_eq_zero fun d₂ hd₂ => ?_
      have hd₂' := (Finset.mem_filter.mp hd₂).2
      have hw2 : selbergOptW s z d₂ = 0 := selbergOptW_eq_zero_of_not (fun h => hd₂' h.2)
      simp [hw2]
    rw [h2, add_zero]
  rw [hrestrict]
  refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
  have hd₁P : d₁ ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1
  have hgcd_nz : s.nu (d₁.gcd d₂) ≠ 0 :=
    s.nu_ne_zero ((Nat.gcd_dvd_left d₁ d₂).trans hd₁P)
  rw [s.nu_mult.map_lcm hgcd_nz]
  ring

theorem errSum_lambdaSquared_le {s : BoundingSieve} {z : ℝ} (w : ℕ → ℝ)
    (hsupp : ∀ d, ¬ (d ∣ s.prodPrimes ∧ (d : ℝ) ≤ z) → w d = 0) :
    s.errSum (lambdaSquared w) ≤
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
          |w d₁| * |w d₂| * |s.rem (d₁.lcm d₂)| := by
  unfold BoundingSieve.errSum lambdaSquared
  calc
    ∑ d ∈ s.prodPrimes.divisors,
        |∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors, if d = d₁.lcm d₂ then w d₁ * w d₂ else 0| *
          |s.rem d|
        ≤ ∑ d ∈ s.prodPrimes.divisors,
            (∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
              if d = d₁.lcm d₂ then |w d₁| * |w d₂| else 0) * |s.rem d| := by
            refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            calc
              |∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors, if d = d₁.lcm d₂ then w d₁ * w d₂ else 0|
                  ≤ ∑ d₁ ∈ d.divisors, |∑ d₂ ∈ d.divisors,
                      if d = d₁.lcm d₂ then w d₁ * w d₂ else 0| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
                      |if d = d₁.lcm d₂ then w d₁ * w d₂ else 0| :=
                    Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
              _ = ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
                      if d = d₁.lcm d₂ then |w d₁| * |w d₂| else 0 := by
                    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
                    split_ifs <;> simp [abs_mul]
    _ = ∑ d ∈ s.prodPrimes.divisors, ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
          if d = d₁.lcm d₂ then |w d₁| * |w d₂| * |s.rem d| else 0 := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          split_ifs <;> ring
    _ = ∑ d ∈ s.prodPrimes.divisors, ∑ d₁ ∈ s.prodPrimes.divisors, ∑ d₂ ∈ s.prodPrimes.divisors,
          if d = d₁.lcm d₂ then |w d₁| * |w d₂| * |s.rem d| else 0 := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
          have hsub : ∀ d₁ d₂, (d₁ ∣ d ∧ d₂ ∣ d ∧ d = d₁.lcm d₂) ↔ d = d₁.lcm d₂ := by
            intro d₁ d₂
            constructor
            · exact fun h => h.2.2
            · intro h; refine ⟨?_, ?_, h⟩
              · rw [h]; exact Nat.dvd_lcm_left d₁ d₂
              · rw [h]; exact Nat.dvd_lcm_right d₁ d₂
          simp_rw [← Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hdP, Finset.sum_filter,
            Finset.ite_sum_zero, ← ite_and, hsub]
    _ = ∑ d₁ ∈ s.prodPrimes.divisors, ∑ d₂ ∈ s.prodPrimes.divisors,
          |w d₁| * |w d₂| * |s.rem (d₁.lcm d₂)| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
          have hlcm : d₁.lcm d₂ ∣ s.prodPrimes :=
            Nat.lcm_dvd_iff.mpr ⟨Nat.dvd_of_mem_divisors hd₁, Nat.dvd_of_mem_divisors hd₂⟩
          rw [Finset.sum_ite_eq_of_mem' s.prodPrimes.divisors (d₁.lcm d₂) _
            (Nat.mem_divisors.mpr ⟨hlcm, s.prodPrimes_ne_zero⟩)]
    _ = ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
          ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
            |w d₁| * |w d₂| * |s.rem (d₁.lcm d₂)| := by
          simp_rw [← Finset.sum_filter_add_sum_filter_not s.prodPrimes.divisors
            (fun d : ℕ => (d : ℝ) ≤ z)]
          have h1 :
              ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ z),
                (∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
                  |w d₁| * |w d₂| * |s.rem (d₁.lcm d₂)| +
                 ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ z),
                  |w d₁| * |w d₂| * |s.rem (d₁.lcm d₂)|) = 0 := by
            refine Finset.sum_eq_zero fun d₁ hd₁ => ?_
            have hd₁' := (Finset.mem_filter.mp hd₁).2
            rw [hsupp d₁ (fun h => hd₁' h.2)]
            simp
          rw [h1, add_zero]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          have h2 :
              ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ z),
                |w d₁| * |w d₂| * |s.rem (d₁.lcm d₂)| = 0 := by
            refine Finset.sum_eq_zero fun d₂ hd₂ => ?_
            have hd₂' := (Finset.mem_filter.mp hd₂).2
            rw [hsupp d₂ (fun h => hd₂' h.2)]
            simp
          rw [h2, add_zero]

theorem selberg_upper_bound (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / selbergG s z +
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
          |selbergOptW s z d₁| * |selbergOptW s z d₂| * |s.rem (d₁.lcm d₂)| := by
  have hup := s.siftedSum_le_mainSum_errSum_of_upperMoebius (lambdaSquared (selbergOptW s z))
    (upperMoebius_lambdaSquared _ (selbergOptW_one hz))
  rw [selbergOptW_mainSum_eq_inv_G hz, ← div_eq_mul_inv] at hup
  have herr := errSum_lambdaSquared_le (s := s) (z := z) (selbergOptW s z)
    (fun d hd => selbergOptW_eq_zero_of_not hd)
  linarith

theorem selberg_upper_bound_simple (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / selbergG s z +
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
          |s.rem (d₁.lcm d₂)| := by
  have h1 := selberg_upper_bound s hz
  have herr :
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
          |selbergOptW s z d₁| * |selbergOptW s z d₂| * |s.rem (d₁.lcm d₂)| ≤
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
          |s.rem (d₁.lcm d₂)| := by
    refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => ?_
    have hw1 := selbergOptW_abs_le_one (s := s) hz d₁
    have hw2 := selbergOptW_abs_le_one (s := s) hz d₂
    have hmul : |selbergOptW s z d₁| * |selbergOptW s z d₂| ≤ 1 := by
      simpa using mul_le_mul hw1 hw2 (abs_nonneg _) zero_le_one
    exact mul_le_of_le_one_left (abs_nonneg _) hmul
  linarith

theorem selberg_upper_bound_level (s : SelbergSieve) :
    s.siftedSum ≤ s.totalMass / selbergG s.toBoundingSieve (Real.sqrt s.level) +
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level),
        |(lambdaSquared (selbergOptW s.toBoundingSieve (Real.sqrt s.level))) d| * |s.rem d| := by
  have hz : 1 ≤ Real.sqrt s.level := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt s.one_le_level
  have hup := s.toBoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius
    (lambdaSquared (selbergOptW s.toBoundingSieve (Real.sqrt s.level)))
    (upperMoebius_lambdaSquared _ (selbergOptW_one hz))
  rw [selbergOptW_mainSum_eq_inv_G hz, ← div_eq_mul_inv] at hup
  have herr_sub :
      s.toBoundingSieve.errSum (lambdaSquared (selbergOptW s.toBoundingSieve (Real.sqrt s.level))) ≤
        ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level),
          |(lambdaSquared (selbergOptW s.toBoundingSieve (Real.sqrt s.level))) d| * |s.rem d| := by
    unfold BoundingSieve.errSum
    rw [← Finset.sum_filter_add_sum_filter_not s.prodPrimes.divisors
      (fun d : ℕ => (d : ℝ) ≤ s.level)]
    have hzero :
        ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ s.level),
          |(lambdaSquared (selbergOptW s.toBoundingSieve (Real.sqrt s.level))) d| *
            |s.rem d| = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd_gt : s.level < (d : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hd).2
      have hlam0 : lambdaSquared (selbergOptW s.toBoundingSieve (Real.sqrt s.level)) d = 0 := by
        unfold lambdaSquared
        refine Finset.sum_eq_zero fun d₁ hd₁ => Finset.sum_eq_zero fun d₂ hd₂ => ?_
        split_ifs with hlcm
        · have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
          have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero
              (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero ((Nat.dvd_of_mem_divisors hd₁).trans hdP))
          have hd₂_pos : 0 < d₂ := Nat.pos_of_ne_zero
              (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero ((Nat.dvd_of_mem_divisors hd₂).trans hdP))
          have hle_mul : d ≤ d₁ * d₂ := by
            rw [hlcm]
            exact Nat.le_of_dvd (Nat.mul_pos hd₁_pos hd₂_pos)
              (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
          have hgt : Real.sqrt s.level < (d₁ : ℝ) ∨ Real.sqrt s.level < (d₂ : ℝ) := by
            by_contra hnot
            rw [not_or] at hnot
            have h1 : (d₁ : ℝ) ≤ Real.sqrt s.level := not_lt.mp hnot.1
            have h2 : (d₂ : ℝ) ≤ Real.sqrt s.level := not_lt.mp hnot.2
            have hprod : (d : ℝ) ≤ Real.sqrt s.level * Real.sqrt s.level := by
              calc
                (d : ℝ) ≤ ((d₁ * d₂ : ℕ) : ℝ) := by exact_mod_cast hle_mul
                _ = (d₁ : ℝ) * (d₂ : ℝ) := by push_cast; rfl
                _ ≤ Real.sqrt s.level * Real.sqrt s.level :=
                    mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
            rw [Real.mul_self_sqrt (by linarith [s.one_le_level])] at hprod
            linarith
          rcases hgt with h1 | h2
          · rw [selbergOptW_eq_zero_of_not (fun h => (not_le.mpr h1) h.2), zero_mul]
          · rw [selbergOptW_eq_zero_of_not (fun h => (not_le.mpr h2) h.2), mul_zero]
        · rfl
      rw [hlam0, abs_zero, zero_mul]
    rw [hzero, add_zero]
  linarith

end OptimalSelbergSieve

section ComparisonWithEulerProd

theorem sum_divisors_selbergTerms_eq_inv_eulerProd (s : BoundingSieve) :
    ∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d = (selbergEulerProd s)⁻¹ := by
  rw [sum_divisors_selbergTerms_eq_prod s dvd_rfl, selbergEulerProd, Finset.prod_inv_distrib]

theorem sum_divisors_selbergTerms_mul_log_eq (s : BoundingSieve) :
    ∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d * Real.log d =
      (selbergEulerProd s)⁻¹ * ∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p := by
  have hlog_eq : ∀ d ∈ s.prodPrimes.divisors,
      Real.log (d : ℝ) = ∑ p ∈ s.prodPrimes.primeFactors, (if p ∣ d then Real.log (p : ℝ) else 0) := by
    intro d hd
    have hd_sq : Squarefree d := s.squarefree_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)
    have hprod_d : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      have h1 : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd_sq).symm
      conv_lhs => rw [h1]
      push_cast
      rfl
    rw [hprod_d, Real.log_prod]
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
      constructor
      · intro hp
        exact ⟨⟨hp.1, hp.2.1.trans (Nat.dvd_of_mem_divisors hd), s.prodPrimes_ne_zero⟩, hp.2.1⟩
      · rintro ⟨⟨hp_prime, _, _⟩, hpd⟩
        exact ⟨hp_prime, hpd, hd_sq.ne_zero⟩
    · intro p hp
      exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  calc
    ∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d * Real.log d
        = ∑ d ∈ s.prodPrimes.divisors,
            ∑ p ∈ s.prodPrimes.primeFactors,
              (if p ∣ d then s.selbergTerms d * Real.log p else 0) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [hlog_eq d hd, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    _ = ∑ p ∈ s.prodPrimes.primeFactors,
          (∑ d ∈ s.prodPrimes.divisors.filter (p ∣ ·), s.selbergTerms d) * Real.log p := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_filter, Finset.sum_mul]
    _ = ∑ p ∈ s.prodPrimes.primeFactors,
          ((selbergEulerProd s)⁻¹ * s.nu p) * Real.log p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp_prime := Nat.prime_of_mem_primeFactors hp
          have hpP := Nat.dvd_of_mem_primeFactors hp
          let m := s.prodPrimes / p
          have hpm : p * m = s.prodPrimes := Nat.mul_div_cancel' hpP
          have hcop : p.Coprime m :=
            (Nat.squarefree_mul_iff.mp (hpm.symm ▸ s.prodPrimes_squarefree)).1
          have hbij :
              ∑ d ∈ s.prodPrimes.divisors.filter (p ∣ ·), s.selbergTerms d =
                s.selbergTerms p * ∑ r ∈ m.divisors, s.selbergTerms r := by
            rw [Finset.mul_sum]
            refine (Finset.sum_bij (fun r _ => p * r) ?_ ?_ ?_ ?_).symm
            · intro r hr
              have hrm := Nat.dvd_of_mem_divisors hr
              exact Finset.mem_filter.mpr
                ⟨Nat.mem_divisors.mpr ⟨hpm ▸ Nat.mul_dvd_mul_left p hrm, s.prodPrimes_ne_zero⟩,
                  dvd_mul_right p r⟩
            · intro r₁ _ r₂ _ heq
              exact Nat.eq_of_mul_eq_mul_left hp_prime.pos heq
            · intro d hd
              have hd' := Finset.mem_filter.mp hd
              have hdpP := Nat.dvd_of_mem_divisors hd'.1
              let r := d / p
              have hdr : p * r = d := Nat.mul_div_cancel' hd'.2
              have hrm : r ∣ m := by
                have : p * r ∣ p * m := hdr.symm ▸ hpm.symm ▸ hdpP
                exact Nat.dvd_of_mul_dvd_mul_left hp_prime.pos this
              have hm_nz : m ≠ 0 := by
                intro hm0; rw [hm0, mul_zero] at hpm; exact s.prodPrimes_ne_zero hpm.symm
              exact ⟨r, Nat.mem_divisors.mpr ⟨hrm, hm_nz⟩, hdr⟩
            · intro r hr
              have hrm := Nat.dvd_of_mem_divisors hr
              exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime
                (hcop.coprime_dvd_right hrm)).symm
          have hmP : m ∣ s.prodPrimes := Nat.div_dvd_of_dvd hpP
          have hsum_m : ∑ r ∈ m.divisors, s.selbergTerms r =
              ∏ q ∈ m.primeFactors, (1 - s.nu q)⁻¹ :=
            sum_divisors_selbergTerms_eq_prod s hmP
          have hm_pf : s.prodPrimes.primeFactors = insert p m.primeFactors := by
            rw [← hpm, hcop.primeFactors_mul, hp_prime.primeFactors]
            ext q; simp [Finset.mem_insert]
          have hp_not : p ∉ m.primeFactors := by
            intro hmem
            have hpm_dvd := Nat.dvd_of_mem_primeFactors hmem
            exact hp_prime.ne_one (Nat.dvd_one.mp (hcop.symm ▸ Nat.dvd_gcd hpm_dvd dvd_rfl))
          have hinv_prod : (selbergEulerProd s)⁻¹ =
              (1 - s.nu p)⁻¹ * ∏ q ∈ m.primeFactors, (1 - s.nu q)⁻¹ := by
            rw [selbergEulerProd, hm_pf, Finset.prod_insert hp_not, mul_inv, Finset.prod_inv_distrib]
          rw [hbij, hsum_m, s.selbergTerms_apply p, hp_prime.primeFactors, Finset.prod_singleton,
            hinv_prod]
          ring
    _ = (selbergEulerProd s)⁻¹ * ∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring

theorem inv_selbergG_le_eulerProd_of_sum_log {s : BoundingSieve} {z : ℝ} (hz : 1 < z)
    (hsum_lt : ∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p < Real.log z) :
    (selbergG s z)⁻¹ ≤
      (1 - (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p) / Real.log z)⁻¹ *
        selbergEulerProd s := by
  have hz_ge1 : 1 ≤ z := hz.le
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz
  have hV_pos : 0 < selbergEulerProd s := selbergEulerProd_pos s
  have hG_pos : 0 < selbergG s z := selbergG_pos hz_ge1
  have htail_le :
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ z), s.selbergTerms d ≤
        (Real.log z)⁻¹ * ∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d * Real.log d := by
    calc
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ z), s.selbergTerms d
          ≤ ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ z),
              (Real.log z)⁻¹ * (s.selbergTerms d * Real.log d) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd' := Finset.mem_filter.mp hd
              have hz_lt_d : z < (d : ℝ) := lt_of_not_ge hd'.2
              have hlog_le : Real.log z ≤ Real.log d := Real.log_le_log (by linarith) hz_lt_d.le
              have hg_nn : 0 ≤ s.selbergTerms d := selbergTerms_nonneg_of_mem hd'.1
              have h1 : 1 ≤ (Real.log z)⁻¹ * Real.log d := by
                rw [inv_mul_eq_div, one_le_div hlogz_pos]
                exact hlog_le
              calc
                s.selbergTerms d = s.selbergTerms d * 1 := (mul_one _).symm
                _ ≤ s.selbergTerms d * ((Real.log z)⁻¹ * Real.log d) :=
                    mul_le_mul_of_nonneg_left h1 hg_nn
                _ = (Real.log z)⁻¹ * (s.selbergTerms d * Real.log d) := by ring
      _ ≤ ∑ d ∈ s.prodPrimes.divisors, (Real.log z)⁻¹ * (s.selbergTerms d * Real.log d) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun d hd _ => ?_)
          have hd_pos : 1 ≤ d :=
            Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hd))
          have hlogd_nn : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd_pos)
          exact mul_nonneg (inv_nonneg.mpr hlogz_pos.le)
            (mul_nonneg (selbergTerms_nonneg_of_mem hd) hlogd_nn)
      _ = (Real.log z)⁻¹ * ∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d * Real.log d :=
          (Finset.mul_sum _ _ _).symm
  have hsplit :
      selbergG s z +
        ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ z), s.selbergTerms d =
        (selbergEulerProd s)⁻¹ := by
    unfold selbergG
    rw [Finset.sum_filter_add_sum_filter_not, sum_divisors_selbergTerms_eq_inv_eulerProd]
  have hG_ge :
      (1 - (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p) / Real.log z) *
          (selbergEulerProd s)⁻¹ ≤ selbergG s z := by
    rw [sum_divisors_selbergTerms_mul_log_eq] at htail_le
    have h_alg :
        (1 - (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p) / Real.log z) *
          (selbergEulerProd s)⁻¹ =
        (selbergEulerProd s)⁻¹ -
          (Real.log z)⁻¹ * ((selbergEulerProd s)⁻¹ *
            ∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p) := by ring
    rw [h_alg]
    linarith
  have hfac_pos :
      0 < 1 - (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p) / Real.log z := by
    rw [sub_pos, div_lt_one hlogz_pos]
    exact hsum_lt
  rw [inv_le_iff_one_le_mul₀ hG_pos]
  calc
    1 = ((1 - (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p) / Real.log z)⁻¹ *
          selbergEulerProd s) *
        ((1 - (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p) / Real.log z) *
          (selbergEulerProd s)⁻¹) := by
        field_simp [hfac_pos.ne', hV_pos.ne']
    _ ≤ ((1 - (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p) / Real.log z)⁻¹ *
          selbergEulerProd s) * selbergG s z := by
        refine mul_le_mul_of_nonneg_left hG_ge (by positivity)

end ComparisonWithEulerProd

end AnalyticNumberTheory.SieveMethods
end
