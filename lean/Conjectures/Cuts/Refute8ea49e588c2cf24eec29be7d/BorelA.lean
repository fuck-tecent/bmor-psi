import Mathlib

namespace JacobsonRefute.Borel

open scoped BigOperators
open PowerSeries
open Finset.HasAntidiagonal

/-! ### Section 1: Weighted l1 spaces E_r, O_D, convolution, Borel transform, and ring B -/

/-- Membership in the weighted l1 space E_r of formal power series. -/
def InEr (r : ℝ) (h : PowerSeries ℂ) : Prop :=
  Summable (fun n : ℕ => ‖PowerSeries.coeff n h‖ * r ^ n)

/-- The weighted l1 norm on E_r. -/
noncomputable def erNorm (r : ℝ) (h : PowerSeries ℂ) : ℝ :=
  ∑' n : ℕ, ‖PowerSeries.coeff n h‖ * r ^ n

/-- Membership in O(D) = intersection of E_r for 0 < r < 1. -/
def InOD (h : PowerSeries ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → InEr r h

lemma erNorm_term_nonneg {r : ℝ} (hr : 0 ≤ r) (h : PowerSeries ℂ) (n : ℕ) :
    0 ≤ ‖PowerSeries.coeff n h‖ * r ^ n :=
  mul_nonneg (norm_nonneg _) (pow_nonneg hr n)

lemma erNorm_nonneg {r : ℝ} (hr : 0 ≤ r) (h : PowerSeries ℂ) : 0 ≤ erNorm r h :=
  tsum_nonneg (erNorm_term_nonneg hr h)

lemma inEr_zero (r : ℝ) : InEr r 0 := by
  simp [InEr]

lemma erNorm_zero (r : ℝ) : erNorm r 0 = 0 := by
  simp [erNorm]

lemma inEr_C (r : ℝ) (a : ℂ) : InEr r (PowerSeries.C a) := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  simp only [Finset.mem_singleton] at hn
  simp [PowerSeries.coeff_C, hn]

lemma inEr_one (r : ℝ) : InEr r 1 := by
  simpa using inEr_C r 1

lemma inEr_X (r : ℝ) : InEr r PowerSeries.X := by
  refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
  simp only [Finset.mem_singleton] at hn
  simp [PowerSeries.coeff_X, hn]

lemma inEr_add {r : ℝ} (hr : 0 ≤ r) {u v : PowerSeries ℂ}
    (hu : InEr r u) (hv : InEr r v) : InEr r (u + v) := by
  rw [InEr] at hu hv ⊢
  refine (hu.add hv).of_nonneg_of_le (erNorm_term_nonneg hr (u + v)) fun n => ?_
  rw [map_add]
  calc
    ‖PowerSeries.coeff n u + PowerSeries.coeff n v‖ * r ^ n
      ≤ (‖PowerSeries.coeff n u‖ + ‖PowerSeries.coeff n v‖) * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr n)
    _ = ‖PowerSeries.coeff n u‖ * r ^ n + ‖PowerSeries.coeff n v‖ * r ^ n := add_mul _ _ _

lemma erNorm_add_le {r : ℝ} (hr : 0 ≤ r) {u v : PowerSeries ℂ}
    (hu : InEr r u) (hv : InEr r v) : erNorm r (u + v) ≤ erNorm r u + erNorm r v := by
  have huv : InEr r (u + v) := inEr_add hr hu hv
  rw [InEr] at hu hv huv
  unfold erNorm
  rw [← hu.tsum_add hv]
  refine huv.tsum_le_tsum (fun n => ?_) (hu.add hv)
  rw [map_add]
  calc
    ‖PowerSeries.coeff n u + PowerSeries.coeff n v‖ * r ^ n
      ≤ (‖PowerSeries.coeff n u‖ + ‖PowerSeries.coeff n v‖) * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr n)
    _ = ‖PowerSeries.coeff n u‖ * r ^ n + ‖PowerSeries.coeff n v‖ * r ^ n := add_mul _ _ _

lemma inEr_smul {r : ℝ} (c : ℂ) {u : PowerSeries ℂ} (hu : InEr r u) : InEr r (c • u) := by
  rw [InEr] at hu ⊢
  have : (fun n : ℕ => ‖PowerSeries.coeff n (c • u)‖ * r ^ n) =
      fun n : ℕ => ‖c‖ * (‖PowerSeries.coeff n u‖ * r ^ n) := by
    ext n
    rw [map_smul, smul_eq_mul, norm_mul, mul_assoc]
  rw [this]
  exact hu.mul_left ‖c‖

lemma erNorm_smul {r : ℝ} (c : ℂ) (u : PowerSeries ℂ) :
    erNorm r (c • u) = ‖c‖ * erNorm r u := by
  unfold erNorm
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [map_smul, smul_eq_mul, norm_mul, mul_assoc]

lemma inEr_neg {r : ℝ} {u : PowerSeries ℂ} (hu : InEr r u) : InEr r (-u) := by
  simpa using inEr_smul (-1 : ℂ) hu

lemma erNorm_neg {r : ℝ} (u : PowerSeries ℂ) : erNorm r (-u) = erNorm r u := by
  have := erNorm_smul (r := r) (-1 : ℂ) u
  simpa using this

lemma inEr_sub {r : ℝ} (hr : 0 ≤ r) {u v : PowerSeries ℂ}
    (hu : InEr r u) (hv : InEr r v) : InEr r (u - v) := by
  rw [sub_eq_add_neg]
  exact inEr_add hr hu (inEr_neg hv)

lemma erNorm_sub_le {r : ℝ} (hr : 0 ≤ r) {u v : PowerSeries ℂ}
    (hu : InEr r u) (hv : InEr r v) : erNorm r (u - v) ≤ erNorm r u + erNorm r v := by
  rw [sub_eq_add_neg]
  simpa [erNorm_neg] using erNorm_add_le hr hu (inEr_neg hv)

lemma inEr_sum {ι : Type*} {r : ℝ} (hr : 0 ≤ r) (s : Finset ι) (f : ι → PowerSeries ℂ)
    (hf : ∀ i ∈ s, InEr r (f i)) : InEr r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inEr_zero r
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inEr_add hr (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma erNorm_sum_le {ι : Type*} {r : ℝ} (hr : 0 ≤ r) (s : Finset ι) (f : ι → PowerSeries ℂ)
    (hf : ∀ i ∈ s, InEr r (f i)) : erNorm r (∑ i ∈ s, f i) ≤ ∑ i ∈ s, erNorm r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [erNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hrest : InEr r (∑ i ∈ s, f i) :=
      inEr_sum hr s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 := erNorm_add_le hr (hf a (Finset.mem_insert_self a s)) hrest
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    linarith

lemma inEr_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) {h : PowerSeries ℂ}
    (hs : InEr s h) : InEr r h := by
  rw [InEr] at hs ⊢
  refine hs.of_nonneg_of_le (erNorm_term_nonneg hr h) fun n => ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs n) (norm_nonneg _)

lemma erNorm_eq_zero_iff {r : ℝ} (hr : 0 < r) {h : PowerSeries ℂ} (hh : InEr r h) :
    erNorm r h = 0 ↔ h = 0 := by
  rw [InEr] at hh
  constructor
  · intro h0
    ext n
    rw [map_zero]
    have hle : ‖PowerSeries.coeff n h‖ * r ^ n ≤ erNorm r h :=
      hh.le_tsum n (fun m _ => erNorm_term_nonneg hr.le h m)
    have hnonneg : 0 ≤ ‖PowerSeries.coeff n h‖ * r ^ n := erNorm_term_nonneg hr.le h n
    have hterm : ‖PowerSeries.coeff n h‖ * r ^ n = 0 := le_antisymm (hle.trans_eq h0) hnonneg
    rcases mul_eq_zero.mp hterm with hnorm | hrpow
    · exact norm_eq_zero.mp hnorm
    · exact absurd hrpow (pow_ne_zero n hr.ne')
  · rintro rfl
    exact erNorm_zero r

lemma cauchy_prod_nonneg {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ n, 0 ≤ a n) (hb0 : ∀ n, 0 ≤ b n) :
    Summable (fun n : ℕ => ∑ p ∈ antidiagonal n, a p.1 * b p.2) ∧
    (∑' n, a n) * (∑' n, b n) = ∑' n : ℕ, ∑ p ∈ antidiagonal n, a p.1 * b p.2 := by
  have hmul : Summable (fun p : ℕ × ℕ => a p.1 * b p.2) :=
    Summable.mul_of_nonneg ha hb ha0 hb0
  exact ⟨summable_sum_mul_antidiagonal_of_summable_mul hmul,
    ha.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb hmul⟩

lemma inEr_mul {r : ℝ} (hr : 0 ≤ r) {u v : PowerSeries ℂ}
    (hu : InEr r u) (hv : InEr r v) : InEr r (u * v) := by
  have hprod : Summable (fun n : ℕ =>
      ∑ p ∈ antidiagonal n,
        (‖PowerSeries.coeff p.1 u‖ * r ^ p.1) * (‖PowerSeries.coeff p.2 v‖ * r ^ p.2)) :=
    (cauchy_prod_nonneg hu hv (erNorm_term_nonneg hr u) (erNorm_term_nonneg hr v)).1
  refine hprod.of_nonneg_of_le (erNorm_term_nonneg hr (u * v)) fun n => ?_
  rw [PowerSeries.coeff_mul]
  calc
    ‖∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 v‖ * r ^ n
      ≤ (∑ p ∈ antidiagonal n, ‖PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 v‖) * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr n)
    _ = ∑ p ∈ antidiagonal n,
          ‖PowerSeries.coeff p.1 u‖ * ‖PowerSeries.coeff p.2 v‖ * r ^ n := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [norm_mul]
    _ = ∑ p ∈ antidiagonal n,
          (‖PowerSeries.coeff p.1 u‖ * r ^ p.1) * (‖PowerSeries.coeff p.2 v‖ * r ^ p.2) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [mem_antidiagonal] at hp
        rw [← hp, pow_add]
        ring

lemma erNorm_mul_le {r : ℝ} (hr : 0 ≤ r) {u v : PowerSeries ℂ}
    (hu : InEr r u) (hv : InEr r v) : erNorm r (u * v) ≤ erNorm r u * erNorm r v := by
  have huv : InEr r (u * v) := inEr_mul hr hu hv
  have ⟨hprod, heq⟩ := cauchy_prod_nonneg hu hv (erNorm_term_nonneg hr u) (erNorm_term_nonneg hr v)
  change ∑' n : ℕ, ‖PowerSeries.coeff n (u * v)‖ * r ^ n ≤
    (∑' n : ℕ, ‖PowerSeries.coeff n u‖ * r ^ n) * (∑' n : ℕ, ‖PowerSeries.coeff n v‖ * r ^ n)
  rw [heq]
  refine huv.tsum_le_tsum (fun n => ?_) hprod
  rw [PowerSeries.coeff_mul]
  calc
    ‖∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 v‖ * r ^ n
      ≤ (∑ p ∈ antidiagonal n, ‖PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 v‖) * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr n)
    _ = ∑ p ∈ antidiagonal n,
          (‖PowerSeries.coeff p.1 u‖ * r ^ p.1) * (‖PowerSeries.coeff p.2 v‖ * r ^ p.2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [mem_antidiagonal] at hp
        rw [norm_mul, ← hp, pow_add]
        ring

lemma inOD_zero : InOD 0 := fun r _ _ => inEr_zero r
lemma inOD_one : InOD 1 := fun r _ _ => inEr_one r
lemma inOD_C (a : ℂ) : InOD (PowerSeries.C a) := fun r _ _ => inEr_C r a
lemma inOD_X : InOD PowerSeries.X := fun r _ _ => inEr_X r
lemma inOD_add {u v : PowerSeries ℂ} (hu : InOD u) (hv : InOD v) : InOD (u + v) :=
  fun r hr0 hr1 => inEr_add hr0.le (hu r hr0 hr1) (hv r hr0 hr1)
lemma inOD_smul (c : ℂ) {u : PowerSeries ℂ} (hu : InOD u) : InOD (c • u) :=
  fun r hr0 hr1 => inEr_smul c (hu r hr0 hr1)
lemma inOD_neg {u : PowerSeries ℂ} (hu : InOD u) : InOD (-u) :=
  fun r hr0 hr1 => inEr_neg (hu r hr0 hr1)
lemma inOD_sub {u v : PowerSeries ℂ} (hu : InOD u) (hv : InOD v) : InOD (u - v) :=
  fun r hr0 hr1 => inEr_sub hr0.le (hu r hr0 hr1) (hv r hr0 hr1)
lemma inOD_mul {u v : PowerSeries ℂ} (hu : InOD u) (hv : InOD v) : InOD (u * v) :=
  fun r hr0 hr1 => inEr_mul hr0.le (hu r hr0 hr1) (hv r hr0 hr1)

/-- The formal exponential power series exp(c z). -/
noncomputable def expPS (c : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => c ^ n / (Nat.factorial n : ℂ))

@[simp]
lemma coeff_expPS (c : ℂ) (n : ℕ) :
    PowerSeries.coeff n (expPS c) = c ^ n / (Nat.factorial n : ℂ) :=
  PowerSeries.coeff_mk n _

theorem expPS_zero : expPS 0 = 1 := by
  ext n
  cases n with
  | zero => simp [expPS]
  | succ n => simp [expPS, PowerSeries.coeff_one]

theorem expPS_mul (c d : ℂ) : expPS c * expPS d = expPS (c + d) := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_expPS]
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hfac, Finset.sum_mul, add_pow]
  simp only [coeff_expPS]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (c ^ i / (Nat.factorial i : ℂ)) * (d ^ j / (Nat.factorial j : ℂ)) * (Nat.factorial n : ℂ))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (Nat.choose n k : ℂ) * (Nat.factorial k : ℂ) * (Nat.factorial (n - k) : ℂ) =
      (Nat.factorial n : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hkf : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : (Nat.factorial (n - k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [← hchoose]
  field_simp [hkf, hnkf]

theorem expPS_inEr (c : ℂ) (r : ℝ) (_hr : 0 ≤ r) : InEr r (expPS c) := by
  have : (fun n : ℕ => ‖PowerSeries.coeff n (expPS c)‖ * r ^ n) =
      fun n : ℕ => (‖c‖ * r) ^ n / (Nat.factorial n : ℝ) := by
    ext n
    rw [coeff_expPS, norm_div, norm_pow, Complex.norm_natCast, mul_pow]
    ring
  rw [InEr, this]
  exact Real.summable_pow_div_factorial (‖c‖ * r)

lemma expPS_inOD (c : ℂ) : InOD (expPS c) :=
  fun r hr0 _ => expPS_inEr c r hr0.le

/-- Borel convolution of two formal power series. -/
noncomputable def convPS (u v : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    match n with
    | 0 => 0
    | k + 1 =>
      ∑ p ∈ antidiagonal k,
        ((Nat.factorial p.1 * Nat.factorial p.2 : ℂ) / (Nat.factorial (k + 1) : ℂ)) *
          PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 v

@[simp]
lemma coeff_zero_convPS (u v : PowerSeries ℂ) :
    PowerSeries.coeff 0 (convPS u v) = 0 :=
  PowerSeries.coeff_mk 0 _

@[simp]
lemma constantCoeff_convPS (u v : PowerSeries ℂ) :
    PowerSeries.constantCoeff (convPS u v) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact coeff_zero_convPS u v

lemma coeff_succ_convPS (u v : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (convPS u v) =
      ∑ p ∈ antidiagonal n,
        ((Nat.factorial p.1 * Nat.factorial p.2 : ℂ) / (Nat.factorial (n + 1) : ℂ)) *
          PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 v :=
  PowerSeries.coeff_mk (n + 1) _

lemma convPS_zero_left (v : PowerSeries ℂ) : convPS 0 v = 0 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_convPS]

lemma convPS_zero_right (u : PowerSeries ℂ) : convPS u 0 = 0 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_convPS]

lemma convPS_add_left (u₁ u₂ v : PowerSeries ℂ) :
    convPS (u₁ + u₂) v = convPS u₁ v + convPS u₂ v := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_add, coeff_succ_convPS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring

lemma convPS_add_right (u v₁ v₂ : PowerSeries ℂ) :
    convPS u (v₁ + v₂) = convPS u v₁ + convPS u v₂ := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_add, coeff_succ_convPS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring

lemma convPS_smul_left (a : ℂ) (u v : PowerSeries ℂ) :
    convPS (a • u) v = a • convPS u v := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_smul, smul_eq_mul, coeff_succ_convPS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring

lemma convPS_smul_right (a : ℂ) (u v : PowerSeries ℂ) :
    convPS u (a • v) = a • convPS u v := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_smul, smul_eq_mul, coeff_succ_convPS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring

lemma factorial_mul_factorial_div_le (i j : ℕ) :
    ((Nat.factorial i * Nat.factorial j : ℝ) / (Nat.factorial (i + j + 1) : ℝ)) ≤
      1 / ((j : ℝ) + 1) := by
  have hpos1 : (0 : ℝ) < (Nat.factorial (i + j + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos2 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hpos1 hpos2, one_mul]
  have hdvd : Nat.factorial i * Nat.factorial (j + 1) ∣ Nat.factorial (i + (j + 1)) :=
    Nat.factorial_mul_factorial_dvd_factorial_add i (j + 1)
  have hle : Nat.factorial i * Nat.factorial (j + 1) ≤ Nat.factorial (i + (j + 1)) :=
    Nat.le_of_dvd (Nat.factorial_pos _) hdvd
  have hleR : (Nat.factorial i : ℝ) * (Nat.factorial (j + 1) : ℝ) ≤
      (Nat.factorial (i + (j + 1)) : ℝ) := by
    exact_mod_cast hle
  have hstep : (Nat.factorial (j + 1) : ℝ) = ((j : ℝ) + 1) * (Nat.factorial j : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hstep] at hleR
  have heq : i + (j + 1) = i + j + 1 := by omega
  rw [heq] at hleR
  linarith

theorem convPS_bound {r : ℝ} (hr : 0 < r) (N : ℕ) {v h : PowerSeries ℂ}
    (hv : InEr r v) (hh : InEr r h) (hvan : ∀ k < N, PowerSeries.coeff k h = 0) :
    InEr r (convPS v h) ∧
      erNorm r (convPS v h) ≤ (r / (N + 1 : ℝ)) * erNorm r v * erNorm r h := by
  have ⟨hprod, heq⟩ := cauchy_prod_nonneg hv hh (erNorm_term_nonneg hr.le v) (erNorm_term_nonneg hr.le h)
  have hterm : ∀ n : ℕ,
      ‖PowerSeries.coeff (n + 1) (convPS v h)‖ * r ^ (n + 1) ≤
        (r / (N + 1 : ℝ)) *
          ∑ p ∈ antidiagonal n,
            (‖PowerSeries.coeff p.1 v‖ * r ^ p.1) * (‖PowerSeries.coeff p.2 h‖ * r ^ p.2) := by
    intro n
    rw [coeff_succ_convPS]
    calc
      ‖∑ p ∈ antidiagonal n,
          ((Nat.factorial p.1 * Nat.factorial p.2 : ℂ) / (Nat.factorial (n + 1) : ℂ)) *
            PowerSeries.coeff p.1 v * PowerSeries.coeff p.2 h‖ * r ^ (n + 1)
        ≤ (∑ p ∈ antidiagonal n,
            ‖((Nat.factorial p.1 * Nat.factorial p.2 : ℂ) / (Nat.factorial (n + 1) : ℂ)) *
              PowerSeries.coeff p.1 v * PowerSeries.coeff p.2 h‖) * r ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr.le _)
      _ = ∑ p ∈ antidiagonal n,
            ((Nat.factorial p.1 * Nat.factorial p.2 : ℝ) / (Nat.factorial (n + 1) : ℝ)) *
              ‖PowerSeries.coeff p.1 v‖ * ‖PowerSeries.coeff p.2 h‖ * r ^ (n + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_natCast,
            Complex.norm_natCast, Complex.norm_natCast]
      _ ≤ ∑ p ∈ antidiagonal n,
            (r / (N + 1 : ℝ)) *
              ((‖PowerSeries.coeff p.1 v‖ * r ^ p.1) * (‖PowerSeries.coeff p.2 h‖ * r ^ p.2)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [mem_antidiagonal] at hp
          by_cases hlt : p.2 < N
          · rw [hvan p.2 hlt, norm_zero]
            simp
          · have hge : N ≤ p.2 := Nat.le_of_not_lt hlt
            have hfac1 : ((Nat.factorial p.1 * Nat.factorial p.2 : ℝ) /
                (Nat.factorial (n + 1) : ℝ)) ≤ 1 / ((p.2 : ℝ) + 1) := by
              rw [← hp]
              exact factorial_mul_factorial_div_le p.1 p.2
            have hfac2 : (1 : ℝ) / ((p.2 : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
              have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
              have hle' : (N : ℝ) + 1 ≤ (p.2 : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hge 1
              exact one_div_le_one_div_of_le hN hle'
            have hfac : ((Nat.factorial p.1 * Nat.factorial p.2 : ℝ) /
                (Nat.factorial (n + 1) : ℝ)) ≤ 1 / ((N : ℝ) + 1) := hfac1.trans hfac2
            have hpow : r ^ (n + 1) = r * r ^ p.1 * r ^ p.2 := by
              rw [← hp, pow_succ, pow_add]
              ring
            rw [hpow]
            have hnonneg : 0 ≤ ‖PowerSeries.coeff p.1 v‖ * ‖PowerSeries.coeff p.2 h‖ *
                (r * r ^ p.1 * r ^ p.2) := by positivity
            calc
              ((Nat.factorial p.1 * Nat.factorial p.2 : ℝ) / (Nat.factorial (n + 1) : ℝ)) *
                  ‖PowerSeries.coeff p.1 v‖ * ‖PowerSeries.coeff p.2 h‖ *
                  (r * r ^ p.1 * r ^ p.2)
                = ((Nat.factorial p.1 * Nat.factorial p.2 : ℝ) / (Nat.factorial (n + 1) : ℝ)) *
                    (‖PowerSeries.coeff p.1 v‖ * ‖PowerSeries.coeff p.2 h‖ *
                      (r * r ^ p.1 * r ^ p.2)) := by ring
              _ ≤ (1 / ((N : ℝ) + 1)) *
                    (‖PowerSeries.coeff p.1 v‖ * ‖PowerSeries.coeff p.2 h‖ *
                      (r * r ^ p.1 * r ^ p.2)) :=
                  mul_le_mul_of_nonneg_right hfac hnonneg
              _ = (r / (N + 1 : ℝ)) *
                    ((‖PowerSeries.coeff p.1 v‖ * r ^ p.1) *
                      (‖PowerSeries.coeff p.2 h‖ * r ^ p.2)) := by ring
      _ = (r / (N + 1 : ℝ)) *
            ∑ p ∈ antidiagonal n,
              (‖PowerSeries.coeff p.1 v‖ * r ^ p.1) * (‖PowerSeries.coeff p.2 h‖ * r ^ p.2) := by
          rw [Finset.mul_sum]
  have hshift : Summable (fun n : ℕ => ‖PowerSeries.coeff (n + 1) (convPS v h)‖ * r ^ (n + 1)) :=
    (hprod.mul_left (r / (N + 1 : ℝ))).of_nonneg_of_le
      (fun n => erNorm_term_nonneg hr.le (convPS v h) (n + 1)) hterm
  have hinEr : Summable (fun n : ℕ => ‖PowerSeries.coeff n (convPS v h)‖ * r ^ n) :=
    (summable_nat_add_iff 1).mp hshift
  refine ⟨hinEr, ?_⟩
  have htsum : erNorm r (convPS v h) =
      ∑' n : ℕ, ‖PowerSeries.coeff (n + 1) (convPS v h)‖ * r ^ (n + 1) := by
    unfold erNorm
    rw [hinEr.tsum_eq_zero_add]
    simp
  rw [htsum]
  calc
    ∑' n : ℕ, ‖PowerSeries.coeff (n + 1) (convPS v h)‖ * r ^ (n + 1)
      ≤ ∑' n : ℕ, (r / (N + 1 : ℝ)) *
          ∑ p ∈ antidiagonal n,
            (‖PowerSeries.coeff p.1 v‖ * r ^ p.1) * (‖PowerSeries.coeff p.2 h‖ * r ^ p.2) :=
        hshift.tsum_le_tsum hterm (hprod.mul_left _)
    _ = (r / (N + 1 : ℝ)) *
          ∑' n : ℕ, ∑ p ∈ antidiagonal n,
            (‖PowerSeries.coeff p.1 v‖ * r ^ p.1) * (‖PowerSeries.coeff p.2 h‖ * r ^ p.2) :=
        tsum_mul_left
    _ = (r / (N + 1 : ℝ)) * (erNorm r v * erNorm r h) := by
        rw [← heq]
        rfl
    _ = (r / (N + 1 : ℝ)) * erNorm r v * erNorm r h := by ring

/-- Hockey-stick / Chu-Vandermonde binomial identity for convolution with exp. -/
lemma sum_choose_mul_choose_antidiagonal (i j k : ℕ) :
    ∑ p ∈ antidiagonal k, Nat.choose (p.1 + i) i * Nat.choose (p.2 + j) j =
      Nat.choose (k + i + j + 1) (i + j + 1) := by
  induction j generalizing k with
  | zero =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose (a + i) i * Nat.choose (b + 0) 0)]
    simp only [add_zero, Nat.choose_zero_right, mul_one]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : k + 1 + i + 1 = (k + i + 1) + 1 := by omega
      have h2 : k + 1 + i = k + i + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ (k + i + 1) i]
      ring
  | succ j ihj =>
    induction k with
    | zero =>
      simp
    | succ k ihk =>
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => Nat.choose (a + i) i * Nat.choose (b + (j + 1)) (j + 1))]
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, zero_add, Nat.choose_self, mul_one]
      have hsplit :
          ∑ a ∈ Finset.range (k + 1),
            Nat.choose (a + i) i * Nat.choose (k + 1 - a + (j + 1)) (j + 1) =
          (∑ a ∈ Finset.range (k + 1),
            Nat.choose (a + i) i * Nat.choose (k + 1 - a + j) j) +
          (∑ a ∈ Finset.range (k + 1),
            Nat.choose (a + i) i * Nat.choose (k - a + (j + 1)) (j + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have heq1 : k + 1 - a + (j + 1) = (k - a + j + 1) + 1 := by omega
        have heq2 : k + 1 - a + j = k - a + j + 1 := by omega
        have heq3 : k - a + (j + 1) = k - a + j + 1 := by omega
        rw [heq1, heq2, heq3, Nat.choose_succ_succ]
        ring
      rw [hsplit]
      have hfirst :
          (∑ a ∈ Finset.range (k + 1),
            Nat.choose (a + i) i * Nat.choose (k + 1 - a + j) j) + Nat.choose (k + 1 + i) i =
          ∑ p ∈ antidiagonal (k + 1), Nat.choose (p.1 + i) i * Nat.choose (p.2 + j) j := by
        symm
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => Nat.choose (a + i) i * Nat.choose (b + j) j), Finset.sum_range_succ]
        simp only [Nat.sub_self, zero_add, Nat.choose_self, mul_one]
      have hsecond :
          ∑ a ∈ Finset.range (k + 1),
            Nat.choose (a + i) i * Nat.choose (k - a + (j + 1)) (j + 1) =
          ∑ p ∈ antidiagonal k,
            Nat.choose (p.1 + i) i * Nat.choose (p.2 + (j + 1)) (j + 1) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => Nat.choose (a + i) i * Nat.choose (b + (j + 1)) (j + 1))]
      calc
        (∑ a ∈ Finset.range (k + 1), Nat.choose (a + i) i * Nat.choose (k + 1 - a + j) j) +
            (∑ a ∈ Finset.range (k + 1), Nat.choose (a + i) i * Nat.choose (k - a + (j + 1)) (j + 1)) +
            Nat.choose (k + 1 + i) i
          = ((∑ a ∈ Finset.range (k + 1), Nat.choose (a + i) i * Nat.choose (k + 1 - a + j) j) +
              Nat.choose (k + 1 + i) i) +
            (∑ a ∈ Finset.range (k + 1), Nat.choose (a + i) i * Nat.choose (k - a + (j + 1)) (j + 1)) := by
              ring
        _ = Nat.choose (k + 1 + i + j + 1) (i + j + 1) +
            Nat.choose (k + i + (j + 1) + 1) (i + (j + 1) + 1) := by
              rw [hfirst, hsecond, ihj (k + 1), ihk]
        _ = Nat.choose (k + 1 + i + (j + 1) + 1) (i + (j + 1) + 1) := by
              have hA : k + 1 + i + j + 1 = k + i + j + 2 := by omega
              have hB : k + i + (j + 1) + 1 = k + i + j + 2 := by omega
              have hC : k + 1 + i + (j + 1) + 1 = (k + i + j + 2) + 1 := by omega
              have hD : i + (j + 1) + 1 = (i + j + 1) + 1 := by omega
              rw [hA, hB, hC, hD, Nat.choose_succ_succ (k + i + j + 2) (i + j + 1)]

theorem convPS_exp (c : ℂ) (u v : PowerSeries ℂ) :
    convPS (expPS c * u) (expPS c * v) = expPS c * convPS u v := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_convPS, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero]
    simp
  | succ n =>
    rw [coeff_succ_convPS, PowerSeries.coeff_mul]
    have hfacN : (Nat.factorial (n + 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    have hRHS :
        ∑ p ∈ antidiagonal (n + 1),
          PowerSeries.coeff p.1 (expPS c) * PowerSeries.coeff p.2 (convPS u v) =
        ∑ r ∈ antidiagonal n,
          ∑ q ∈ antidiagonal r.2,
            (c ^ r.1 / (Nat.factorial r.1 : ℂ)) *
              (((Nat.factorial q.1 * Nat.factorial q.2 : ℂ) / (Nat.factorial (r.2 + 1) : ℂ)) *
                PowerSeries.coeff q.1 u * PowerSeries.coeff q.2 v) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (expPS c) * PowerSeries.coeff b (convPS u v))]
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, coeff_zero_convPS, mul_zero, add_zero]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => ∑ q ∈ antidiagonal b,
          (c ^ a / (Nat.factorial a : ℂ)) *
            (((Nat.factorial q.1 * Nat.factorial q.2 : ℂ) / (Nat.factorial (b + 1) : ℂ)) *
              PowerSeries.coeff q.1 u * PowerSeries.coeff q.2 v))]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, coeff_expPS, coeff_succ_convPS, Finset.mul_sum]
    rw [hRHS]
    let T (i j : ℕ) : ℂ := PowerSeries.coeff i u * PowerSeries.coeff j v * c ^ (n - (i + j))
    have hRHS2 :
        ∑ r ∈ antidiagonal n,
          ∑ q ∈ antidiagonal r.2,
            (c ^ r.1 / (Nat.factorial r.1 : ℂ)) *
              (((Nat.factorial q.1 * Nat.factorial q.2 : ℂ) / (Nat.factorial (r.2 + 1) : ℂ)) *
                PowerSeries.coeff q.1 u * PowerSeries.coeff q.2 v) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ q ∈ antidiagonal m,
            ((Nat.factorial q.1 * Nat.factorial q.2 : ℂ) /
              ((Nat.factorial (n - m) : ℂ) * (Nat.factorial (m + 1) : ℂ))) * T q.1 q.2 := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsub : n + 1 - 1 - m = n - m := by omega
      have hsub2 : n - (n - m) = m := by omega
      rw [hsub, hsub2]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [mem_antidiagonal] at hq
      simp only [T, hq]
      ring
    have hLHS2 :
        ∑ p ∈ antidiagonal n,
          ((Nat.factorial p.1 * Nat.factorial p.2 : ℂ) / (Nat.factorial (n + 1) : ℂ)) *
            PowerSeries.coeff p.1 (expPS c * u) * PowerSeries.coeff p.2 (expPS c * v) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ q ∈ antidiagonal m,
            (((Nat.factorial q.1 * Nat.factorial q.2 : ℂ) / (Nat.factorial (n + 1) : ℂ)) *
              (∑ ab ∈ antidiagonal (n - m),
                (Nat.choose (ab.1 + q.1) q.1 : ℂ) * (Nat.choose (ab.2 + q.2) q.2 : ℂ))) *
              T q.1 q.2 := by
      have hstep1 :
          ∑ p ∈ antidiagonal n,
            ((Nat.factorial p.1 * Nat.factorial p.2 : ℂ) / (Nat.factorial (n + 1) : ℂ)) *
              PowerSeries.coeff p.1 (expPS c * u) * PowerSeries.coeff p.2 (expPS c * v) =
          ∑ p ∈ antidiagonal n,
            ∑ x ∈ antidiagonal p.1,
              ∑ y ∈ antidiagonal p.2,
                ((Nat.factorial p.1 * Nat.factorial p.2 : ℂ) / (Nat.factorial (n + 1) : ℂ)) *
                  (c ^ x.1 / (Nat.factorial x.1 : ℂ) * PowerSeries.coeff x.2 u) *
                  (c ^ y.1 / (Nat.factorial y.1 : ℂ) * PowerSeries.coeff y.2 v) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        conv_lhs =>
          arg 1
          rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [coeff_expPS, coeff_expPS]
      rw [hstep1]
      have hstep2 :
          ∑ m ∈ Finset.range (n + 1),
            ∑ q ∈ antidiagonal m,
              (((Nat.factorial q.1 * Nat.factorial q.2 : ℂ) / (Nat.factorial (n + 1) : ℂ)) *
                (∑ ab ∈ antidiagonal (n - m),
                  (Nat.choose (ab.1 + q.1) q.1 : ℂ) * (Nat.choose (ab.2 + q.2) q.2 : ℂ))) *
                T q.1 q.2 =
          ∑ m ∈ Finset.range (n + 1),
            ∑ q ∈ antidiagonal m,
              ∑ ab ∈ antidiagonal (n - m),
                ((Nat.factorial (ab.1 + q.1) * Nat.factorial (ab.2 + q.2) : ℂ) /
                  (Nat.factorial (n + 1) : ℂ)) *
                  (c ^ ab.1 / (Nat.factorial ab.1 : ℂ) * PowerSeries.coeff q.1 u) *
                  (c ^ ab.2 / (Nat.factorial ab.2 : ℂ) * PowerSeries.coeff q.2 v) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ab hab => ?_
        rw [Finset.mem_range] at hm
        rw [mem_antidiagonal] at hq hab
        have hchoose1 : (Nat.choose (ab.1 + q.1) q.1 : ℂ) * (Nat.factorial q.1 : ℂ) *
            (Nat.factorial ab.1 : ℂ) = (Nat.factorial (ab.1 + q.1) : ℂ) := by
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left q.1 ab.1)
          have hsub : ab.1 + q.1 - q.1 = ab.1 := by omega
          rw [hsub] at this
          exact_mod_cast this
        have hchoose2 : (Nat.choose (ab.2 + q.2) q.2 : ℂ) * (Nat.factorial q.2 : ℂ) *
            (Nat.factorial ab.2 : ℂ) = (Nat.factorial (ab.2 + q.2) : ℂ) := by
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left q.2 ab.2)
          have hsub : ab.2 + q.2 - q.2 = ab.2 := by omega
          rw [hsub] at this
          exact_mod_cast this
        have hfa1 : (Nat.factorial ab.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfa2 : (Nat.factorial ab.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hpow : ab.1 + ab.2 = n - (q.1 + q.2) := by omega
        dsimp only [T]
        rw [← hpow, pow_add, ← hchoose1, ← hchoose2]
        field_simp [hfa1, hfa2, hfacN]
      rw [hstep2]
      simp_rw [Finset.sum_sigma']
      refine Finset.sum_bij
        (fun z _ => ⟨z.2.1.2 + z.2.2.2, ⟨(z.2.1.2, z.2.2.2), (z.2.1.1, z.2.2.1)⟩⟩)
        (fun z hz => ?_)
        (fun z₁ hz₁ z₂ hz₂ heq => ?_)
        (fun w hw => ?_)
        (fun z hz => ?_)
      · rcases z with ⟨⟨p₁, p₂⟩, ⟨⟨a, i⟩, ⟨b, j⟩⟩⟩
        simp only [Finset.mem_sigma, mem_antidiagonal, Finset.mem_range] at hz ⊢
        rcases hz with ⟨hp, hx, hy⟩
        exact ⟨by omega, trivial, by omega⟩
      · rcases z₁ with ⟨⟨p₁, p₂⟩, ⟨⟨a₁, i₁⟩, ⟨b₁, j₁⟩⟩⟩
        rcases z₂ with ⟨⟨q₁, q₂⟩, ⟨⟨a₂, i₂⟩, ⟨b₂, j₂⟩⟩⟩
        simp only [Finset.mem_sigma, mem_antidiagonal] at hz₁ hz₂
        rcases hz₁ with ⟨_, hx₁, hy₁⟩
        rcases hz₂ with ⟨_, hx₂, hy₂⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
        rcases heq with ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        have hpq1 : p₁ = q₁ := by omega
        have hpq2 : p₂ = q₂ := by omega
        subst hpq1; subst hpq2; rfl
      · rcases w with ⟨m, ⟨⟨i, j⟩, ⟨a, b⟩⟩⟩
        simp only [Finset.mem_sigma, mem_antidiagonal, Finset.mem_range] at hw
        rcases hw with ⟨hm, hq, hab⟩
        refine ⟨⟨(a + i, b + j), ⟨(a, i), (b, j)⟩⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, mem_antidiagonal]
          exact ⟨by omega, trivial, trivial⟩
        · subst hq
          rfl
      · rcases z with ⟨⟨p₁, p₂⟩, ⟨⟨a, i⟩, ⟨b, j⟩⟩⟩
        simp only [Finset.mem_sigma, mem_antidiagonal] at hz
        rcases hz with ⟨_, hx, hy⟩
        dsimp only
        rw [hx, hy]
    rw [hRHS2, hLHS2]
    refine Finset.sum_congr rfl fun m hm => ?_
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_range] at hm
    rw [mem_antidiagonal] at hq
    have hcvNat := sum_choose_mul_choose_antidiagonal q.1 q.2 (n - m)
    have hcv : (∑ ab ∈ antidiagonal (n - m),
        (Nat.choose (ab.1 + q.1) q.1 : ℂ) * (Nat.choose (ab.2 + q.2) q.2 : ℂ)) =
        (Nat.choose (n + 1) (m + 1) : ℂ) := by
      have h1 : n - m + q.1 + q.2 + 1 = n + 1 := by omega
      have h2 : q.1 + q.2 + 1 = m + 1 := by omega
      rw [← h1, ← h2]
      exact_mod_cast hcvNat
    rw [hcv]
    have hchooseN : (Nat.choose (n + 1) (m + 1) : ℂ) * (Nat.factorial (m + 1) : ℂ) *
        (Nat.factorial (n - m) : ℂ) = (Nat.factorial (n + 1) : ℂ) := by
      have hle : m + 1 ≤ n + 1 := by omega
      have hsub : n + 1 - (m + 1) = n - m := by omega
      have := Nat.choose_mul_factorial_mul_factorial hle
      rw [hsub] at this
      exact_mod_cast this
    have hfm : (Nat.factorial (m + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfnm : (Nat.factorial (n - m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcn : (Nat.choose (n + 1) (m + 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [← hchooseN]
    field_simp [hfm, hfnm, hcn]

/-- The formal Borel transform. -/
noncomputable def bor (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) f / (Nat.factorial n : ℂ))

/-- The formal inverse Borel transform (with zero constant term). -/
noncomputable def borInv (h : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    match n with
    | 0 => 0
    | k + 1 => (Nat.factorial k : ℂ) * PowerSeries.coeff k h

@[simp]
lemma coeff_bor (f : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (bor f) = PowerSeries.coeff (n + 1) f / (Nat.factorial n : ℂ) :=
  PowerSeries.coeff_mk n _

@[simp]
lemma coeff_zero_borInv (h : PowerSeries ℂ) :
    PowerSeries.coeff 0 (borInv h) = 0 :=
  PowerSeries.coeff_mk 0 _

@[simp]
lemma constantCoeff_borInv (h : PowerSeries ℂ) :
    PowerSeries.constantCoeff (borInv h) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact coeff_zero_borInv h

@[simp]
lemma coeff_succ_borInv (h : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (borInv h) = (Nat.factorial n : ℂ) * PowerSeries.coeff n h :=
  PowerSeries.coeff_mk (n + 1) _

@[simp]
lemma bor_borInv (h : PowerSeries ℂ) : bor (borInv h) = h := by
  ext n
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [hfac]

lemma borInv_bor {f : PowerSeries ℂ} (hf : PowerSeries.coeff 0 f = 0) :
    borInv (bor f) = f := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff] at hf ⊢; exact hf.symm
  | succ n =>
    have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [mul_div_cancel₀ _ hfac]

lemma C_coeff_zero_add_borInv_bor (f : PowerSeries ℂ) :
    PowerSeries.C (PowerSeries.coeff 0 f) + borInv (bor f) = f := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [mul_div_cancel₀ _ hfac]

lemma eq_of_coeff_zero_and_bor {f g : PowerSeries ℂ}
    (h0 : PowerSeries.coeff 0 f = PowerSeries.coeff 0 g) (hb : bor f = bor g) : f = g := by
  rw [← C_coeff_zero_add_borInv_bor f, ← C_coeff_zero_add_borInv_bor g, h0, hb]

@[simp]
lemma bor_zero : bor 0 = 0 := by
  ext n; simp

@[simp]
lemma bor_one : bor 1 = 0 := by
  ext n; simp [PowerSeries.coeff_one]

@[simp]
lemma bor_C (a : ℂ) : bor (PowerSeries.C a) = 0 := by
  ext n; simp

@[simp]
lemma bor_X : bor PowerSeries.X = 1 := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_X, PowerSeries.coeff_one]
  | succ n => simp [PowerSeries.coeff_X, PowerSeries.coeff_one]

lemma bor_add (f g : PowerSeries ℂ) : bor (f + g) = bor f + bor g := by
  ext n; simp [add_div]

lemma bor_neg (f : PowerSeries ℂ) : bor (-f) = -bor f := by
  ext n; simp [neg_div]

lemma bor_sub (f g : PowerSeries ℂ) : bor (f - g) = bor f - bor g := by
  ext n; simp [sub_div]

lemma bor_smul (a : ℂ) (f : PowerSeries ℂ) : bor (a • f) = a • bor f := by
  ext n; simp [mul_div_assoc]

lemma bor_C_mul (a : ℂ) (f : PowerSeries ℂ) : bor (PowerSeries.C a * f) = a • bor f := by
  ext n; simp [PowerSeries.coeff_C_mul, mul_div_assoc]

@[simp]
lemma borInv_zero : borInv 0 = 0 := by
  ext n; cases n <;> simp

@[simp]
lemma borInv_one : borInv 1 = PowerSeries.X := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_X]
  | succ n =>
    cases n <;> simp [PowerSeries.coeff_X, PowerSeries.coeff_one]

lemma borInv_add (u v : PowerSeries ℂ) : borInv (u + v) = borInv u + borInv v := by
  ext n; cases n <;> simp [mul_add]

lemma borInv_neg (u : PowerSeries ℂ) : borInv (-u) = -borInv u := by
  ext n; cases n <;> simp

lemma borInv_sub (u v : PowerSeries ℂ) : borInv (u - v) = borInv u - borInv v := by
  ext n; cases n <;> simp [mul_sub]

lemma borInv_smul (a : ℂ) (u : PowerSeries ℂ) : borInv (a • u) = a • borInv u := by
  ext n; cases n <;> simp [mul_left_comm]

theorem bor_mul {f g : PowerSeries ℂ}
    (hf : PowerSeries.coeff 0 f = 0) (hg : PowerSeries.coeff 0 g = 0) :
    bor (f * g) = convPS (bor f) (bor g) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_bor, coeff_zero_convPS, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g)]
    simp [Finset.sum_range_succ, hf, hg]
  | succ n =>
    rw [coeff_bor, coeff_succ_convPS, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g)]
    rw [Finset.sum_range_succ, Nat.sub_self, hg, mul_zero, add_zero]
    rw [Finset.sum_range_succ', Nat.sub_zero, hf, zero_mul, add_zero]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((Nat.factorial i * Nat.factorial j : ℂ) / (Nat.factorial (n + 1) : ℂ)) *
        PowerSeries.coeff i (bor f) * PowerSeries.coeff j (bor g))]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 2 - (k + 1) = (n - k) + 1 := by omega
    rw [hsub, coeff_bor, coeff_bor]
    have hkf : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnkf : (Nat.factorial (n - k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hnf : (Nat.factorial (n + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    field_simp [hkf, hnkf, hnf]

lemma bor_mul_general (f g : PowerSeries ℂ) :
    bor (f * g) =
      (PowerSeries.coeff 0 f) • bor g +
      (PowerSeries.coeff 0 g) • bor f +
      convPS (bor f) (bor g) := by
  let f₀ := PowerSeries.coeff 0 f
  let g₀ := PowerSeries.coeff 0 g
  let f₁ := borInv (bor f)
  let g₁ := borInv (bor g)
  have hf : f = PowerSeries.C f₀ + f₁ := (C_coeff_zero_add_borInv_bor f).symm
  have hg : g = PowerSeries.C g₀ + g₁ := (C_coeff_zero_add_borInv_bor g).symm
  have hfg : f * g = PowerSeries.C (f₀ * g₀) + PowerSeries.C f₀ * g₁ +
      PowerSeries.C g₀ * f₁ + f₁ * g₁ := by
    rw [hf, hg, map_mul]
    ring
  rw [hfg, bor_add, bor_add, bor_add, bor_C, zero_add, bor_C_mul, bor_C_mul,
    bor_mul (coeff_zero_borInv _) (coeff_zero_borInv _)]
  simp [f₁, g₁, f₀, g₀]

/-- The coefficient subalgebra B of PowerSeries ℂ defined via the Borel transform. -/
noncomputable def B : Subalgebra ℂ (PowerSeries ℂ) :=
  { carrier := { f : PowerSeries ℂ | InOD (bor f) }
    mul_mem' := by
      intro f g hf hg
      change InOD (bor (f * g))
      rw [bor_mul_general]
      refine inOD_add (inOD_add (inOD_smul _ hg) (inOD_smul _ hf)) ?_
      intro r hr0 hr1
      exact (convPS_bound hr0 0 (hf r hr0 hr1) (hg r hr0 hr1) (fun k hk => absurd hk (Nat.not_lt_zero k))).1
    one_mem' := by
      change InOD (bor 1)
      rw [bor_one]
      exact inOD_zero
    , add_mem' := by
      intro f g hf hg
      change InOD (bor (f + g))
      rw [bor_add]
      exact inOD_add hf hg
    zero_mem' := by
      change InOD (bor 0)
      rw [bor_zero]
      exact inOD_zero
    algebraMap_mem' := by
      intro a
      change InOD (bor (PowerSeries.C a))
      rw [bor_C]
      exact inOD_zero }

/-- The uniformizer t = X viewed as an element of B. -/
noncomputable def tB : B :=
  ⟨PowerSeries.X, by
    change InOD (bor PowerSeries.X)
    rw [bor_X]
    exact inOD_one⟩

@[simp]
lemma coe_tB : (tB : PowerSeries ℂ) = PowerSeries.X := rfl

/-! ### Section 2: Automorphisms sigmaPS, sigmaB, epsPS, epsB -/

/-- Underlying function of sigmaPS c defined via the Borel transform. -/
noncomputable def sigmaPSFun (c : ℂ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.C (PowerSeries.coeff 0 f) + borInv (expPS c * bor f)

@[simp]
lemma coeff_zero_sigmaPSFun (c : ℂ) (f : PowerSeries ℂ) :
    PowerSeries.coeff 0 (sigmaPSFun c f) = PowerSeries.coeff 0 f := by
  simp [sigmaPSFun]

@[simp]
lemma constantCoeff_sigmaPSFun (c : ℂ) (f : PowerSeries ℂ) :
    PowerSeries.constantCoeff (sigmaPSFun c f) = PowerSeries.constantCoeff f := by
  simp [sigmaPSFun]

@[simp]
lemma bor_sigmaPSFun (c : ℂ) (f : PowerSeries ℂ) :
    bor (sigmaPSFun c f) = expPS c * bor f := by
  simp [sigmaPSFun, bor_add]

lemma sigmaPSFun_add (c : ℂ) (f g : PowerSeries ℂ) :
    sigmaPSFun c (f + g) = sigmaPSFun c f + sigmaPSFun c g := by
  apply eq_of_coeff_zero_and_bor
  · simp
  · simp [bor_add, mul_add]

lemma sigmaPSFun_mul (c : ℂ) (f g : PowerSeries ℂ) :
    sigmaPSFun c (f * g) = sigmaPSFun c f * sigmaPSFun c g := by
  apply eq_of_coeff_zero_and_bor
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [bor_sigmaPSFun, bor_mul_general, bor_mul_general, coeff_zero_sigmaPSFun,
      coeff_zero_sigmaPSFun, bor_sigmaPSFun, bor_sigmaPSFun, convPS_exp]
    simp only [mul_add, Algebra.mul_smul_comm]

lemma sigmaPSFun_C (c a : ℂ) : sigmaPSFun c (PowerSeries.C a) = PowerSeries.C a := by
  apply eq_of_coeff_zero_and_bor
  · simp
  · simp

lemma sigmaPSFun_comp (c d : ℂ) (f : PowerSeries ℂ) :
    sigmaPSFun c (sigmaPSFun d f) = sigmaPSFun (c + d) f := by
  apply eq_of_coeff_zero_and_bor
  · simp
  · simp [← mul_assoc, expPS_mul]

lemma sigmaPSFun_zero (f : PowerSeries ℂ) : sigmaPSFun 0 f = f := by
  apply eq_of_coeff_zero_and_bor
  · simp
  · simp [expPS_zero]

/-- The continuous algebra automorphism sigma_c of PowerSeries ℂ. -/
noncomputable def sigmaPS (c : ℂ) : PowerSeries ℂ ≃ₐ[ℂ] PowerSeries ℂ where
  toFun := sigmaPSFun c
  invFun := sigmaPSFun (-c)
  left_inv f := by rw [sigmaPSFun_comp, neg_add_cancel, sigmaPSFun_zero]
  right_inv f := by rw [sigmaPSFun_comp, add_neg_cancel, sigmaPSFun_zero]
  map_mul' := sigmaPSFun_mul c
  map_add' := sigmaPSFun_add c
  commutes' := sigmaPSFun_C c

@[simp]
lemma bor_sigmaPS (c : ℂ) (f : PowerSeries ℂ) :
    bor (sigmaPS c f) = expPS c * bor f :=
  bor_sigmaPSFun c f

@[simp]
lemma coeff_zero_sigmaPS (c : ℂ) (f : PowerSeries ℂ) :
    PowerSeries.coeff 0 (sigmaPS c f) = PowerSeries.coeff 0 f :=
  coeff_zero_sigmaPSFun c f

@[simp]
lemma constantCoeff_sigmaPS (c : ℂ) (f : PowerSeries ℂ) :
    PowerSeries.constantCoeff (sigmaPS c f) = PowerSeries.constantCoeff f :=
  constantCoeff_sigmaPSFun c f

theorem sigmaPS_comp (c d : ℂ) (f : PowerSeries ℂ) :
    sigmaPS c (sigmaPS d f) = sigmaPS (c + d) f :=
  sigmaPSFun_comp c d f

theorem sigmaPS_zero : sigmaPS 0 = AlgEquiv.refl :=
  AlgEquiv.ext fun f => sigmaPSFun_zero f

lemma coeff_sigmaPS_X (c : ℂ) (n : ℕ) :
    PowerSeries.coeff n (sigmaPS c PowerSeries.X) =
      match n with
      | 0 => 0
      | k + 1 => c ^ k := by
  cases n with
  | zero => simp
  | succ k =>
    have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hb : PowerSeries.coeff k (bor (sigmaPS c PowerSeries.X)) =
        c ^ k / (Nat.factorial k : ℂ) := by
      rw [bor_sigmaPS, bor_X, mul_one, coeff_expPS]
    rw [coeff_bor] at hb
    calc
      PowerSeries.coeff (k + 1) (sigmaPS c PowerSeries.X)
        = (PowerSeries.coeff (k + 1) (sigmaPS c PowerSeries.X) / (Nat.factorial k : ℂ)) *
            (Nat.factorial k : ℂ) := (div_mul_cancel₀ _ hfac).symm
      _ = (c ^ k / (Nat.factorial k : ℂ)) * (Nat.factorial k : ℂ) := by rw [hb]
      _ = c ^ k := div_mul_cancel₀ _ hfac

theorem sigmaPS_X (c : ℂ) :
    sigmaPS c PowerSeries.X * (1 - PowerSeries.C c * PowerSeries.X) = PowerSeries.X := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_X]
  have hmul : PowerSeries.coeff n (sigmaPS c PowerSeries.X * (PowerSeries.C c * PowerSeries.X)) =
      match n with
      | 0 => 0
      | k + 1 => c * PowerSeries.coeff k (sigmaPS c PowerSeries.X) := by
    have hassoc : sigmaPS c PowerSeries.X * (PowerSeries.C c * PowerSeries.X) =
        PowerSeries.C c * (PowerSeries.X * sigmaPS c PowerSeries.X) := by ring
    rw [hassoc, PowerSeries.coeff_C_mul]
    cases n with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ k => simp [PowerSeries.coeff_succ_X_mul]
  cases n with
  | zero => simp [hmul, coeff_sigmaPS_X]
  | succ n =>
    cases n with
    | zero => simp [hmul, coeff_sigmaPS_X]
    | succ k =>
      rw [hmul]
      dsimp only
      rw [coeff_sigmaPS_X, coeff_sigmaPS_X]
      simp [pow_succ']

theorem sigmaPS_mem_B (c : ℂ) {f : PowerSeries ℂ} (hf : f ∈ B) : sigmaPS c f ∈ B := by
  change InOD (bor (sigmaPS c f))
  rw [bor_sigmaPS]
  exact inOD_mul (expPS_inOD c) hf

theorem sigmaPS_fix_eq_const (c : ℂ) (hc : c ≠ 0) (f : PowerSeries ℂ)
    (h : sigmaPS c f = f) : ∃ a : ℂ, f = PowerSeries.C a := by
  have hbor : expPS c * bor f = bor f := by
    rw [← bor_sigmaPS c f, h]
  have hbor0 : bor f = 0 := by
    by_contra hne
    have hex : ∃ n : ℕ, PowerSeries.coeff n (bor f) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (PowerSeries.ext fun n => by simpa using hall n)
    classical
    let k := Nat.find hex
    have hk : PowerSeries.coeff k (bor f) ≠ 0 := Nat.find_spec hex
    have hlt : ∀ j < k, PowerSeries.coeff j (bor f) = 0 := fun j hj =>
      Classical.not_not.mp (Nat.find_min hex hj)
    have hc1 := congrArg (PowerSeries.coeff (k + 1)) hbor
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (expPS c) * PowerSeries.coeff j (bor f))] at hc1
    rw [Finset.sum_range_succ'] at hc1
    have hrest : ∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff (i + 1) (expPS c) * PowerSeries.coeff (k + 1 - (i + 1)) (bor f) =
        c * PowerSeries.coeff k (bor f) := by
      rw [Finset.sum_range_succ']
      have hzeros : ∑ i ∈ Finset.range k,
          PowerSeries.coeff (i + 1 + 1) (expPS c) *
            PowerSeries.coeff (k + 1 - (i + 1 + 1)) (bor f) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hlt' : k + 1 - (i + 1 + 1) < k := by
          have := Finset.mem_range.mp hi
          omega
        rw [hlt _ hlt', mul_zero]
      rw [hzeros, zero_add]
      simp [coeff_expPS]
    rw [hrest] at hc1
    simp only [Nat.sub_zero, coeff_expPS, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_mul] at hc1
    have hck : c * PowerSeries.coeff k (bor f) = 0 := by
      linear_combination hc1
    exact (mul_ne_zero hc hk) hck
  refine ⟨PowerSeries.coeff 0 f, ?_⟩
  apply eq_of_coeff_zero_and_bor
  · simp
  · rw [hbor0, bor_C]

/-- The automorphism sigma_c restricted to B. -/
noncomputable def sigmaB (c : ℂ) : B ≃ₐ[ℂ] B where
  toFun f := ⟨sigmaPS c f.1, sigmaPS_mem_B c f.2⟩
  invFun f := ⟨sigmaPS (-c) f.1, sigmaPS_mem_B (-c) f.2⟩
  left_inv f := by
    ext : 1
    exact (sigmaPS_comp (-c) c f.1).trans (by rw [neg_add_cancel, sigmaPS_zero]; rfl)
  right_inv f := by
    ext : 1
    exact (sigmaPS_comp c (-c) f.1).trans (by rw [add_neg_cancel, sigmaPS_zero]; rfl)
  map_mul' f g := by ext : 1; exact map_mul (sigmaPS c) f.1 g.1
  map_add' f g := by ext : 1; exact map_add (sigmaPS c) f.1 g.1
  commutes' a := by ext : 1; exact (sigmaPS c).commutes a

@[simp]
lemma coe_sigmaB (c : ℂ) (f : B) : ((sigmaB c f : B) : PowerSeries ℂ) = sigmaPS c f.1 := rfl

theorem sigmaB_comp (c d : ℂ) (f : B) : sigmaB c (sigmaB d f) = sigmaB (c + d) f := by
  ext : 1
  exact sigmaPS_comp c d f.1

theorem sigmaB_zero : sigmaB 0 = AlgEquiv.refl := by
  ext f : 2
  change sigmaPS 0 f.1 = f.1
  rw [sigmaPS_zero]
  rfl

theorem sigmaB_tB (c : ℂ) : sigmaB c tB * (1 - algebraMap ℂ B c * tB) = tB := by
  ext : 1
  exact sigmaPS_X c

theorem isUnit_one_sub_c_tB (c : ℂ) : IsUnit (1 - algebraMap ℂ B c * tB) := by
  rw [isUnit_iff_exists_inv]
  refine ⟨1 + algebraMap ℂ B c * sigmaB c tB, ?_⟩
  have h := sigmaB_tB c
  calc
    (1 - algebraMap ℂ B c * tB) * (1 + algebraMap ℂ B c * sigmaB c tB)
      = 1 - algebraMap ℂ B c * tB + algebraMap ℂ B c * (sigmaB c tB * (1 - algebraMap ℂ B c * tB)) := by
          ring
    _ = 1 - algebraMap ℂ B c * tB + algebraMap ℂ B c * tB := by rw [h]
    _ = 1 := by ring

/-- Underlying map of the sign involution epsPS sending coeff n f to (-1)^n * coeff n f. -/
noncomputable def epsPSFun (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => (-1 : ℂ) ^ n * PowerSeries.coeff n f)

@[simp]
lemma coeff_epsPSFun (f : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (epsPSFun f) = (-1 : ℂ) ^ n * PowerSeries.coeff n f :=
  PowerSeries.coeff_mk n _

lemma epsPSFun_invol (f : PowerSeries ℂ) : epsPSFun (epsPSFun f) = f := by
  ext n
  simp [← mul_assoc, ← mul_pow]

lemma epsPSFun_add (f g : PowerSeries ℂ) : epsPSFun (f + g) = epsPSFun f + epsPSFun g := by
  ext n
  simp [mul_add]

lemma epsPSFun_mul (f g : PowerSeries ℂ) : epsPSFun (f * g) = epsPSFun f * epsPSFun g := by
  ext n
  rw [coeff_epsPSFun, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [coeff_epsPSFun, coeff_epsPSFun, ← hp, pow_add]
  ring

lemma epsPSFun_C (a : ℂ) : epsPSFun (PowerSeries.C a) = PowerSeries.C a := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp

/-- The sign-flip automorphism epsPS of PowerSeries ℂ. -/
noncomputable def epsPS : PowerSeries ℂ ≃ₐ[ℂ] PowerSeries ℂ where
  toFun := epsPSFun
  invFun := epsPSFun
  left_inv := epsPSFun_invol
  right_inv := epsPSFun_invol
  map_mul' := epsPSFun_mul
  map_add' := epsPSFun_add
  commutes' := epsPSFun_C

@[simp]
lemma coeff_epsPS (f : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (epsPS f) = (-1 : ℂ) ^ n * PowerSeries.coeff n f :=
  coeff_epsPSFun f n

lemma epsPS_epsPS (f : PowerSeries ℂ) : epsPS (epsPS f) = f :=
  epsPSFun_invol f

lemma bor_epsPS (f : PowerSeries ℂ) : bor (epsPS f) = -epsPS (bor f) := by
  ext n
  rw [coeff_bor, coeff_epsPS, map_neg, coeff_epsPS, coeff_bor, pow_succ]
  ring

lemma epsPS_expPS (c : ℂ) : epsPS (expPS c) = expPS (-c) := by
  ext n
  rw [coeff_epsPS, coeff_expPS, coeff_expPS, neg_pow]
  ring

lemma epsPS_mem_B {f : PowerSeries ℂ} (hf : f ∈ B) : epsPS f ∈ B := by
  change InOD (bor (epsPS f))
  intro r hr0 hr1
  have heq : (fun n : ℕ => ‖PowerSeries.coeff n (bor (epsPS f))‖ * r ^ n) =
      fun n : ℕ => ‖PowerSeries.coeff n (bor f)‖ * r ^ n := by
    ext n
    rw [bor_epsPS, map_neg, norm_neg, coeff_epsPS, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
  rw [InEr, heq]
  exact hf r hr0 hr1

/-- The sign-flip automorphism epsB of B. -/
noncomputable def epsB : B ≃ₐ[ℂ] B where
  toFun f := ⟨epsPS f.1, epsPS_mem_B f.2⟩
  invFun f := ⟨epsPS f.1, epsPS_mem_B f.2⟩
  left_inv f := by ext : 1; exact epsPS_epsPS f.1
  right_inv f := by ext : 1; exact epsPS_epsPS f.1
  map_mul' f g := by ext : 1; exact map_mul epsPS f.1 g.1
  map_add' f g := by ext : 1; exact map_add epsPS f.1 g.1
  commutes' a := by ext : 1; exact epsPS.commutes a

@[simp]
lemma coe_epsB (f : B) : ((epsB f : B) : PowerSeries ℂ) = epsPS f.1 := rfl

theorem epsB_tB : epsB tB = -tB := by
  ext n
  change PowerSeries.coeff n (epsPS PowerSeries.X) = PowerSeries.coeff n (-PowerSeries.X)
  cases n with
  | zero => simp [PowerSeries.coeff_X]
  | succ n =>
    cases n with
    | zero => simp [PowerSeries.coeff_X]
    | succ k => simp [PowerSeries.coeff_X]

theorem epsB_epsB (f : B) : epsB (epsB f) = f := by
  ext : 1
  exact epsPS_epsPS f.1

theorem epsB_sigmaB (c : ℂ) (f : B) : epsB (sigmaB c (epsB f)) = sigmaB (-c) f := by
  ext : 1
  change epsPS (sigmaPS c (epsPS f.1)) = sigmaPS (-c) f.1
  apply eq_of_coeff_zero_and_bor
  · simp
  · rw [bor_epsPS, bor_sigmaPS, bor_epsPS, mul_neg, map_neg, map_mul, epsPS_expPS,
      epsPS_epsPS, neg_neg, bor_sigmaPS]

/-! ### Section 3: Tonelli / series convergence in E_r and Lemma 3.1 (DVR structure of B) -/

/-- Tonelli theorem for double sums of nonnegative real numbers. -/
lemma tonelli_nonneg {f : ℕ → ℕ → ℝ} (h0 : ∀ k n, 0 ≤ f k n)
    (hf : ∀ k, Summable (f k)) (hsum : Summable (fun k => ∑' n, f k n)) :
    (∀ n, Summable (fun k => f k n)) ∧
    Summable (fun n => ∑' k, f k n) ∧
    (∑' n, ∑' k, f k n) = ∑' k, ∑' n, f k n := by
  have hcol : ∀ n, Summable (fun k => f k n) := by
    intro n
    refine hsum.of_nonneg_of_le (fun k => h0 k n) (fun k => ?_)
    exact (hf k).le_tsum n (fun m _ => h0 k m)
  let g : ℕ → ℕ → NNReal := fun k n => ⟨f k n, h0 k n⟩
  have hg_row : ∀ k, Summable (g k) := fun k => NNReal.summable_coe.mp (hf k)
  have hg_col : ∀ n, Summable (fun k => g k n) := fun n => NNReal.summable_coe.mp (hcol n)
  have hg_sum : Summable (fun k => ∑' n, g k n) := by
    rw [← NNReal.summable_coe]
    convert hsum using 1
    ext k
    exact NNReal.coe_tsum (f := g k)
  have hcomm : (∑' n : ℕ, ((∑' k : ℕ, g k n : NNReal) : ENNReal)) =
      ((∑' k : ℕ, ∑' n : ℕ, g k n : NNReal) : ENNReal) := by
    calc
      ∑' n : ℕ, ((∑' k : ℕ, g k n : NNReal) : ENNReal)
        = ∑' n : ℕ, ∑' k : ℕ, (g k n : ENNReal) := by
            congr 1; ext n; exact ENNReal.coe_tsum (hg_col n)
      _ = ∑' k : ℕ, ∑' n : ℕ, (g k n : ENNReal) := tsum_comm
      _ = ∑' k : ℕ, ((∑' n : ℕ, g k n : NNReal) : ENNReal) := by
            congr 1; ext k; exact (ENNReal.coe_tsum (hg_row k)).symm
      _ = ((∑' k : ℕ, ∑' n : ℕ, g k n : NNReal) : ENNReal) :=
            (ENNReal.coe_tsum hg_sum).symm
  have hne_top : (∑' n : ℕ, ((∑' k : ℕ, g k n : NNReal) : ENNReal)) ≠ ⊤ := by
    rw [hcomm]
    exact ENNReal.coe_ne_top
  have hnn_sum : Summable (fun n : ℕ => ∑' k : ℕ, g k n) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top
  have hreal_sum : Summable (fun n : ℕ => ∑' k : ℕ, f k n) := by
    have := NNReal.summable_coe.mpr hnn_sum
    convert this using 1
    ext n
    exact (NNReal.coe_tsum (f := fun k => g k n)).symm
  have heq_nn : (∑' n : ℕ, ∑' k : ℕ, g k n) = ∑' k : ℕ, ∑' n : ℕ, g k n := by
    apply ENNReal.coe_injective
    rw [ENNReal.coe_tsum hnn_sum, hcomm]
  have heq : (∑' n : ℕ, ∑' k : ℕ, f k n) = ∑' k : ℕ, ∑' n : ℕ, f k n := by
    have := congrArg (fun x : NNReal => (x : ℝ)) heq_nn
    simp_rw [NNReal.coe_tsum] at this
    exact this
  exact ⟨hcol, hreal_sum, heq⟩

/-- Coefficientwise infinite sum of a sequence of formal power series. -/
noncomputable def tsumPS (u : ℕ → PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => ∑' k : ℕ, PowerSeries.coeff n (u k))

@[simp]
lemma coeff_tsumPS (u : ℕ → PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (tsumPS u) = ∑' k : ℕ, PowerSeries.coeff n (u k) :=
  PowerSeries.coeff_mk n _

lemma tsumPS_coeff_summable {r : ℝ} (hr : 0 < r) {u : ℕ → PowerSeries ℂ}
    (hu : ∀ k, InEr r (u k)) (hsum : Summable (fun k => erNorm r (u k))) (n : ℕ) :
    Summable (fun k => PowerSeries.coeff n (u k)) := by
  have hnorm : Summable (fun k => ‖PowerSeries.coeff n (u k)‖ * r ^ n) := by
    refine hsum.of_nonneg_of_le (fun k => erNorm_term_nonneg hr.le (u k) n) (fun k => ?_)
    exact (hu k).le_tsum n (fun m _ => erNorm_term_nonneg hr.le (u k) m)
  have hnorm' : Summable (fun k => ‖PowerSeries.coeff n (u k)‖) := by
    have hmul := hnorm.mul_right ((r ^ n)⁻¹)
    convert hmul using 1
    ext k
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
    field_simp [hrn]
  exact hnorm'.of_norm

lemma tsumPS_inEr {r : ℝ} (hr : 0 < r) {u : ℕ → PowerSeries ℂ}
    (hu : ∀ k, InEr r (u k)) (hsum : Summable (fun k => erNorm r (u k))) :
    InEr r (tsumPS u) ∧ erNorm r (tsumPS u) ≤ ∑' k : ℕ, erNorm r (u k) := by
  have hton := tonelli_nonneg
    (f := fun k n => ‖PowerSeries.coeff n (u k)‖ * r ^ n)
    (fun k n => erNorm_term_nonneg hr.le (u k) n) hu hsum
  have hterm : ∀ n : ℕ, ‖PowerSeries.coeff n (tsumPS u)‖ * r ^ n ≤
      ∑' k : ℕ, ‖PowerSeries.coeff n (u k)‖ * r ^ n := by
    intro n
    rw [coeff_tsumPS]
    have hnsum : Summable (fun k => ‖PowerSeries.coeff n (u k)‖) := by
      have hmul := (hton.1 n).mul_right ((r ^ n)⁻¹)
      convert hmul using 1
      ext k
      have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
      field_simp [hrn]
    calc
      ‖∑' k : ℕ, PowerSeries.coeff n (u k)‖ * r ^ n
        ≤ (∑' k : ℕ, ‖PowerSeries.coeff n (u k)‖) * r ^ n :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hnsum) (pow_nonneg hr.le n)
      _ = ∑' k : ℕ, ‖PowerSeries.coeff n (u k)‖ * r ^ n := tsum_mul_right.symm
  have hinEr : InEr r (tsumPS u) :=
    hton.2.1.of_nonneg_of_le (erNorm_term_nonneg hr.le (tsumPS u)) hterm
  refine ⟨hinEr, ?_⟩
  unfold erNorm
  calc
    ∑' n : ℕ, ‖PowerSeries.coeff n (tsumPS u)‖ * r ^ n
      ≤ ∑' n : ℕ, ∑' k : ℕ, ‖PowerSeries.coeff n (u k)‖ * r ^ n :=
        hinEr.tsum_le_tsum hterm hton.2.1
    _ = ∑' k : ℕ, ∑' n : ℕ, ‖PowerSeries.coeff n (u k)‖ * r ^ n := hton.2.2

lemma tsumPS_sub_finset_sum_bound {r : ℝ} (hr : 0 < r) {u : ℕ → PowerSeries ℂ}
    (hu : ∀ k, InEr r (u k)) (hsum : Summable (fun k => erNorm r (u k))) (M : ℕ) :
    erNorm r (tsumPS u - ∑ k ∈ Finset.range M, u k) ≤
      ∑' k : ℕ, erNorm r (u (k + M)) := by
  have hshift_eq : tsumPS u - ∑ k ∈ Finset.range M, u k = tsumPS (fun k => u (k + M)) := by
    ext n
    rw [map_sub, map_sum, coeff_tsumPS, coeff_tsumPS]
    have hs := tsumPS_coeff_summable hr hu hsum n
    have hsplit := hs.sum_add_tsum_nat_add M
    exact sub_eq_of_eq_add' hsplit.symm
  rw [hshift_eq]
  have hsum_shift : Summable (fun k => erNorm r (u (k + M))) :=
    (summable_nat_add_iff M).mpr hsum
  exact (tsumPS_inEr hr (fun k => hu (k + M)) hsum_shift).2

/-- Iterated convolution powers h^{*(n+1)}. -/
noncomputable def convPow (h : PowerSeries ℂ) : ℕ → PowerSeries ℂ
  | 0 => h
  | n + 1 => convPS h (convPow h n)

lemma convPow_vanish (h : PowerSeries ℂ) (n : ℕ) :
    ∀ k < n, PowerSeries.coeff k (convPow h n) = 0 := by
  induction n with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro k hk
    cases k with
    | zero => exact coeff_zero_convPS _ _
    | succ m =>
      rw [convPow, coeff_succ_convPS]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [mem_antidiagonal] at hp
      have hlt : p.2 < n := by omega
      rw [ih p.2 hlt, mul_zero]

lemma convPow_bound {r : ℝ} (hr : 0 < r) {h : PowerSeries ℂ} (hh : InEr r h) (n : ℕ) :
    InEr r (convPow h n) ∧
      erNorm r (convPow h n) ≤ (r ^ n * erNorm r h ^ (n + 1)) / (Nat.factorial n : ℝ) := by
  induction n with
  | zero =>
    refine ⟨hh, ?_⟩
    simp [convPow]
  | succ n ih =>
    have hb := convPS_bound hr n hh ih.1 (convPow_vanish h n)
    refine ⟨hb.1, ?_⟩
    have hstep := hb.2
    have hnonneg : 0 ≤ (r / (n + 1 : ℝ)) * erNorm r h := by
      have := erNorm_nonneg hr.le h
      positivity
    calc
      erNorm r (convPow h (n + 1))
        ≤ (r / (n + 1 : ℝ)) * erNorm r h * erNorm r (convPow h n) := hstep
      _ ≤ (r / (n + 1 : ℝ)) * erNorm r h *
            ((r ^ n * erNorm r h ^ (n + 1)) / (Nat.factorial n : ℝ)) :=
          mul_le_mul_of_nonneg_left ih.2 hnonneg
      _ = (r ^ (n + 1) * erNorm r h ^ (n + 1 + 1)) / (Nat.factorial (n + 1) : ℝ) := by
          rw [Nat.factorial_succ, pow_succ, pow_succ]
          push_cast
          have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hfn, hn1]
          ring

theorem B_inv_one_sub {f : B} (hf : PowerSeries.coeff 0 (f : PowerSeries ℂ) = 0) :
    ∃ g : B, (1 - f) * g = 1 := by
  let h : PowerSeries ℂ := bor (f : PowerSeries ℂ)
  let H : PowerSeries ℂ := tsumPS (convPow h)
  have hH_inOD : InOD H := by
    intro r hr0 hr1
    have hh : InEr r h := f.2 r hr0 hr1
    have hconv : ∀ n, InEr r (convPow h n) := fun n => (convPow_bound hr0 hh n).1
    have hsum : Summable (fun n : ℕ => erNorm r (convPow h n)) := by
      have hexp : Summable (fun n : ℕ => erNorm r h * ((r * erNorm r h) ^ n / (Nat.factorial n : ℝ))) :=
        (Real.summable_pow_div_factorial (r * erNorm r h)).mul_left (erNorm r h)
      refine hexp.of_nonneg_of_le (fun n => erNorm_nonneg hr0.le _) (fun n => ?_)
      have hb := (convPow_bound hr0 hh n).2
      calc
        erNorm r (convPow h n)
          ≤ (r ^ n * erNorm r h ^ (n + 1)) / (Nat.factorial n : ℝ) := hb
        _ = erNorm r h * ((r * erNorm r h) ^ n / (Nat.factorial n : ℝ)) := by
            rw [mul_pow, pow_succ]
            ring
    exact (tsumPS_inEr hr0 hconv hsum).1
  have hcoeff_fin : ∀ m : ℕ, PowerSeries.coeff m H =
      ∑ n ∈ Finset.range (m + 1), PowerSeries.coeff m (convPow h n) := by
    intro m
    rw [coeff_tsumPS]
    exact tsum_eq_sum fun n hn =>
      convPow_vanish h n m (Nat.lt_of_not_ge (fun hle => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))))
  have hH_eq : H = h + convPS h H := by
    ext m
    cases m with
    | zero =>
      rw [hcoeff_fin 0, map_add, coeff_zero_convPS, add_zero]
      simp [convPow]
    | succ m =>
      rw [hcoeff_fin (m + 1), map_add, coeff_succ_convPS]
      rw [Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      have hconv_sum :
          ∑ n ∈ Finset.range (m + 1), PowerSeries.coeff (m + 1) (convPow h (n + 1)) =
          ∑ p ∈ antidiagonal m,
            ((Nat.factorial p.1 * Nat.factorial p.2 : ℂ) / (Nat.factorial (m + 1) : ℂ)) *
              PowerSeries.coeff p.1 h *
              (∑ n ∈ Finset.range (m + 1), PowerSeries.coeff p.2 (convPow h n)) := by
        simp_rw [convPow, coeff_succ_convPS]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.mul_sum]
      rw [hconv_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [mem_antidiagonal] at hp
      congr 1
      rw [hcoeff_fin p.2]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun n hn hnot => ?_
      have hlt : p.2 < n := by
        rw [Finset.mem_range] at hnot
        omega
      exact convPow_vanish h n p.2 hlt
  let gPS : PowerSeries ℂ := 1 + borInv H
  have hg_mem : gPS ∈ B := by
    change InOD (bor (1 + borInv H))
    rw [bor_add, bor_one, zero_add, bor_borInv]
    exact hH_inOD
  refine ⟨⟨gPS, hg_mem⟩, ?_⟩
  ext : 1
  change (1 - (f : PowerSeries ℂ)) * gPS = 1
  have hfc : PowerSeries.constantCoeff (f : PowerSeries ℂ) = 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
  apply eq_of_coeff_zero_and_bor
  · simp [gPS, hfc]
  · rw [bor_mul_general, bor_one]
    have hf0 : PowerSeries.coeff 0 (1 - (f : PowerSeries ℂ)) = 1 := by
      simp [hfc]
    have hg0 : PowerSeries.coeff 0 gPS = 1 := by
      simp [gPS]
    have hbor1 : bor (1 - (f : PowerSeries ℂ)) = -h := by
      rw [bor_sub, bor_one, zero_sub]
    have hbor2 : bor gPS = H := by
      rw [bor_add, bor_one, zero_add, bor_borInv]
    rw [hf0, hg0, hbor1, hbor2, one_smul, one_smul]
    have hneg : convPS (-h) H = -convPS h H := by
      have := convPS_smul_left (-1 : ℂ) h H
      simpa using this
    rw [hneg]
    have hzero : H - (h + convPS h H) = 0 := sub_eq_zero.mpr hH_eq
    calc
      H + -h + -convPS h H = H - (h + convPS h H) := by abel
      _ = 0 := hzero

/-- Formal derivative of a power series. -/
noncomputable def derivPS (h : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) h)

@[simp]
lemma coeff_derivPS (h : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (derivPS h) = ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) h :=
  PowerSeries.coeff_mk n _

lemma inOD_derivPS {h : PowerSeries ℂ} (hh : InOD h) : InOD (derivPS h) := by
  intro r hr0 hr1
  let s : ℝ := (r + 1) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hs0 : 0 < s := hr0.trans hrs
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hsh : InEr s h := hh s hs0 hs1
  have hshift : Summable (fun n : ℕ => ‖PowerSeries.coeff (n + 1) h‖ * s ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsh
  have hscaled : Summable (fun n : ℕ => (1 / (s - r)) * (‖PowerSeries.coeff (n + 1) h‖ * s ^ (n + 1))) :=
    hshift.mul_left (1 / (s - r))
  refine hscaled.of_nonneg_of_le (erNorm_term_nonneg hr0.le (derivPS h)) fun n => ?_
  rw [coeff_derivPS, norm_mul, Complex.norm_natCast]
  have hsr : 0 < s - r := sub_pos.mpr hrs
  have hbern : 1 + ((n + 1 : ℕ) : ℝ) * (s / r - 1) ≤ (1 + (s / r - 1)) ^ (n + 1) := by
    have hge : (-2 : ℝ) ≤ s / r - 1 := by
      have : 0 ≤ s / r := div_nonneg hs0.le hr0.le
      linarith
    exact one_add_mul_le_pow hge (n + 1)
  have hsimp : (1 + (s / r - 1)) ^ (n + 1) = (s / r) ^ (n + 1) := by ring
  rw [hsimp, div_pow] at hbern
  have hstep1 : ((n + 1 : ℕ) : ℝ) * (s / r - 1) ≤ s ^ (n + 1) / r ^ (n + 1) := by linarith
  have hrp : 0 < r ^ (n + 1) := pow_pos hr0 (n + 1)
  have hstep2 : ((n + 1 : ℕ) : ℝ) * (s / r - 1) * r ^ (n + 1) ≤ s ^ (n + 1) :=
    (le_div_iff₀ hrp).mp hstep1
  have hrew : ((n + 1 : ℕ) : ℝ) * (s / r - 1) * r ^ (n + 1) =
      ((n + 1 : ℕ) : ℝ) * r ^ n * (s - r) := by
    rw [pow_succ]
    field_simp [hr0.ne']
  rw [hrew] at hstep2
  have hbound : ((n + 1 : ℕ) : ℝ) * r ^ n ≤ (1 / (s - r)) * s ^ (n + 1) := by
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hsr).mpr hstep2
  calc
    ((n + 1 : ℕ) : ℝ) * ‖PowerSeries.coeff (n + 1) h‖ * r ^ n
      = (((n + 1 : ℕ) : ℝ) * r ^ n) * ‖PowerSeries.coeff (n + 1) h‖ := by ring
    _ ≤ ((1 / (s - r)) * s ^ (n + 1)) * ‖PowerSeries.coeff (n + 1) h‖ :=
        mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
    _ = 1 / (s - r) * (‖PowerSeries.coeff (n + 1) h‖ * s ^ (n + 1)) := by ring

theorem B_div_tB {f : B} (hf : PowerSeries.coeff 0 (f : PowerSeries ℂ) = 0) :
    ∃ g : B, f = tB * g := by
  let gPS : PowerSeries ℂ := PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) (f : PowerSeries ℂ))
  have hbor_g : bor gPS = derivPS (bor (f : PowerSeries ℂ)) := by
    ext n
    rw [coeff_bor, coeff_derivPS, coeff_bor, PowerSeries.coeff_mk]
    have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac1 : (Nat.factorial (n + 1) : ℂ) = ((n + 1 : ℕ) : ℂ) * (Nat.factorial n : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac1]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hfac, hn1]
  have hg_mem : gPS ∈ B := by
    change InOD (bor gPS)
    rw [hbor_g]
    exact inOD_derivPS f.2
  refine ⟨⟨gPS, hg_mem⟩, ?_⟩
  ext n
  change PowerSeries.coeff n (f : PowerSeries ℂ) = PowerSeries.coeff n (PowerSeries.X * gPS)
  cases n with
  | zero => rw [PowerSeries.coeff_zero_X_mul, hf]
  | succ k => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

theorem B_isUnit_iff (b : B) : IsUnit b ↔ PowerSeries.coeff 0 (b : PowerSeries ℂ) ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have hmul : (u.val : PowerSeries ℂ) * (u.inv : PowerSeries ℂ) = 1 := by
      exact_mod_cast congrArg Subtype.val u.val_inv
    have hc := congrArg (PowerSeries.coeff 0) hmul
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_one] at hc
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at h0
    simp [h0] at hc
  · intro hne
    let a : ℂ := PowerSeries.coeff 0 (b : PowerSeries ℂ)
    let f : B := 1 - a⁻¹ • b
    have hf0 : PowerSeries.coeff 0 (f : PowerSeries ℂ) = 0 := by
      change PowerSeries.coeff 0 (1 - a⁻¹ • (b : PowerSeries ℂ)) = 0
      rw [map_sub, PowerSeries.coeff_one, map_smul, smul_eq_mul]
      simp only [↓reduceIte]
      exact sub_eq_zero.mpr (inv_mul_cancel₀ hne).symm
    obtain ⟨g, hg⟩ := B_inv_one_sub hf0
    have h1f : 1 - f = a⁻¹ • b := by
      dsimp [f]
      abel
    rw [isUnit_iff_exists_inv]
    refine ⟨a⁻¹ • g, ?_⟩
    calc
      b * (a⁻¹ • g) = (a⁻¹ • b) * g := by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      _ = (1 - f) * g := by rw [h1f]
      _ = 1 := hg

lemma coeff_tB_pow_mul (n : ℕ) (g : B) (k : ℕ) :
    PowerSeries.coeff k ((tB ^ n * g : B) : PowerSeries ℂ) =
      if k < n then 0 else PowerSeries.coeff (k - n) (g : PowerSeries ℂ) := by
  change PowerSeries.coeff k (PowerSeries.X ^ n * (g : PowerSeries ℂ)) = _
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    cases k with
    | zero =>
      simp [PowerSeries.coeff_zero_X_mul]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, ih k]
      by_cases h : k < n
      · have h' : k + 1 < n + 1 := Nat.succ_lt_succ h
        simp [h, h']
      · have h' : ¬ (k + 1 < n + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        simp [h, h']

theorem B_dvd_tB_pow_iff (b : B) (n : ℕ) :
    tB ^ n ∣ b ↔ ∀ k < n, PowerSeries.coeff k (b : PowerSeries ℂ) = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ k hk
    rw [coeff_tB_pow_mul]
    simp [hk]
  · induction n generalizing b with
    | zero =>
      intro _
      exact ⟨b, by simp⟩
    | succ n ih =>
      intro hvan
      have h0 : PowerSeries.coeff 0 (b : PowerSeries ℂ) = 0 := hvan 0 (Nat.succ_pos n)
      obtain ⟨g, rfl⟩ := B_div_tB h0
      have hg_van : ∀ k < n, PowerSeries.coeff k (g : PowerSeries ℂ) = 0 := by
        intro k hk
        have h1 := hvan (k + 1) (Nat.succ_lt_succ hk)
        change PowerSeries.coeff (k + 1) (PowerSeries.X * (g : PowerSeries ℂ)) = 0 at h1
        rwa [PowerSeries.coeff_succ_X_mul] at h1
      obtain ⟨q, rfl⟩ := ih g hg_van
      exact ⟨q, by ring⟩

theorem B_eq_tB_pow_mul_unit {b : B} (hb : b ≠ 0) :
    ∃ (n : ℕ) (u : Bˣ), b = tB ^ n * (u : B) := by
  have hex : ∃ k : ℕ, PowerSeries.coeff k (b : PowerSeries ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hb
    ext k
    exact hall k
  classical
  let n := Nat.find hex
  have hn : PowerSeries.coeff n (b : PowerSeries ℂ) ≠ 0 := Nat.find_spec hex
  have hlt : ∀ k < n, PowerSeries.coeff k (b : PowerSeries ℂ) = 0 := fun k hk =>
    Classical.not_not.mp (Nat.find_min hex hk)
  obtain ⟨g, hbg⟩ := (B_dvd_tB_pow_iff b n).mpr hlt
  have hg0 : PowerSeries.coeff 0 (g : PowerSeries ℂ) ≠ 0 := by
    have hc := congrArg (fun x : B => PowerSeries.coeff n (x : PowerSeries ℂ)) hbg
    rw [coeff_tB_pow_mul] at hc
    simp only [lt_irrefl, ↓reduceIte, Nat.sub_self] at hc
    rwa [← hc]
  obtain ⟨u, rfl⟩ := (B_isUnit_iff g).mpr hg0
  exact ⟨n, u, hbg⟩

lemma B_ideal_eq_span_tB_pow (J : Ideal B) (hJ : J ≠ ⊥) :
    ∃ n : ℕ, J = Ideal.span {tB ^ n} := by
  have hex_mem : ∃ b : B, b ∈ J ∧ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hJ
    rw [Submodule.eq_bot_iff]
    exact h
  have hex_pow : ∃ n : ℕ, tB ^ n ∈ J := by
    rcases hex_mem with ⟨b, hbJ, hb0⟩
    obtain ⟨n, u, rfl⟩ := B_eq_tB_pow_mul_unit hb0
    refine ⟨n, ?_⟩
    have hmul : (tB ^ n * (u : B)) * ((u⁻¹ : Bˣ) : B) ∈ J := J.mul_mem_right _ hbJ
    simpa [mul_assoc] using hmul
  classical
  let n := Nat.find hex_pow
  have hn : tB ^ n ∈ J := Nat.find_spec hex_pow
  refine ⟨n, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hn))⟩
  intro b hbJ
  by_cases hb0 : b = 0
  · subst hb0; exact Submodule.zero_mem _
  · obtain ⟨m, u, rfl⟩ := B_eq_tB_pow_mul_unit hb0
    have hm : tB ^ m ∈ J := by
      have hmul : (tB ^ m * (u : B)) * ((u⁻¹ : Bˣ) : B) ∈ J := J.mul_mem_right _ hbJ
      simpa [mul_assoc] using hmul
    have hnm : n ≤ m := Nat.find_min' hex_pow hm
    rw [Ideal.mem_span_singleton]
    refine ⟨tB ^ (m - n) * (u : B), ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hnm]

theorem B_isNoetherianRing : IsNoetherianRing B := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  by_cases hJ : J = ⊥
  · rw [hJ]; exact Submodule.fg_bot
  · obtain ⟨n, rfl⟩ := B_ideal_eq_span_tB_pow J hJ
    exact Submodule.fg_span_singleton (tB ^ n)

theorem B_ideal_finite_codim (J : Ideal B) (hJ : J ≠ ⊥) :
    Module.Finite ℂ (B ⧸ J.restrictScalars ℂ) := by
  obtain ⟨n, hJn⟩ := B_ideal_eq_span_tB_pow J hJ
  let f : B →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun b i => PowerSeries.coeff i.1 (b : PowerSeries ℂ)
      map_add' := fun x y => by ext i; exact map_add _ _ _
      map_smul' := fun c x => by ext i; exact map_smul _ _ _ }
  have hker : LinearMap.ker f = J.restrictScalars ℂ := by
    ext b
    simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, hJn, Ideal.mem_span_singleton,
      B_dvd_tB_pow_iff]
    constructor
    · intro hb k hk
      exact congrFun hb ⟨k, hk⟩
    · intro hb
      ext ⟨k, hk⟩
      exact hb k hk
  have hinj : Function.Injective (Submodule.liftQ (J.restrictScalars ℂ) f (le_of_eq hker.symm)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
    exact le_of_eq hker
  exact Module.Finite.of_injective _ hinj

/-! ### Section 4a: Complex analysis, shift operators S_alpha, and Neumann series -/

/-- Taylor formal power series of a function ℂ → ℂ at 0. -/
noncomputable def taylorPS (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => (Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n f 0)

@[simp]
lemma coeff_taylorPS (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorPS f) = (Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n f 0 :=
  PowerSeries.coeff_mk n _

lemma iteratedDeriv_exp_const_mul (c : ℂ) (n : ℕ) :
    ∀ z : ℂ, iteratedDeriv n (fun w => Complex.exp (c * w)) z = c ^ n * Complex.exp (c * z) := by
  induction n with
  | zero =>
    intro z
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro z
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun w => Complex.exp (c * w)) =
        fun w => c ^ n * Complex.exp (c * w) := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun w => c ^ n * Complex.exp (c * w))
        (c ^ n * (Complex.exp (c * z) * (c * 1))) z := by
      have h1 : HasDerivAt (fun w => c * w) (c * 1) z := (hasDerivAt_id z).const_mul c
      exact h1.cexp.const_mul (c ^ n)
    rw [hd.deriv]
    rw [pow_succ]
    ring

lemma taylorPS_exp_mul (c : ℂ) : taylorPS (fun z => Complex.exp (c * z)) = expPS c := by
  ext n
  rw [coeff_taylorPS, coeff_expPS, iteratedDeriv_exp_const_mul]
  simp [div_eq_inv_mul]

lemma taylorPS_one : taylorPS (fun _ : ℂ => (1 : ℂ)) = 1 := by
  ext n
  cases n with
  | zero => simp [iteratedDeriv_zero]
  | succ n =>
    rw [coeff_taylorPS, PowerSeries.coeff_one, iteratedDeriv_succ']
    have hd : deriv (fun _ : ℂ => (1 : ℂ)) = 0 := by ext z; simp
    rw [hd]
    simp

lemma taylorPS_sub_const (α : ℂ) : taylorPS (fun z : ℂ => z - α) = PowerSeries.X - PowerSeries.C α := by
  ext n
  rw [coeff_taylorPS, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C]
  cases n with
  | zero => simp [iteratedDeriv_zero]
  | succ n =>
    cases n with
    | zero =>
      have hd : deriv (fun z : ℂ => z - α) 0 = 1 := by simp
      simp [iteratedDeriv_one, hd]
    | succ k =>
      have hfun : deriv (fun z : ℂ => z - α) = fun _ : ℂ => (1 : ℂ) := by
        ext z
        simp
      rw [iteratedDeriv_succ', hfun]
      have hconst : iteratedDeriv (k + 1) (fun _ : ℂ => (1 : ℂ)) 0 = 0 := by
        rw [iteratedDeriv_succ']
        have hd : deriv (fun _ : ℂ => (1 : ℂ)) = 0 := by ext z; simp
        rw [hd]
        simp
      rw [hconst, mul_zero]
      simp

lemma taylorPS_congr_nhds {f g : ℂ → ℂ} (hfg : f =ᶠ[nhds 0] g) :
    taylorPS f = taylorPS g := by
  ext n
  rw [coeff_taylorPS, coeff_taylorPS, hfg.iteratedDeriv_eq n]

lemma taylorPS_add {f g : ℂ → ℂ} (hf : ContDiffAt ℂ ⊤ f 0) (hg : ContDiffAt ℂ ⊤ g 0) :
    taylorPS (fun z => f z + g z) = taylorPS f + taylorPS g := by
  ext n
  rw [coeff_taylorPS, map_add, coeff_taylorPS, coeff_taylorPS]
  rw [iteratedDeriv_fun_add (hf.of_le le_top) (hg.of_le le_top)]
  ring

lemma taylorPS_const_mul (a : ℂ) (f : ℂ → ℂ) :
    taylorPS (fun z => a * f z) = a • taylorPS f := by
  ext n
  rw [coeff_taylorPS, map_smul, smul_eq_mul, coeff_taylorPS, iteratedDeriv_const_mul_field]
  ring

lemma taylorPS_mul {f g : ℂ → ℂ} (hf : ContDiffAt ℂ ⊤ f 0) (hg : ContDiffAt ℂ ⊤ g 0) :
    taylorPS (fun z => f z * g z) = taylorPS f * taylorPS g := by
  ext n
  rw [coeff_taylorPS, PowerSeries.coeff_mul]
  rw [iteratedDeriv_fun_mul (hf.of_le le_top) (hg.of_le le_top)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (taylorPS f) * PowerSeries.coeff j (taylorPS g))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (Nat.choose n k : ℂ) * (Nat.factorial k : ℂ) * (Nat.factorial (n - k) : ℂ) =
      (Nat.factorial n : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hkf : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : (Nat.factorial (n - k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hck : (Nat.choose n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  rw [coeff_taylorPS, coeff_taylorPS, ← hchoose]
  field_simp [hkf, hnkf, hck]

lemma taylorPS_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, ContDiffAt ℂ ⊤ (f i) 0) :
    taylorPS (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorPS (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext n
    simp [coeff_taylorPS]
  | @insert a s ha ih =>
    have hfa : ContDiffAt ℂ ⊤ (f a) 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℂ ⊤ (fun z => ∑ i ∈ s, f i z) 0 :=
      ContDiffAt.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hfun, taylorPS_add hfa hfs, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma taylorPS_list_prod (l : List ℂ) :
    taylorPS (fun z => (l.map (fun α => z - α)).prod) =
      (l.map (fun α => PowerSeries.X - PowerSeries.C α)).prod := by
  induction l with
  | nil =>
    simpa using taylorPS_one
  | cons α l ih =>
    have h1 : ContDiffAt ℂ ⊤ (fun z : ℂ => z - α) 0 :=
      contDiffAt_id.sub contDiffAt_const
    have h2 : ContDiffAt ℂ ⊤ (fun z : ℂ => (l.map (fun β => z - β)).prod) 0 := by
      clear ih
      induction l with
      | nil => exact contDiffAt_const
      | cons β l' ih' =>
        simp only [List.map_cons, List.prod_cons]
        exact (contDiffAt_id.sub contDiffAt_const).mul ih'
    simp only [List.map_cons, List.prod_cons]
    rw [taylorPS_mul h1 h2, taylorPS_sub_const, ih]

lemma taylorPS_inEr {f : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    InEr r (taylorPS f) := by
  let R' : ℝ := (r + R) / 2
  have hrR' : r < R' := by dsimp [R']; linarith
  have hR'R : R' < R := by dsimp [R']; linarith
  have hR'pos : 0 < R' := hr.trans hrR'
  have hmem : (R' : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR'pos.le]
    exact hR'R
  have hsum : Summable (fun n : ℕ =>
      (Nat.factorial n : ℂ)⁻¹ • ((R' : ℂ) - 0) ^ n • iteratedDeriv n f 0) :=
    (Complex.hasSum_taylorSeries_on_ball hf hmem).summable
  have htend : Filter.Tendsto (fun n : ℕ =>
      ‖(Nat.factorial n : ℂ)⁻¹ • ((R' : ℂ) - 0) ^ n • iteratedDeriv n f 0‖)
      Filter.atTop (nhds 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ‖(Nat.factorial n : ℂ)⁻¹ • ((R' : ℂ) - 0) ^ n • iteratedDeriv n f 0‖ ≤ 1 := by
    have hball : Metric.ball (0 : ℝ) 1 ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
    filter_upwards [htend.eventually hball] with n hn
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hn
    exact hn.le
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hq0 : 0 ≤ r / R' := div_nonneg hr.le hR'pos.le
  have hq1 : r / R' < 1 := (div_lt_one hR'pos).mpr hrR'
  have hgeom : Summable (fun m : ℕ => (r / R') ^ N * (r / R') ^ m) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left ((r / R') ^ N)
  have htail : Summable (fun m : ℕ => ‖PowerSeries.coeff (m + N) (taylorPS f)‖ * r ^ (m + N)) := by
    refine hgeom.of_nonneg_of_le (fun m => erNorm_term_nonneg hr.le (taylorPS f) (m + N)) fun m => ?_
    have hbd := hN (m + N) (Nat.le_add_left N m)
    have hnorm_eq :
        ‖(Nat.factorial (m + N) : ℂ)⁻¹ • ((R' : ℂ) - 0) ^ (m + N) • iteratedDeriv (m + N) f 0‖ =
        ‖PowerSeries.coeff (m + N) (taylorPS f)‖ * R' ^ (m + N) := by
      rw [sub_zero, coeff_taylorPS, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_mul,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hR'pos.le]
      ring
    rw [hnorm_eq] at hbd
    have hpow : r ^ (m + N) = R' ^ (m + N) * (r / R') ^ (m + N) := by
      rw [← mul_pow, mul_div_cancel₀ _ hR'pos.ne']
    calc
      ‖PowerSeries.coeff (m + N) (taylorPS f)‖ * r ^ (m + N)
        = (‖PowerSeries.coeff (m + N) (taylorPS f)‖ * R' ^ (m + N)) * (r / R') ^ (m + N) := by
            rw [hpow]; ring
      _ ≤ 1 * (r / R') ^ (m + N) :=
            mul_le_mul_of_nonneg_right hbd (pow_nonneg hq0 _)
      _ = (r / R') ^ N * (r / R') ^ m := by
            rw [one_mul, pow_add, mul_comm]
  exact (summable_nat_add_iff N).mp htail

/-- Nonvanishing of a linear combination of distinct exponentials via Vandermonde determinant. -/
lemma exp_lin_comb_ne_zero {s : ℕ} {c d : Fin s → ℂ} (hc : Function.Injective c)
    (hd : ∃ j, d j ≠ 0) :
    ∃ z : ℂ, ∑ j : Fin s, d j * Complex.exp (c j * z) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hfun : (fun z : ℂ => ∑ j : Fin s, d j * Complex.exp (c j * z)) = 0 := funext hall
  have hcont : ∀ j ∈ (Finset.univ : Finset (Fin s)),
      ContDiffAt ℂ ⊤ (fun z : ℂ => d j * Complex.exp (c j * z)) 0 := by
    intro j _
    exact contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).cexp)
  have htay : taylorPS (fun z : ℂ => ∑ j : Fin s, d j * Complex.exp (c j * z)) =
      ∑ j : Fin s, d j • expPS (c j) := by
    rw [taylorPS_sum Finset.univ _ hcont]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [taylorPS_const_mul, taylorPS_exp_mul]
  have hsum0 : ∑ j : Fin s, d j • expPS (c j) = 0 := by
    rw [← htay, hfun]
    ext n
    simp [coeff_taylorPS]
  have hvand : Matrix.vecMul d (Matrix.vandermonde c) = 0 := by
    ext k
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
    have hcoeff := congrArg (PowerSeries.coeff k.1) hsum0
    rw [map_sum, map_zero] at hcoeff
    have hfac : (Nat.factorial k.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmul := congrArg (fun x : ℂ => x * (Nat.factorial k.1 : ℂ)) hcoeff
    simp only [zero_mul, Finset.sum_mul, map_smul, smul_eq_mul, coeff_expPS] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hfac]
  have hdet : (Matrix.vandermonde c).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hc
  have hd0 : d = 0 := by
    have hinv := congrArg (fun v => Matrix.vecMul v (Matrix.vandermonde c)⁻¹) hvand
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.vecMul_one, Matrix.zero_vecMul] at hinv
    exact hinv
  rcases hd with ⟨j, hj⟩
  exact hj (congrFun hd0 j)

/-- An entire function not identically zero has finitely many zeros in the closed unit disc. -/
lemma entire_zeros_closedBall_finite {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∃ w, f w ≠ 0) :
    {z : ℂ | z ∈ Metric.closedBall (0 : ℂ) 1 ∧ f z = 0}.Finite := by
  have han : AnalyticOnNhd ℂ f Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have hiso : ∀ z₀ : ℂ, ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧ ∀ z ∈ U, z ≠ z₀ → f z ≠ 0 := by
    intro z₀
    have hne_all : ¬ Set.EqOn f 0 Set.univ := by
      intro h0
      rcases hne with ⟨w, hw⟩
      exact hw (h0 (Set.mem_univ w))
    have hev : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, f z ≠ 0 := by
      rcases (hf.analyticAt z₀).eventually_eq_zero_or_eventually_ne_zero with hzero | hne'
      · have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, f z = 0 :=
          (eventually_nhdsWithin_of_eventually_nhds hzero).frequently
        have hzero_all := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
          isPreconnected_univ (Set.mem_univ z₀) hfreq
        exact absurd hzero_all hne_all
      · exact hne'
    rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hev
    rcases hev with ⟨U, hUprop, hUopen, hz₀U⟩
    exact ⟨U, hUopen, hz₀U, fun z hzU hne' => hUprop z hzU hne'⟩
  let Z : Set ℂ := Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | f z = 0}
  have hZ_comp : IsCompact Z :=
    (isCompact_closedBall (0 : ℂ) 1).inter_right (isClosed_eq hf.continuous continuous_const)
  choose U hUopen hUmem hUzero using hiso
  have hcov : Z ⊆ ⋃ z ∈ Z, U z := fun z hz => Set.mem_biUnion hz (hUmem z)
  obtain ⟨t, _, htfin, htcov⟩ := hZ_comp.elim_finite_subcover_image (fun z _ => hUopen z) hcov
  have hsub : Z ⊆ t := by
    intro z hz
    have hzm := htcov hz
    simp only [Set.mem_iUnion, exists_prop] at hzm
    rcases hzm with ⟨w, hwt, hzw⟩
    by_cases heq : z = w
    · subst heq; exact hwt
    · exact absurd hz.2 (hUzero w z hzw heq)
  exact htfin.subset hsub

/-- Iterated dslope of an entire function is entire. -/
lemma differentiable_iterate_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z₀ : ℂ) (m : ℕ) :
    Differentiable ℂ ((Function.swap dslope z₀)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hdo : DifferentiableOn ℂ (dslope ((Function.swap dslope z₀)^[m] f) z₀) Set.univ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr ih.differentiableOn
    exact differentiableOn_univ.mp hdo

/-- Global factorization of a nonzero entire function on the closed unit disc. -/
lemma entire_factor_closedBall {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∃ w, f w ≠ 0) :
    ∃ (l : List ℂ) (h₀ : ℂ → ℂ),
      Differentiable ℂ h₀ ∧
      (∀ α ∈ l, ‖α‖ ≤ 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, h₀ z ≠ 0) ∧
      (∀ z : ℂ, f z = h₀ z * (l.map (fun α => z - α)).prod) := by
  classical
  have hmain : ∀ k : ℕ, ∀ f : ℂ → ℂ, Differentiable ℂ f → (∃ w, f w ≠ 0) →
      (hfin : {z : ℂ | z ∈ Metric.closedBall (0 : ℂ) 1 ∧ f z = 0}.Finite) →
      hfin.toFinset.card ≤ k →
      ∃ (l : List ℂ) (h₀ : ℂ → ℂ),
        Differentiable ℂ h₀ ∧
        (∀ α ∈ l, ‖α‖ ≤ 1) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) 1, h₀ z ≠ 0) ∧
        (∀ z : ℂ, f z = h₀ z * (l.map (fun α => z - α)).prod) := by
    intro k
    induction k with
    | zero =>
      intro f hf _ hfin hcard
      have hemp : hfin.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      refine ⟨[], f, hf, by simp, ?_, by simp⟩
      intro z hz hfz
      have hmem : z ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hz, hfz⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty z hmem
    | succ k ih =>
      intro f hf hne hfin hcard
      by_cases hemp : hfin.toFinset = ∅
      · refine ⟨[], f, hf, by simp, ?_, by simp⟩
        intro z hz hfz
        have hmem : z ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hz, hfz⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty z hmem
      · obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hz₀_mem : z₀ ∈ Metric.closedBall (0 : ℂ) 1 ∧ f z₀ = 0 :=
          hfin.mem_toFinset.mp hz₀
        have han : AnalyticAt ℂ f z₀ := hf.analyticAt z₀
        rcases han with ⟨p, hp⟩
        have hp_ne : p ≠ 0 := by
          intro hp0
          have hloc : ∀ᶠ z in nhds z₀, f z = 0 := hp.locally_zero_iff.mpr hp0
          have hanU : AnalyticOnNhd ℂ f Set.univ :=
            Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
          have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, f z = 0 := by
            have hloc' : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, f z = 0 :=
              eventually_nhdsWithin_of_eventually_nhds hloc
            exact hloc'.frequently
          have hzero := hanU.eqOn_zero_of_preconnected_of_frequently_eq_zero
            isPreconnected_univ (Set.mem_univ z₀) hfreq
          rcases hne with ⟨w, hw⟩
          exact hw (hzero (Set.mem_univ w))
        let m := p.order
        let f₁ : ℂ → ℂ := (Function.swap dslope z₀)^[m] f
        have hf₁_diff : Differentiable ℂ f₁ := differentiable_iterate_dslope hf z₀ m
        have hf₁_ne_z₀ : f₁ z₀ ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp_ne
        have hf_eq : ∀ z : ℂ, f z = (z - z₀) ^ m * f₁ z := fun z => by
          simpa [smul_eq_mul, f₁, m] using hp.eq_pow_order_mul_iterate_dslope z
        have hf₁_ne : ∃ w, f₁ w ≠ 0 := ⟨z₀, hf₁_ne_z₀⟩
        have hfin₁ : {z : ℂ | z ∈ Metric.closedBall (0 : ℂ) 1 ∧ f₁ z = 0}.Finite :=
          entire_zeros_closedBall_finite hf₁_diff hf₁_ne
        have hssub : hfin₁.toFinset ⊂ hfin.toFinset := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro z hz
            have hz1 := hfin₁.mem_toFinset.mp hz
            exact hfin.mem_toFinset.mpr ⟨hz1.1, by rw [hf_eq z, hz1.2, mul_zero]⟩
          · intro heq
            have hz₀1 : z₀ ∈ hfin₁.toFinset := heq ▸ hz₀
            exact hf₁_ne_z₀ (hfin₁.mem_toFinset.mp hz₀1).2
        have hcard₁ : hfin₁.toFinset.card ≤ k := by
          have hlt := Finset.card_lt_card hssub
          omega
        obtain ⟨l', h₀, hh₀_diff, hl'_norm, hh₀_ne, hf₁_fac⟩ :=
          ih f₁ hf₁_diff hf₁_ne hfin₁ hcard₁
        refine ⟨List.replicate m z₀ ++ l', h₀, hh₀_diff, ?_, hh₀_ne, ?_⟩
        · intro α hα
          rw [List.mem_append] at hα
          rcases hα with hrep | hl
          · rw [List.mem_replicate] at hrep
            rcases hrep with ⟨_, rfl⟩
            simpa [Metric.mem_closedBall, dist_zero_right] using hz₀_mem.1
          · exact hl'_norm α hl
        · intro z
          rw [hf_eq z, hf₁_fac z, List.map_append, List.prod_append, List.map_replicate,
            List.prod_replicate]
          ring
  have hfin := entire_zeros_closedBall_finite hf hne
  exact hmain hfin.toFinset.card f hf hne hfin le_rfl

/-- Splitting a list product along a predicate. -/
lemma list_prod_split_filter {α : Type*} (l : List α) (p : α → Bool) (g : α → ℂ) :
    (l.map g).prod = ((l.filter (fun x => !p x)).map g).prod * ((l.filter p).map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hpa : p a with
    | false =>
      simp only [List.filter_cons, hpa, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.map_cons, List.prod_cons, ih, mul_assoc]
    | true =>
      simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.prod_cons, ih]
      ring

/-- Finding a larger open ball on which a continuous function nonvanishing on closedBall 0 r remains nonzero. -/
lemma exists_ball_ne_zero_of_closedBall {a : ℂ → ℂ} (ha : Continuous a) {r : ℝ} (_hr : 0 < r)
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) r, a z ≠ 0) :
    ∃ R : ℝ, r < R ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, a z ≠ 0 := by
  let S : Set ℂ := Metric.closedBall (0 : ℂ) (r + 1) ∩ {z : ℂ | a z = 0}
  by_cases hS : S.Nonempty
  · have hcomp : IsCompact S :=
      (isCompact_closedBall (0 : ℂ) (r + 1)).inter_right (isClosed_eq ha continuous_const)
    obtain ⟨z₀, hz₀S, hz₀min⟩ := hcomp.exists_isMinOn hS continuous_norm.continuousOn
    have hrlt : r < ‖z₀‖ := by
      by_contra hle
      push Not at hle
      have hmem : z₀ ∈ Metric.closedBall (0 : ℂ) r := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hle
      exact hne z₀ hmem hz₀S.2
    refine ⟨‖z₀‖, hrlt, fun z hz haz => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzS : z ∈ S := by
      refine ⟨?_, haz⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz₀le : ‖z₀‖ ≤ r + 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz₀S.1
      linarith
    have hmin : ‖z₀‖ ≤ ‖z‖ := hz₀min hzS
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    refine ⟨r + 1, by linarith, fun z hz haz => ?_⟩
    have hzS : z ∈ S := ⟨Metric.ball_subset_closedBall hz, haz⟩
    rw [hS] at hzS
    exact hzS

end JacobsonRefute.Borel
