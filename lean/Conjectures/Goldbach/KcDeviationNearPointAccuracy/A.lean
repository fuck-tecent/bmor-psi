import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.DigitSetIntrinsicSquareRoot
import Conjectures.Goldbach.KcDeviationSquaresCount

/-!
Near point accuracy for the one small prime Goldbach counts (GRH is a theorem, via Main).

Route.  For an interval I the counts R of the statement are differences of the truncated sums
Apre pl n X (sum over t in [1, X]); the truncated sums are monotone in X, so it suffices to
control them at a grid of about M^(kappa/2) points X.  For each X the circle method with
F = Fsgn pl X (primes up to X), G = Gw N1 N2 (primes in a window of length 5h around M) gives
Apre pl n X = integral of F G e(-n).  On the major arcs Maj P (P/h), P = M^((theta-1/2)/8),
the integral is (X+1) * coefSum n P up to a power saving (GRH: rational_pointwise_of_grh for F,
GrhProgressionError plus Abel summation for G), and coefSum n P is S n up to n^eps/sqrt P.
On the minor arcs sup |F| is a power saving (rational_pointwise_of_grh + Dirichlet).
Part (i): Bessel.  Part (ii): Hoelder with the 2s-th moment of the dual sum over the bad
targets M' -+ 2 r^d, s = 2^(d-1), bounded by Hua's lemma.
-/

-- @@ defs
namespace KcNPA

/-- Prime weight: log p on primes, zero elsewhere. -/
noncomputable def w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

/-- Twin prime local factor. -/
noncomputable def twin (p : ℕ) : ℝ := if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1

/-- Twin prime constant. -/
noncomputable def C2 : ℝ := ∏' p : ℕ, twin p

/-- Singular series. -/
noncomputable def S (n : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)

/-- Partial one small prime counts: t runs over [1, X]; pl = true means n + t, else n - t. -/
noncomputable def Apre (pl : Bool) (n X : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 X, w t * w (if pl then n + t else n - t)

/-- Small prime exponential sum (frequency t for pl = false, frequency -t for pl = true). -/
noncomputable def Fsgn (pl : Bool) (X : ℕ) (α : AddCircle (1:ℝ)) : ℂ :=
  ∑ t ∈ Finset.Icc 1 X, ((w t : ℝ) : ℂ) * fourier (if pl then -(t:ℤ) else (t:ℤ)) α

/-- Window prime exponential sum over [N1, N2]. -/
noncomputable def Gw (N1 N2 : ℕ) (α : AddCircle (1:ℝ)) : ℂ :=
  ∑ m ∈ Finset.Icc N1 N2, ((w m : ℝ) : ℂ) * fourier (m:ℤ) α

/-- Window containment: all n - t (resp. n + t), 0 ≤ t ≤ X, lie in [N1, N2]. -/
def Contain (pl : Bool) (X N1 N2 n : ℕ) : Prop :=
  if pl then (N1 ≤ n ∧ n + X ≤ N2) else (N1 + X ≤ n ∧ n ≤ N2)

/-- Major arcs (library): q ≤ P, a < q coprime, distance at most w0 from a/q. -/
noncomputable abbrev Maj (P : ℕ) (w0 : ℝ) : Set (AddCircle (1:ℝ)) := GoldbachSharpMajorArcs.major P w0

/-- Truncated singular series: sum over q ≤ P of mu(q)^2 c_q(n) / phi(q)^2 (library form). -/
noncomputable def coefSum (n P : ℕ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 P, Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.coefficient q n

/-- Major arc cut parameter P = floor (M ^ ((θ - 1/2)/8)). -/
noncomputable def Pc (M θ : ℝ) : ℕ := ⌊M ^ ((θ - 1/2)/8)⌋₊

/-- Number of pairs (x, y) of s-tuples from T with equal sums of e-values. -/
def solCount (s : ℕ) (T : Finset ℕ) (e : ℕ → ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin s => T) ×ˢ Fintype.piFinset (fun _ : Fin s => T)).filter
    (fun xy => ∑ i, e (xy.1 i) = ∑ i, e (xy.2 i))).card

-- @@ reduce

theorem reduce_left (lo : ℝ) (lc : Bool) (h0 : 0 ≤ lo) :
    ∃ a : ℕ, (a : ℝ) ≤ lo ∧ lo - 1 ≤ (a : ℝ) ∧ ∀ t : ℕ, 1 ≤ t →
      ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ↔ a < t) := by
  cases lc with
  | false =>
    refine ⟨⌊lo⌋₊, Nat.floor_le h0, ?_, ?_⟩
    · have := Nat.lt_floor_add_one lo
      linarith
    · intro t _
      simp only [Bool.false_eq_true, ite_false]
      exact (Nat.floor_lt h0).symm
  | true =>
    refine ⟨⌈lo⌉₊ - 1, ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos ⌈lo⌉₊ with hc | hc
      · rw [hc]; simpa using h0
      · rw [Nat.cast_sub hc]
        have := Nat.ceil_lt_add_one h0
        push_cast
        linarith
    · rcases Nat.eq_zero_or_pos ⌈lo⌉₊ with hc | hc
      · have := Nat.le_ceil lo
        rw [hc] at this ⊢
        simp at this ⊢
        linarith
      · rw [Nat.cast_sub hc]
        have := Nat.le_ceil lo
        push_cast
        linarith
    · intro t ht
      simp only [ite_true]
      rw [← Nat.ceil_le]
      omega

theorem reduce_right (hi : ℝ) (rc : Bool) (h0 : 0 ≤ hi) :
    ∃ b : ℕ, (b : ℝ) ≤ hi ∧ hi - 1 ≤ (b : ℝ) ∧ ∀ t : ℕ, 1 ≤ t →
      ((if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi) ↔ t ≤ b) := by
  cases rc with
  | true =>
    refine ⟨⌊hi⌋₊, Nat.floor_le h0, ?_, ?_⟩
    · have := Nat.lt_floor_add_one hi
      linarith
    · intro t _
      simp only [ite_true]
      exact (Nat.le_floor_iff h0).symm
  | false =>
    refine ⟨⌈hi⌉₊ - 1, ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos ⌈hi⌉₊ with hc | hc
      · rw [hc]; simpa using h0
      · rw [Nat.cast_sub hc]
        have := Nat.ceil_lt_add_one h0
        push_cast
        linarith
    · rcases Nat.eq_zero_or_pos ⌈hi⌉₊ with hc | hc
      · have := Nat.le_ceil hi
        rw [hc] at this ⊢
        simp at this ⊢
        linarith
      · rw [Nat.cast_sub hc]
        have := Nat.le_ceil hi
        push_cast
        linarith
    · intro t _
      simp only [Bool.false_eq_true, ite_false]
      rw [← Nat.lt_ceil]
      omega

theorem reduce_div_le (m n : ℕ) (hn : 0 < n) : (m : ℝ) / n ≤ ((m / n : ℕ) : ℝ) + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  have := Nat.lt_div_mul_add (a := m) hn
  have h2 : (m : ℝ) ≤ ((m / n : ℕ) : ℝ) * n + n := by exact_mod_cast this.le
  linarith

/-- The integer set TS of an interval inside [0, h] is an interval (a, b] of naturals, and
its count b - a differs from the length hi - lo by at most one. -/
theorem interval_ioc (h lo hi : ℝ) (lc rc : Bool) (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (h2 : hi ≤ h) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ ⌊h⌋₊ ∧
      ((Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
        (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))) = Finset.Ioc a b ∧
      |(hi - lo) - ((b : ℝ) - a)| ≤ 1 := by
  obtain ⟨a, ha1, ha2, ha3⟩ := reduce_left lo lc h0
  obtain ⟨b, hb1, hb2, hb3⟩ := reduce_right hi rc (le_trans h0 h1)
  have haf : a ≤ ⌊h⌋₊ := Nat.le_floor (by linarith)
  have hbf : b ≤ ⌊h⌋₊ := Nat.le_floor (by linarith)
  refine ⟨a, max a b, le_max_left _ _, max_le haf hbf, ?_, ?_⟩
  · ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨ht1, _⟩, hl, hr⟩
      exact ⟨(ha3 t ht1).1 hl, le_max_of_le_right ((hb3 t ht1).1 hr)⟩
    · rintro ⟨ht1, ht2⟩
      have htb : t ≤ b := by
        rcases le_total a b with hab | hab
        · rwa [max_eq_right hab] at ht2
        · rw [max_eq_left hab] at ht2; omega
      exact ⟨⟨by omega, le_trans htb hbf⟩, (ha3 t (by omega)).2 ht1, (hb3 t (by omega)).2 htb⟩
  · rcases le_total a b with hab | hab
    · rw [max_eq_right hab, abs_le]
      constructor <;> linarith
    · have hab' : (b : ℝ) ≤ a := by exact_mod_cast hab
      rw [max_eq_left hab, abs_le]
      constructor <;> linarith

/-- Grid control of a monotone function against the linear main term x * Sv. -/
theorem grid_dev (f : ℕ → ℝ) (Sv η : ℝ) (H J : ℕ) (hf : Monotone f) (hS : 0 ≤ Sv) (hJ : 1 ≤ J)
    (hg : ∀ i ≤ J, |f (i * H / J) - ((i * H / J : ℕ) : ℝ) * Sv| ≤ η) :
    ∀ x ≤ H, |f x - (x : ℝ) * Sv| ≤ η + ((H : ℝ) / J + 1) * Sv := by
  intro x hx
  have hJ0 : 0 < J := hJ
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ0
  have hg0 : 0 * H / J = 0 := by simp
  have hgJ : J * H / J = H := by rw [Nat.mul_comm]; exact Nat.mul_div_cancel H hJ0
  have hH0 : (0 : ℝ) ≤ (H : ℝ) / J := div_nonneg (Nat.cast_nonneg _) hJr.le
  set i := Nat.findGreatest (fun i => i * H / J ≤ x) J with hi
  have hi1 : i * H / J ≤ x := Nat.findGreatest_spec (P := fun i => i * H / J ≤ x)
    (Nat.zero_le J) (by simp)
  have hiJ : i ≤ J := Nat.findGreatest_le J
  have hA := hg i hiJ
  rw [abs_le] at hA
  have hfl : f (i * H / J) ≤ f x := hf hi1
  have hxr : ((i * H / J : ℕ) : ℝ) ≤ x := by exact_mod_cast hi1
  rcases Nat.lt_or_ge i J with hlt | hge
  · have hx2 : x < (i + 1) * H / J := by
      have := Nat.findGreatest_is_greatest (P := fun i => i * H / J ≤ x)
        (Nat.lt_succ_self i) (by omega)
      simpa using this
    have hB := hg (i + 1) (by omega)
    rw [abs_le] at hB
    have hfu : f x ≤ f ((i + 1) * H / J) := hf hx2.le
    have hxr2 : (x : ℝ) ≤ (((i + 1) * H / J : ℕ) : ℝ) := by exact_mod_cast hx2.le
    have hu : ((((i + 1) * H / J : ℕ) : ℝ)) ≤ (((i + 1) * H : ℕ) : ℝ) / J :=
      Nat.cast_div_le
    have hl := reduce_div_le (i * H) J hJ0
    have hgap : (((i + 1) * H / J : ℕ) : ℝ) - ((i * H / J : ℕ) : ℝ) ≤ (H : ℝ) / J + 1 := by
      have e1 : (((i + 1) * H : ℕ) : ℝ) / J = ((i * H : ℕ) : ℝ) / J + (H : ℝ) / J := by
        push_cast; ring
      linarith
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  · have hiJ' : i = J := le_antisymm hiJ hge
    rw [hiJ', hgJ] at hi1
    have hxH : x = H := le_antisymm hx hi1
    rw [hiJ', hgJ, ← hxH] at hA
    have : 0 ≤ ((H : ℝ) / J + 1) * Sv := by positivity
    rw [abs_le]
    constructor <;> linarith

-- @@ singular

/-- Two to the number of prime factors is at most the number of divisors. -/
theorem singular_two_pow_le (n : ℕ) (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun s => ∏ p ∈ s, p) ?_ ?_
  · intro s hs
    have hs' : s ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hs)
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr
      ⟨(Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hs').trans (Nat.prod_primeFactors_dvd n), hn⟩)
  · intro s hs t ht hst
    have hs' : s ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hs)
    have ht' : t ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp ht)
    have h1 : (∏ p ∈ s, p).primeFactors = s :=
      Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hs' hp))
    have h2 : (∏ p ∈ t, p).primeFactors = t :=
      Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (ht' hp))
    have hst' : (∏ p ∈ s, p) = ∏ p ∈ t, p := hst
    rw [← h1, ← h2, hst']

/-- One factor (p-1)/(p-2) lies in [1, 2] for p at least 3. -/
theorem singular_fac_bounds (p : ℕ) (hp : 2 < p) :
    1 ≤ ((p:ℝ)-1)/((p:ℝ)-2) ∧ ((p:ℝ)-1)/((p:ℝ)-2) ≤ 2 := by
  have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have h0 : (0:ℝ) < (p:ℝ) - 2 := by linarith
  constructor
  · rw [le_div_iff₀ h0]; linarith
  · rw [div_le_iff₀ h0]; linarith

/-- Products of such factors lie in [1, 2^card]. -/
theorem singular_prod_bounds (s : Finset ℕ) (hs : ∀ p ∈ s, 2 < p) :
    1 ≤ ∏ p ∈ s, ((p:ℝ)-1)/((p:ℝ)-2) ∧ ∏ p ∈ s, ((p:ℝ)-1)/((p:ℝ)-2) ≤ 2 ^ s.card := by
  constructor
  · exact Finset.one_le_prod₀ (fun p hp => (singular_fac_bounds p (hs p hp)).1)
  · have h := Finset.prod_le_prod₀ (s := s) (f := fun p : ℕ => ((p:ℝ)-1)/((p:ℝ)-2))
      (g := fun _ => (2:ℝ))
      (fun p hp => le_trans zero_le_one (singular_fac_bounds p (hs p hp)).1)
      (fun p hp => (singular_fac_bounds p (hs p hp)).2)
    rwa [Finset.prod_const] at h

/-- The twin constant lies in [0, 1]. -/
theorem singular_C2_bounds : 0 ≤ C2 ∧ C2 ≤ 1 := by
  have h1 := KcSq.kC2P_mul_le_kC2 2 le_rfl
  have h2 := KcSq.kC2_le_kC2P 0
  have h3 : KcSq.kC2P 0 = 1 := by
    simp [KcSq.kC2P, KcSq.kTwin]
  change 0 ≤ KcSq.kC2 ∧ KcSq.kC2 ≤ 1
  constructor
  · norm_num at h1
    linarith
  · linarith

/-- Crude bound for the singular series. -/
theorem singular_S_le (n : ℕ) : 0 ≤ S n ∧ S n ≤ 2 * 2 ^ n.primeFactors.card := by
  obtain ⟨hc0, hc1⟩ := singular_C2_bounds
  obtain ⟨hA1, hA2⟩ := singular_prod_bounds (n.primeFactors.filter (fun p => 2 < p))
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have hcard : (n.primeFactors.filter (fun p => 2 < p)).card ≤ n.primeFactors.card :=
    Finset.card_filter_le _ _
  have h2 : (2:ℝ) ^ (n.primeFactors.filter (fun p => 2 < p)).card ≤ 2 ^ n.primeFactors.card :=
    pow_le_pow_right₀ (by norm_num) hcard
  unfold S
  constructor
  · positivity
  · calc 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
        ≤ 2 * 1 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
      _ ≤ 2 * 2 ^ n.primeFactors.card := by linarith

/-- Bernoulli type upper bound. -/
theorem singular_tail_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (1+x)^k - 1 ≤ k * x * (1+x)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ (1+x)^(k+1) := one_le_pow₀ (by linarith)
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith : (0:ℝ) ≤ 1+x)
    have h3 := mul_le_mul_of_nonneg_left h1 hx
    push_cast
    rw [pow_succ] at h1 h3 ⊢
    nlinarith

/-- The tail product over the prime factors above P. -/
theorem singular_tau_bound (n P : ℕ) (hP : 2 ≤ P) :
    1 ≤ ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P),
        ((p : ℝ)-1)/((p : ℝ)-2) ∧
      ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P),
        ((p : ℝ)-1)/((p : ℝ)-2) ≤
      1 + 2 / (P:ℝ) * 4 ^ ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P)).card := by
  set L := (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P) with hL
  have hP' : (2:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
  have h1 : (0:ℝ) < (P:ℝ) - 1 := by linarith
  have hu0 : (0:ℝ) ≤ 1/((P:ℝ)-1) := (one_div_pos.mpr h1).le
  have hu1 : 1/((P:ℝ)-1) ≤ 1 := by
    rw [div_le_one h1]
    linarith
  have hu2 : 1/((P:ℝ)-1) ≤ 2/(P:ℝ) := by
    rw [div_le_div_iff₀ h1 (by linarith)]
    linarith
  have hmem : ∀ p ∈ L, P < p := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    omega
  refine ⟨Finset.one_le_prod₀ (fun p hp => (KcSq.singular_factor_bounds p P hP (hmem p hp)).1), ?_⟩
  have h := Finset.prod_le_prod₀ (s := L)
    (f := fun p : ℕ => ((p : ℝ)-1)/((p : ℝ)-2)) (g := fun _ => 1 + 1/((P:ℝ)-1))
    (fun p hp => le_trans zero_le_one (KcSq.singular_factor_bounds p P hP (hmem p hp)).1)
    (fun p hp => (KcSq.singular_factor_bounds p P hP (hmem p hp)).2)
  rw [Finset.prod_const] at h
  set x := 1/((P:ℝ)-1) with hx
  set k := L.card with hk
  have hb := singular_tail_pow x hu0 k
  have hpow : (1+x)^k ≤ 2^k := pow_le_pow_left₀ (by linarith) (by linarith) k
  have hk2 : (k:ℝ) ≤ 2^k := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    exact_mod_cast this.le
  have h4 : (4:ℝ)^k = 2^k * 2^k := by
    rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h2k : (0:ℝ) ≤ 2^k := by positivity
  have e1 : (k:ℝ) * x * (1+x)^k ≤ k * x * 2^k :=
    mul_le_mul_of_nonneg_left hpow (mul_nonneg hk0 hu0)
  have e2 : (k:ℝ) * x * 2^k ≤ 2^k * x * 2^k := by
    apply mul_le_mul_of_nonneg_right _ h2k
    exact mul_le_mul_of_nonneg_right hk2 hu0
  have e3 : (2:ℝ)^k * x * 2^k ≤ 2^k * (2/(P:ℝ)) * 2^k := by
    apply mul_le_mul_of_nonneg_right _ h2k
    exact mul_le_mul_of_nonneg_left hu2 h2k
  rw [h4]
  nlinarith

/-- Real core: comparison of the two forms. -/
theorem singular_real (c cP A τ P δ : ℝ) (hP : 2 ≤ P) (hcP : 0 < cP) (hcP1 : cP ≤ 1)
    (h1 : c ≤ cP) (h2 : cP * (1 - 2 / P) ≤ c) (hA : 0 ≤ A) (hτ1 : 1 ≤ τ) (hτ2 : τ ≤ 1 + δ) :
    |2 * c * (A * τ) - 2 * cP * A| ≤ 2 * A * (δ + 2 / P) := by
  have hP0 : (0:ℝ) < 2 / P := by positivity
  have hP1 : 2 / P ≤ 1 := by rw [div_le_one (by linarith)]; exact hP
  have hc0 : 0 ≤ c := le_trans (mul_nonneg hcP.le (by linarith)) h2
  have e : 2 * c * (A * τ) - 2 * cP * A = (2 * A) * (c * τ - cP) := by ring
  have hδ : 0 ≤ δ := by linarith
  have key : |c * τ - cP| ≤ δ + 2 / P := by
    rw [abs_le]
    constructor
    · have : c ≤ c * τ := le_mul_of_one_le_right hc0 hτ1
      nlinarith
    · have a1 : c * τ ≤ cP * τ := mul_le_mul_of_nonneg_right h1 (by linarith)
      have a2 : cP * τ - cP = cP * (τ - 1) := by ring
      have a3 : cP * (τ - 1) ≤ 1 * (τ - 1) := mul_le_mul_of_nonneg_right hcP1 (by linarith)
      linarith
  rw [e, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * A)]
  exact mul_le_mul_of_nonneg_left key (by linarith)

/-- Truncated Euler product against the singular series, for all even n. -/
theorem singular_euler (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n P : ℕ, 2 ≤ n → Even n → 1 ≤ P →
      |∏ p ∈ GoldbachDensity.primesThrough P, (1 + GoldbachDensity.localTerm n p) - S n| ≤
        K * (n : ℝ) ^ ε / Real.sqrt P := by
  obtain ⟨C, hC, hd⟩ := DigitGoldbachGridDivisorBound.divisor_bound (ε/2) (by linarith)
  refine ⟨1 + 8 * C^2, by positivity, ?_⟩
  intro n P hn he hP
  have hn0 : n ≠ 0 := by omega
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnpos : (0:ℝ) < (n:ℝ) := by linarith
  set ω := n.primeFactors.card with hω
  have h2ω : (2:ℝ)^ω ≤ C * (n:ℝ)^(ε/2) := by
    have h := singular_two_pow_le n hn0
    have h' : ((2 ^ ω : ℕ) : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith [hd n]
  have h4ω : (4:ℝ)^ω ≤ C^2 * (n:ℝ)^ε := by
    have e1 : (4:ℝ)^ω = (2^ω)^2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e2 : (C * (n:ℝ)^(ε/2))^2 = C^2 * (n:ℝ)^ε := by
      rw [mul_pow, sq ((n:ℝ)^(ε/2)), ← Real.rpow_add hnpos]
      congr 2; ring
    rw [e1, ← e2]
    exact pow_le_pow_left₀ (by positivity) h2ω 2
  have hnε : (1:ℝ) ≤ (n:ℝ)^ε := Real.one_le_rpow hn1 hε.le
  have hP1 : (1:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
  have hsq0 : 0 < Real.sqrt P := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hS0, hS1⟩ := singular_S_le n
  have h2ω4 : (2:ℝ)^ω ≤ 4^ω := pow_le_pow_left₀ (by norm_num) (by norm_num) ω
  rcases Nat.lt_or_ge P 2 with hP2 | hP2
  · have hPe : P = 1 := by omega
    subst hPe
    have hE : ∏ p ∈ GoldbachDensity.primesThrough 1, (1 + GoldbachDensity.localTerm n p) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      exfalso
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      have := hp2.two_le
      have := Finset.mem_range.mp hp1
      omega
    rw [hE]
    simp only [Nat.cast_one, Real.sqrt_one, div_one]
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  · have hn0' : 0 < n := by omega
    have hsplit := Finset.prod_filter_mul_prod_filter_not
      (n.primeFactors.filter (fun p => 2 < p)) (fun p => p ≤ P)
      (fun p : ℕ => ((p : ℝ)-1)/((p : ℝ)-2))
    obtain ⟨hτ1, hτ2⟩ := singular_tau_bound n P hP2
    obtain ⟨hA1, hA2⟩ := singular_prod_bounds
      ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ P))
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
    have hcP1 : KcSq.kC2P P ≤ 1 :=
      Finset.prod_le_one₀ (fun p _ => (KcSq.kTwin_pos_le p).1.le) (fun p _ => (KcSq.kTwin_pos_le p).2)
    have hP2' : (2:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP2
    have hreal := singular_real KcSq.kC2 (KcSq.kC2P P) _ _ (P:ℝ) _ hP2' (KcSq.kC2P_pos P) hcP1
      (KcSq.kC2_le_kC2P P) (KcSq.kC2P_mul_le_kC2 P hP2) (le_trans zero_le_one hA1) hτ1 hτ2
    rw [KcSq.finite_singular_identity n P hn0' he hP2]
    have hSe : S n = KcSq.kS n := rfl
    rw [hSe]
    unfold KcSq.kS
    rw [← hsplit, abs_sub_comm]
    refine le_trans hreal ?_
    set a := ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ P)).card with ha
    set k := ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P)).card with hk
    set A := ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ P),
      ((p : ℝ)-1)/((p : ℝ)-2) with hAdef
    have hak : a + k ≤ ω := by
      have := Finset.card_filter_add_card_filter_not
        (s := n.primeFactors.filter (fun p => 2 < p)) (fun p => p ≤ P)
      have h2 : (n.primeFactors.filter (fun p => 2 < p)).card ≤ n.primeFactors.card :=
        Finset.card_filter_le _ _
      omega
    have hA4 : A * 4^k ≤ 4^ω := by
      have b1 : A ≤ 4^a := le_trans hA2 (pow_le_pow_left₀ (by norm_num) (by norm_num) a)
      have b2 : (4:ℝ)^a * 4^k ≤ 4^ω := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hak
      have : A * 4^k ≤ 4^a * 4^k := mul_le_mul_of_nonneg_right b1 (by positivity)
      linarith
    have h4k : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
    have hP0 : (0:ℝ) < (P:ℝ) := by linarith
    have hsqP : Real.sqrt P ≤ P := by
      rw [Real.sqrt_le_left]
      · nlinarith
      · linarith
    have hmain : 2 * A * (2 / (P:ℝ) * 4^k + 2 / (P:ℝ)) ≤ 8 * A * 4^k / P := by
      simp only [div_eq_mul_inv]
      have hi : 0 < (P:ℝ)⁻¹ := by positivity
      have : 0 ≤ A := by linarith
      nlinarith [mul_nonneg this hi.le, mul_nonneg (mul_nonneg this hi.le) (sub_nonneg.mpr h4k)]
    refine le_trans hmain ?_
    have hnum : 8 * A * 4^k ≤ (1 + 8 * C^2) * (n:ℝ)^ε := by nlinarith
    calc 8 * A * 4^k / P ≤ (1 + 8 * C^2) * (n:ℝ)^ε / P :=
          div_le_div_of_nonneg_right hnum hP0.le
      _ ≤ (1 + 8 * C^2) * (n:ℝ)^ε / Real.sqrt P :=
          div_le_div_of_nonneg_left (by positivity) hsq0 hsqP

/-- The squarefree series is the truncated singular series. -/
theorem singular_sf_eq (n P : ℕ) :
    GoldbachTruncatedPrimeSupport.squarefreeSeries n P = GoldbachDensity.truncatedSingular n P := by
  rw [← GoldbachTruncatedPrimeSupport.support_series_eq_squarefree]
  unfold GoldbachTruncatedPrimeSupport.supportSeries GoldbachDensity.truncatedSingular
    GoldbachDensity.primesThrough
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  unfold GoldbachDensity.modulusOf GoldbachTruncatedPrimeSupport.modulus GoldbachDensity.localProduct
  split_ifs
  · apply Finset.prod_congr rfl
    intro p _
    unfold GoldbachTruncatedPrimeSupport.localWeight GoldbachDensity.localTerm
      GoldbachTruncatedPrimeSupport.positiveWeight GoldbachTruncatedPrimeSupport.negativeWeight
    split_ifs <;> ring
  · rfl

/-- Size of the singular series. -/
theorem S_bounds : (∀ n, 0 ≤ S n) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → S n ≤ C * (n : ℝ) ^ ε := by
  refine ⟨fun n => (singular_S_le n).1, ?_⟩
  intro ε hε
  obtain ⟨C, hC, hd⟩ := DigitGoldbachGridDivisorBound.divisor_bound ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro n hn
  have h := singular_two_pow_le n (by omega)
  have h' : ((2 ^ n.primeFactors.card : ℕ) : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast h
  push_cast at h'
  have := (singular_S_le n).2
  linarith [hd n]

/-- Truncation rate of the singular series for even n. -/
theorem singular_trunc (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n P : ℕ, 2 ≤ n → Even n → 1 ≤ P →
      ‖coefSum n P - ((S n : ℝ) : ℂ)‖ ≤ C * (n : ℝ) ^ ε / Real.sqrt P := by
  obtain ⟨C1, hC1, h1⟩ := GoldbachDensity.truncated_singular_error hε
  obtain ⟨K, hK, h2⟩ := singular_euler ε hε
  refine ⟨C1 + K, by positivity, ?_⟩
  intro n P hn he hP
  have e : coefSum n P = ((GoldbachTruncatedPrimeSupport.squarefreeSeries n P : ℝ) : ℂ) :=
    GoldbachTruncatedPrimeSupport.major_coefficient_series_eq_real n P
  rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, singular_sf_eq]
  have a1 := h1 n P (by omega) (by omega)
  have a2 := h2 n P hn he hP
  have tri := abs_sub_le (GoldbachDensity.truncatedSingular n P)
    (∏ p ∈ GoldbachDensity.primesThrough P, (1 + GoldbachDensity.localTerm n p)) (S n)
  have tri2 := abs_sub_comm (GoldbachDensity.truncatedSingular n P)
    (∏ p ∈ GoldbachDensity.primesThrough P, (1 + GoldbachDensity.localTerm n p))
  have e2 : (C1 + K) * (n : ℝ) ^ ε / Real.sqrt P =
      C1 * (n : ℝ) ^ ε / Real.sqrt P + K * (n : ℝ) ^ ε / Real.sqrt P := by ring
  rw [e2]
  linarith

-- @@ majG

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
theorem majG_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
theorem majG_norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
theorem majG_phase_int (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (k:ℝ) : ℝ)) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
theorem majG_phase_sub_le (x β : ℝ) : ‖phase (x + β) - phase x‖ ≤ 2 * Real.pi * |β| := by
  rw [majG_phase_add, show phase x * phase β - phase x = phase x * (phase β - 1) by ring, norm_mul,
    majG_norm_phase, one_mul]
  have h : phase β = Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) := by
    unfold phase; rw [mul_comm]
  rw [h]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
theorem majG_fourier (m : ℕ) (y : ℝ) :
    fourier (m:ℤ) ((y : ℝ) : AddCircle (1:ℝ)) = phase ((m:ℝ) * y) := by
  rw [fourier_coe_apply]
  unfold phase
  congr 1
  push_cast
  ring

theorem majG_abel_id (d f : ℕ → ℂ) (N1 : ℕ) (h1 : 1 ≤ N1) : ∀ N2, N1 ≤ N2 →
    ∑ m ∈ Finset.Icc N1 N2, d m * f m =
      (∑ k ∈ Finset.range (N2 + 1), d k) * f N2 - (∑ k ∈ Finset.range (N1 - 1 + 1), d k) * f N1 -
        ∑ m ∈ Finset.Ico N1 N2, (∑ k ∈ Finset.range (m + 1), d k) * (f (m + 1) - f m) := by
  intro N2 hN
  induction N2, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, sub_zero]
    have e : N1 - 1 + 1 = N1 := by omega
    rw [e, Finset.sum_range_succ]
    ring
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hN,
      Finset.sum_range_succ _ (N + 1)]
    ring

theorem majG_abel_bound (d f : ℕ → ℂ) (N1 N2 : ℕ) (h1 : 1 ≤ N1) (h12 : N1 ≤ N2) (B δ : ℝ)
    (hA : ∀ m, N1 - 1 ≤ m → m ≤ N2 → ‖∑ k ∈ Finset.range (m + 1), d k‖ ≤ B)
    (hf : ∀ m, ‖f m‖ ≤ 1) (hδ : ∀ m, ‖f (m + 1) - f m‖ ≤ δ) (hB : 0 ≤ B) :
    ‖∑ m ∈ Finset.Icc N1 N2, d m * f m‖ ≤ B * (2 + δ * ((N2 : ℝ) - N1)) := by
  rw [majG_abel_id d f N1 h1 N2 h12]
  have e1 : ‖(∑ k ∈ Finset.range (N2 + 1), d k) * f N2‖ ≤ B := by
    rw [norm_mul]
    calc _ ≤ B * 1 := mul_le_mul (hA N2 (by omega) le_rfl) (hf _) (norm_nonneg _) hB
      _ = B := mul_one B
  have e2 : ‖(∑ k ∈ Finset.range (N1 - 1 + 1), d k) * f N1‖ ≤ B := by
    rw [norm_mul]
    calc _ ≤ B * 1 := mul_le_mul (hA (N1 - 1) le_rfl (by omega)) (hf _) (norm_nonneg _) hB
      _ = B := mul_one B
  have e3 : ‖∑ m ∈ Finset.Ico N1 N2, (∑ k ∈ Finset.range (m + 1), d k) * (f (m + 1) - f m)‖ ≤
      ((N2 : ℝ) - N1) * (B * δ) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ m ∈ Finset.Ico N1 N2, B * δ := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hm' := Finset.mem_Ico.mp hm
          rw [norm_mul]
          exact mul_le_mul (hA m (by omega) (by omega)) (hδ m) (norm_nonneg _) hB
      _ = ((N2 : ℝ) - N1) * (B * δ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h12]
  calc _ ≤ ‖(∑ k ∈ Finset.range (N2 + 1), d k) * f N2 -
          (∑ k ∈ Finset.range (N1 - 1 + 1), d k) * f N1‖ +
        ‖∑ m ∈ Finset.Ico N1 N2, (∑ k ∈ Finset.range (m + 1), d k) * (f (m + 1) - f m)‖ :=
        norm_sub_le _ _
    _ ≤ (B + B) + ((N2 : ℝ) - N1) * (B * δ) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add e1 e2)
    _ = B * (2 + δ * ((N2 : ℝ) - N1)) := by ring

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
theorem majG_class (C : ℝ) (hC : 0 < C) (H : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (q r N1 N2 : ℕ) (hq : 0 < q) (hr : r < q) (hc : r.Coprime q) (h3 : 3 ≤ N1) (h12 : N1 ≤ N2)
    (β : ℝ) :
    ‖(∑ m ∈ (Finset.Icc N1 N2).filter (fun m => m % q = r),
        ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * phase ((m:ℝ) * β)) -
      (1 / ((q.totient : ℕ) : ℂ)) * ∑ m ∈ Finset.Icc N1 N2, phase ((m:ℝ) * β)‖ ≤
      (C * Real.sqrt N2 * (Real.log (2 * q * N2)) ^ 2 + 1) *
        (2 + 2 * Real.pi * |β| * ((N2:ℝ) - N1)) := by
  set d : ℕ → ℂ := fun k => (if k % q = r then ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) else 0) -
    1 / ((q.totient : ℕ) : ℂ) with hd
  have hsum : (∑ m ∈ (Finset.Icc N1 N2).filter (fun m => m % q = r),
        ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * phase ((m:ℝ) * β)) -
      (1 / ((q.totient : ℕ) : ℂ)) * ∑ m ∈ Finset.Icc N1 N2, phase ((m:ℝ) * β) =
      ∑ m ∈ Finset.Icc N1 N2, d m * phase ((m:ℝ) * β) := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [hd]
    split_ifs <;> ring
  rw [hsum]
  have htot : (1:ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hL0 : 0 ≤ Real.log (2 * (q:ℝ) * N2) := by
    apply Real.log_nonneg
    have : (1:ℝ) ≤ q := by exact_mod_cast hq
    have : (1:ℝ) ≤ N2 := by exact_mod_cast (show 1 ≤ N2 by omega)
    nlinarith
  refine majG_abel_bound d (fun m => phase ((m:ℝ) * β)) N1 N2 (by omega) h12 _ _ ?_
    (fun m => (majG_norm_phase _).le) ?_ (by positivity)
  · intro m hm1 hm2
    have hm2' : 2 ≤ m := by omega
    have hAm : (∑ k ∈ Finset.range (m + 1), d k) =
        ((((∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % q = r % q),
          ArithmeticFunction.vonMangoldt k) - (m:ℝ) / (q.totient : ℝ)) - 1 / (q.totient : ℝ) : ℝ) : ℂ) := by
      rw [Nat.mod_eq_of_lt hr]
      simp only [hd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.sum_filter]
      push_cast
      ring
    rw [hAm, Complex.norm_real, Real.norm_eq_abs]
    have hG := H q r m hq hc hm2'
    have hmono : C * Real.sqrt (m : ℝ) * (Real.log (2 * (q : ℝ) * (m : ℝ))) ^ 2 ≤
        C * Real.sqrt N2 * (Real.log (2 * q * N2)) ^ 2 := by
      have hmN : (m:ℝ) ≤ N2 := by exact_mod_cast hm2
      have hm1' : (2:ℝ) ≤ m := by exact_mod_cast hm2'
      have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
      have hl0 : 0 ≤ Real.log (2 * (q : ℝ) * (m : ℝ)) := Real.log_nonneg (by nlinarith)
      have hl : Real.log (2 * (q : ℝ) * (m : ℝ)) ≤ Real.log (2 * q * N2) :=
        Real.log_le_log (by positivity) (by gcongr)
      gcongr
    have hinv : 1 / (q.totient : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact htot
    have hinv0 : 0 ≤ 1 / (q.totient : ℝ) := by positivity
    calc _ ≤ |(∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % q = r % q),
          ArithmeticFunction.vonMangoldt k) - (m:ℝ) / (q.totient : ℝ)| + |1 / (q.totient : ℝ)| :=
          abs_sub _ _
      _ ≤ _ := by
          rw [abs_of_nonneg hinv0]
          linarith
  · intro m
    have e : ((((m + 1 : ℕ) : ℝ)) * β) = (m:ℝ) * β + β := by push_cast; ring
    show ‖phase (((m + 1 : ℕ) : ℝ) * β) - phase ((m:ℝ) * β)‖ ≤ _
    rw [e]
    exact majG_phase_sub_le _ _

theorem majG_w_le (m : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt m - w m := by
  unfold w
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]; simp
  · simp [ArithmeticFunction.vonMangoldt_nonneg]

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
theorem majG_pp (q r N1 N2 : ℕ) (β : ℝ) :
    ‖(∑ m ∈ (Finset.Icc N1 N2).filter (fun m => m % q = r), ((w m : ℝ) : ℂ) * phase ((m:ℝ) * β)) -
      ∑ m ∈ (Finset.Icc N1 N2).filter (fun m => m % q = r),
        ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * phase ((m:ℝ) * β)‖ ≤
      Chebyshev.psi N2 - Chebyshev.theta N2 := by
  rw [← Finset.sum_sub_distrib]
  have hpt : ∀ m : ℕ, ‖((w m:ℝ):ℂ) * phase ((m:ℝ) * β) -
      ((ArithmeticFunction.vonMangoldt m : ℝ):ℂ) * phase ((m:ℝ) * β)‖ =
      ArithmeticFunction.vonMangoldt m - w m := by
    intro m
    rw [← sub_mul, norm_mul, majG_norm_phase, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (majG_w_le m)]
  calc _ ≤ _ := norm_sum_le _ _
    _ = ∑ m ∈ (Finset.Icc N1 N2).filter (fun m => m % q = r),
          (ArithmeticFunction.vonMangoldt m - w m) := Finset.sum_congr rfl (fun m _ => hpt m)
    _ ≤ ∑ m ∈ Finset.Icc 0 N2, (ArithmeticFunction.vonMangoldt m - w m) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => majG_w_le m)
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        omega
    _ = Chebyshev.psi N2 - Chebyshev.theta N2 := by
        rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
          Finset.sum_sub_distrib, Finset.sum_filter]
        rfl

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
theorem majG_decomp (q a N1 N2 : ℕ) (hq : 0 < q) (β : ℝ) :
    Gw N1 N2 ((((a : ℝ) / q + β : ℝ)) : AddCircle (1:ℝ)) =
      ∑ r ∈ Finset.range q, phase ((r:ℝ) * a / q) *
        ∑ m ∈ (Finset.Icc N1 N2).filter (fun m => m % q = r), ((w m : ℝ) : ℂ) * phase ((m:ℝ) * β) := by
  unfold Gw
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => m % q) (t := Finset.range q)
    (fun m _ => Finset.mem_range.mpr (Nat.mod_lt m hq))]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmr : m % q = r := (Finset.mem_filter.mp hm).2
  rw [majG_fourier]
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have hm : (m:ℝ) = q * ((m / q : ℕ) : ℝ) + r := by
    rw [← hmr]; exact_mod_cast (Nat.div_add_mod m q).symm
  have key : (m:ℝ) * ((a:ℝ) / q + β) = ((r:ℝ) * a / q + (m:ℝ) * β) + (((m / q * a : ℕ) : ℤ) : ℝ) := by
    have e2 : (m:ℝ) * ((a:ℝ) / q) = ((r:ℝ) * a / q) + ((m / q : ℕ) : ℝ) * a := by
      rw [hm]; field_simp; ring
    rw [Int.cast_natCast, Nat.cast_mul]
    linear_combination e2
  rw [key, majG_phase_add, majG_phase_int, mul_one, majG_phase_add]
  ring

theorem majG_vanish (q r N1 N2 : ℕ) (hq : 0 < q) (hqN : q < N1) (hc : ¬ r.Coprime q) (m : ℕ)
    (hm : m ∈ (Finset.Icc N1 N2).filter (fun m => m % q = r)) : w m = 0 := by
  obtain ⟨hm1, hmr⟩ := Finset.mem_filter.mp hm
  have hmN := (Finset.mem_Icc.mp hm1).1
  unfold w
  rw [ite_eq_right_iff.mpr (fun hp => absurd hp ?_)]
  intro hp
  have hnc : ¬ Nat.Coprime m q := by
    intro h
    apply hc
    rw [← hmr]
    unfold Nat.Coprime at h ⊢
    rw [← Nat.gcd_rec q m, Nat.gcd_comm]
    exact h
  have hdvd : m ∣ q := by
    by_contra hd
    exact hnc ((Nat.Prime.coprime_iff_not_dvd hp).mpr hd)
  have := Nat.le_of_dvd hq hdvd
  omega

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
theorem majG_main (q a : ℕ) (hq : 0 < q) (hc : a.Coprime q) (T : ℂ) :
    (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ)) * T =
      ∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q),
        phase ((r:ℝ) * a / q) * (1 / ((q.totient : ℕ) : ℂ) * T) := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [← DigitGoldbachRationalGrid.model_coprime hc, DigitGoldbachGridArchive.model_eq_unitMean]
  unfold unitMean
  have hs : (∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q), phase ((r:ℝ) * ((a:ℝ) / q))) =
      ∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q), phase ((r:ℝ) * a / q) :=
    Finset.sum_congr rfl (fun r _ => by rw [mul_div_assoc])
  rw [← Finset.sum_mul, ← hs]
  ring

/-- Major arc approximation of the window sum (GRH via GrhProgressionError, Abel summation in
each reduced class mod q). -/
theorem window_major_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ (q a : ℕ), 0 < q → a < q → a.Coprime q →
      ∀ (N1 N2 : ℕ), 3 ≤ N1 → q < N1 → N1 ≤ N2 → ∀ β : ℝ,
        ‖Gw N1 N2 ((((a : ℝ) / q + β : ℝ)) : AddCircle (1:ℝ)) -
            (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ)) *
              ∑ m ∈ Finset.Icc N1 N2, Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase
                ((m : ℝ) * β)‖ ≤
          C * q * (1 + |β| * ((N2 : ℝ) - N1)) * Real.sqrt N2 * (Real.log (2 * q * N2)) ^ 2 := by
  obtain ⟨C, hC, H⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨7 * C + 9, by positivity, ?_⟩
  intro q a hq _haq hac N1 N2 h3 hqN h12 β
  set ph := Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase with hph
  set T : ℂ := ∑ m ∈ Finset.Icc N1 N2, ph ((m : ℝ) * β) with hT
  set Sw : ℕ → ℂ := fun r => ∑ m ∈ (Finset.Icc N1 N2).filter (fun m => m % q = r),
    ((w m : ℝ) : ℂ) * ph ((m:ℝ) * β) with hSw
  set L := Real.log (2 * (q:ℝ) * N2) with hL
  set u := |β| * ((N2 : ℝ) - N1) with hu
  set E : ℝ := 2 * Real.sqrt N2 * Real.log N2 +
    (C * Real.sqrt N2 * L ^ 2 + 1) * (2 + 2 * Real.pi * |β| * ((N2:ℝ) - N1)) with hE
  have hdec := majG_decomp q a N1 N2 hq β
  have hmain := majG_main q a hq hac T
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun r => r.Coprime q)
    (fun r => ph ((r:ℝ) * a / q) * Sw r)
  have hzero : ∑ r ∈ (Finset.range q).filter (fun r => ¬ r.Coprime q), ph ((r:ℝ) * a / q) * Sw r = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    have hnc := (Finset.mem_filter.mp hr).2
    have : Sw r = 0 := by
      refine Finset.sum_eq_zero (fun m hm => ?_)
      rw [majG_vanish q r N1 N2 hq hqN hnc m hm]
      simp
    rw [this, mul_zero]
  have hG : Gw N1 N2 ((((a : ℝ) / q + β : ℝ)) : AddCircle (1:ℝ)) -
      (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ)) * T =
      ∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q),
        ph ((r:ℝ) * a / q) * (Sw r - 1 / ((q.totient : ℕ) : ℂ) * T) := by
    rw [hdec, hmain, ← hsplit, hzero, add_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    ring
  rw [hG]
  have hcls : ∀ r ∈ (Finset.range q).filter (fun r => r.Coprime q),
      ‖ph ((r:ℝ) * a / q) * (Sw r - 1 / ((q.totient : ℕ) : ℂ) * T)‖ ≤ E := by
    intro r hr
    obtain ⟨hr1, hrc⟩ := Finset.mem_filter.mp hr
    rw [norm_mul, majG_norm_phase, one_mul]
    have h1 := majG_pp q r N1 N2 β
    have h2 := majG_class C hC H q r N1 N2 hq (Finset.mem_range.mp hr1) hrc h3 h12 β
    have h4 : Chebyshev.psi N2 - Chebyshev.theta N2 ≤ 2 * Real.sqrt N2 * Real.log N2 :=
      Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ N2 by omega))
    calc _ ≤ ‖Sw r - ∑ m ∈ (Finset.Icc N1 N2).filter (fun m => m % q = r),
            ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * ph ((m:ℝ) * β)‖ +
          ‖(∑ m ∈ (Finset.Icc N1 N2).filter (fun m => m % q = r),
            ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * ph ((m:ℝ) * β)) -
            1 / ((q.totient : ℕ) : ℂ) * T‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ E := by rw [hE]; linarith
  have hE0 : 0 ≤ E := by
    have : 0 ≤ Real.log N2 := Real.log_natCast_nonneg N2
    have : 0 ≤ ((N2:ℝ) - N1) := by
      have : (N1:ℝ) ≤ N2 := by exact_mod_cast h12
      linarith
    positivity
  have hsum : ‖∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q),
        ph ((r:ℝ) * a / q) * (Sw r - 1 / ((q.totient : ℕ) : ℂ) * T)‖ ≤ q * E := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hcls).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact (Finset.card_filter_le _ _).trans (Finset.card_range q).le
  refine hsum.trans ?_
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hN2 : (3:ℝ) ≤ N2 := by exact_mod_cast (show 3 ≤ N2 by omega)
  have hs1 : 1 ≤ Real.sqrt N2 := by
    rw [Real.one_le_sqrt]; linarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith
  have hLN : Real.log N2 ≤ L := Real.log_le_log (by positivity) (by nlinarith)
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hu0 : 0 ≤ u := by
    have : (N1:ℝ) ≤ N2 := by exact_mod_cast h12
    have : 0 ≤ ((N2:ℝ) - N1) := by linarith
    positivity
  have hpi := Real.pi_lt_d2
  have hX : 1 ≤ Real.sqrt N2 * L ^ 2 := by nlinarith
  have hEb : E ≤ (7 * C + 9) * (1 + u) * (Real.sqrt N2 * L ^ 2) := by
    have e1 : 2 * Real.sqrt N2 * Real.log N2 ≤ 2 * (Real.sqrt N2 * L ^ 2) := by
      have := mul_le_mul_of_nonneg_left (hLN.trans hLL) (by positivity : (0:ℝ) ≤ Real.sqrt N2)
      linarith
    have e2 : 2 + 2 * Real.pi * |β| * ((N2:ℝ) - N1) ≤ 7 * (1 + u) := by
      have : 2 * Real.pi * |β| * ((N2:ℝ) - N1) = 2 * Real.pi * u := by rw [hu]; ring
      rw [this]; nlinarith
    have e3 : C * Real.sqrt N2 * L ^ 2 + 1 ≤ (C + 1) * (Real.sqrt N2 * L ^ 2) := by nlinarith
    have e4 : (C * Real.sqrt N2 * L ^ 2 + 1) * (2 + 2 * Real.pi * |β| * ((N2:ℝ) - N1)) ≤
        ((C + 1) * (Real.sqrt N2 * L ^ 2)) * (7 * (1 + u)) := by
      have hd0 : 0 ≤ ((N2:ℝ) - N1) := by
        have : (N1:ℝ) ≤ N2 := by exact_mod_cast h12
        linarith
      have hc0 := mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.pi) (abs_nonneg β)) hd0
      apply mul_le_mul e3 e2 (by linarith) (by nlinarith)
    rw [hE]
    nlinarith
  calc (q:ℝ) * E ≤ q * ((7 * C + 9) * (1 + u) * (Real.sqrt N2 * L ^ 2)) :=
        mul_le_mul_of_nonneg_left hEb (by positivity)
    _ = _ := by rw [hu, hL]; ring

-- @@ majsum

section majsum_sec

open Finset MeasureTheory Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc
open scoped ComplexConjugate

theorem majsum_phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem majsum_norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem majsum_conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem majsum_harmonic (k : ℤ) :
    (∫ t in (-(1/2:ℝ))..(1/2:ℝ), phase ((k:ℝ)*t)) = if k=0 then 1 else 0 := by
  by_cases hk : k=0
  · subst k
    norm_num [phase]
  rw [ite_eq_right hk]
  let c : ℂ := k*(2*Real.pi*Complex.I)
  have hc : c≠0 := by
    have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    exact mul_ne_zero hk' (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hv (t : ℝ) : phase ((k:ℝ)*t)= Complex.exp (c*t) := by
    unfold phase c
    push_cast
    congr 1
    ring
  simp_rw [hv]
  rw [integral_exp_mul_complex hc]
  have he : Complex.exp (c*((1/2:ℝ):ℂ)) = Complex.exp (c*((-(1/2:ℝ)):ℂ)) := by
    calc
      _ = Complex.exp (c*((-(1/2:ℝ)):ℂ)+c) := by congr 1; push_cast; ring
      _ = _ := by rw [Complex.exp_add, show Complex.exp c=1 from
        Complex.exp_int_mul_two_pi_mul_I k, mul_one]
  rw [he, Complex.ofReal_neg, sub_self, zero_div]

theorem majsum_window_eq (N1 N2 : ℕ) (h : N1 ≤ N2) (β : ℝ) :
    ∑ m ∈ Icc N1 N2, phase ((m:ℝ)*β) = phase ((N1:ℝ)*β) * kernel (N2-N1) β := by
  have hI : Icc N1 N2 = Ico N1 N2.succ := by
    ext x
    simp only [mem_Icc, mem_Ico]
    omega
  rw [kernel, mul_sum, hI, sum_Ico_eq_sum_range,
    show N2.succ - N1 = N2 - N1 + 1 by omega]
  refine sum_congr rfl fun k _ => ?_
  rw [← majsum_phase_add]
  congr 1
  push_cast
  ring

theorem majsum_count (pl : Bool) (X N1 N2 n : ℕ) (hC : Contain pl X N1 N2 n) :
    (∑ k ∈ range (X+1), ∑ m ∈ Icc N1 N2,
      if (if pl then -(k:ℤ) else (k:ℤ)) + m - n = 0 then (1:ℂ) else 0) = (X:ℂ)+1 := by
  have inner : ∀ k ∈ range (X+1), (∑ m ∈ Icc N1 N2,
      if (if pl then -(k:ℤ) else (k:ℤ)) + m - n = 0 then (1:ℂ) else 0) = 1 := by
    intro k hk
    have hk' := mem_range.mp hk
    have he : ∀ m ∈ Icc N1 N2, ((if pl then -(k:ℤ) else (k:ℤ)) + m - n = 0 ↔
        (if pl then n + k else n - k) = m) := by
      intro m hm
      have := mem_Icc.mp hm
      unfold Contain at hC
      cases pl <;> simp at hC ⊢ <;> omega
    have hmem : (if pl then n + k else n - k) ∈ Icc N1 N2 := by
      rw [mem_Icc]
      unfold Contain at hC
      cases pl <;> simp at hC ⊢ <;> omega
    rw [sum_congr rfl (fun m hm => if_congr (he m hm) rfl rfl), sum_ite_eq,
      ite_eq_left_of_eq_true _ _ (eq_true hmem)]
  rw [sum_congr rfl inner]
  simp

theorem majsum_expand (pl : Bool) (X N1 N2 n : ℕ) (β : ℝ) :
    (if pl then conj (kernel X β) else kernel X β) * (∑ m ∈ Icc N1 N2, phase ((m:ℝ)*β)) *
      phase (-(n:ℝ)*β) = ∑ k ∈ range (X+1), ∑ m ∈ Icc N1 N2,
        phase ((((if pl then -(k:ℤ) else (k:ℤ)) + m - n : ℤ):ℝ) * β) := by
  have hK : (if pl then conj (kernel X β) else kernel X β) =
      ∑ k ∈ range (X+1), phase ((((if pl then -(k:ℤ) else (k:ℤ)) : ℤ):ℝ) * β) := by
    cases pl
    · simp [kernel]
    · simp only [kernel, map_sum, majsum_conj_phase, ite_true]
      refine sum_congr rfl fun k _ => ?_
      congr 1
      push_cast
      ring
  rw [hK, sum_mul, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [← majsum_phase_add, ← majsum_phase_add]
  congr 1
  push_cast
  ring

theorem majsum_full (pl : Bool) (X N1 N2 n : ℕ) (hC : Contain pl X N1 N2 n) :
    (∫ β in (-(1/2:ℝ))..(1/2:ℝ), (if pl then conj (kernel X β) else kernel X β) *
      (∑ m ∈ Icc N1 N2, phase ((m:ℝ)*β)) * phase (-(n:ℝ)*β)) = (X:ℂ)+1 := by
  simp_rw [majsum_expand]
  have hi (k m : ℕ) : IntervalIntegrable (fun β : ℝ =>
      phase ((((if pl then -(k:ℤ) else (k:ℤ)) + m - n : ℤ):ℝ) * β)) volume (-(1/2:ℝ)) (1/2:ℝ) := by
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop
  have houter (k : ℕ) : IntervalIntegrable (fun β : ℝ => ∑ m ∈ Icc N1 N2,
      phase ((((if pl then -(k:ℤ) else (k:ℤ)) + m - n : ℤ):ℝ) * β)) volume (-(1/2:ℝ)) (1/2:ℝ) := by
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun k _ => houter k)]
  simp_rw [intervalIntegral.integral_finsetSum (fun m _ => hi _ m), majsum_harmonic]
  exact majsum_count pl X N1 N2 n hC

theorem majsum_pointwise (pl : Bool) (X N1 N2 n : ℕ) (hN : N1 ≤ N2) (β : ℝ)
    (ht : |β| ≤ 1/2) (h0 : β ≠ 0) :
    ‖(if pl then conj (kernel X β) else kernel X β) *
      (∑ m ∈ Icc N1 N2, phase ((m:ℝ)*β)) * phase (-(n:ℝ)*β)‖ ≤ (1/4) * β^(-2:ℤ) := by
  have hK : ‖(if pl then conj (kernel X β) else kernel X β)‖ ≤ 1/(2*|β|) := by
    have := GoldbachSharpMajorModel.kernel_decay X β ht h0
    cases pl
    · simpa using this
    · simpa [Complex.norm_conj] using this
  have hW : ‖∑ m ∈ Icc N1 N2, phase ((m:ℝ)*β)‖ ≤ 1/(2*|β|) := by
    rw [majsum_window_eq N1 N2 hN, norm_mul, majsum_norm_phase, one_mul]
    exact GoldbachSharpMajorModel.kernel_decay _ β ht h0
  rw [norm_mul, norm_mul, majsum_norm_phase, mul_one]
  have hb : 0 < |β| := abs_pos.mpr h0
  calc _ ≤ (1/(2*|β|)) * (1/(2*|β|)) := mul_le_mul hK hW (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [zpow_neg, zpow_two, ← abs_mul_abs_self β]
      field_simp
      ring

theorem majsum_tail (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (hzero : 0 ∉ Set.Icc a b) (hb : ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ (1/4) * t^(-2:ℤ)) :
    ‖∫ t in a..b, g t‖ ≤ (1/4) * (a⁻¹ - b⁻¹) := by
  have hz : (0:ℝ) ∉ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
  calc
    _ ≤ ∫ t in a..b, ‖g t‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..b, (1/4) * t^(-2:ℤ) := intervalIntegral.integral_mono_on hab
      (hg.norm.intervalIntegrable _ _)
      ((intervalIntegral.intervalIntegrable_zpow (.inr hz)).const_mul _) hb
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, hz⟩)]
      norm_num
      ring

theorem majsum_kernel_mass (pl : Bool) (X N1 N2 n : ℕ) (hC : Contain pl X N1 N2 n) (w0 : ℝ)
    (hw0 : 0 < w0) (hw1 : w0 ≤ 1/2) :
    ‖(∫ β in -w0..w0, (if pl then conj (kernel X β) else kernel X β) *
      (∑ m ∈ Icc N1 N2, phase ((m:ℝ)*β)) * phase (-(n:ℝ)*β)) - ((X:ℂ)+1)‖ ≤ 1/w0 := by
  have hN : N1 ≤ N2 := by unfold Contain at hC; cases pl <;> simp at hC <;> omega
  let f := fun β : ℝ => (if pl then conj (kernel X β) else kernel X β) *
      (∑ m ∈ Icc N1 N2, phase ((m:ℝ)*β)) * phase (-(n:ℝ)*β)
  have hc : Continuous f := by
    have hk : Continuous (kernel X) := by unfold kernel phase; fun_prop
    have hw : Continuous (fun β : ℝ => ∑ m ∈ Icc N1 N2, phase ((m:ℝ)*β)) := by
      unfold phase; fun_prop
    have hp : Continuous (fun β : ℝ => phase (-(n:ℝ)*β)) := by unfold phase; fun_prop
    cases pl
    · simp only [f, Bool.false_eq_true, ite_false]
      exact (hk.mul hw).mul hp
    · simp only [f, ite_true]
      exact ((Complex.continuous_conj.comp hk).mul hw).mul hp
  have low : -(1/2:ℝ) ≤ -w0 := by linarith
  have h₁ := majsum_tail f hc low
    (show (0:ℝ) ∉ Set.Icc (-(1/2:ℝ)) (-w0) from fun h => (by linarith only [h.2,hw0]))
    (fun t ht => majsum_pointwise pl X N1 N2 n hN t
      (abs_le.mpr ⟨ht.1, by linarith only [ht.2,hw0]⟩) (by intro h; linarith only [ht.2, hw0, h]))
  have h₂ := majsum_tail f hc hw1
    (show (0:ℝ) ∉ Set.Icc w0 (1/2) from fun h => (by linarith only [h.1,hw0]))
    (fun t ht => majsum_pointwise pl X N1 N2 n hN t
      (abs_le.mpr ⟨by linarith only [ht.1,hw0], ht.2⟩) (by intro h; linarith only [ht.1, hw0, h]))
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) (-(1/2:ℝ)) (-w0)) (hc.intervalIntegrable (-w0) w0)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) (-(1/2:ℝ)) w0) (hc.intervalIntegrable w0 (1/2))
  have hperiod : (∫ t in -(1/2:ℝ)..(1/2:ℝ), f t) = (X:ℂ)+1 := majsum_full pl X N1 N2 n hC
  have hs : (∫ t in -w0..w0, f t) - ((X:ℂ)+1) =
      -((∫ t in -(1/2:ℝ)..(-w0), f t)+(∫ t in w0..(1/2:ℝ), f t)) := by
    linear_combination hs1 + hs2 + hperiod
  change ‖(∫ t in -w0..w0, f t) - ((X:ℂ)+1)‖ ≤ _
  rw [hs, norm_neg]
  apply (norm_add_le _ _).trans
  have h := add_le_add h₁ h₂
  have e1 : (-(1/2:ℝ))⁻¹ = -2 := by norm_num
  have e2 : ((1/2:ℝ))⁻¹ = 2 := by norm_num
  rw [e1, e2, inv_neg] at h
  have hw' : 0 < w0⁻¹ := inv_pos.mpr hw0
  rw [show (1:ℝ)/w0 = w0⁻¹ from one_div w0]
  linarith only [h, hw']

theorem majsum_ram_one (q : ℕ) : ram q 1 = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ k =>
      rw [ram_primePower p k 1 hp, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      have h1 : ¬ p ^ (k+1) ∣ 1 := by
        intro h
        have := Nat.le_of_dvd one_pos h
        have h2 : p ≤ p ^ (k+1) := Nat.le_self_pow (by omega) p
        have := hp.two_le
        omega
      rw [ite_eq_right h1]
      cases k with
      | zero => simp
      | succ k =>
        have h3 : ¬ p ^ (k+1) ∣ 1 := by
          intro h
          have := Nat.le_of_dvd one_pos h
          have h2 : p ≤ p ^ (k+1) := Nat.le_self_pow (by omega) p
          have := hp.two_le
          omega
        simp [h3]
  | coprime q r hq hr hqr iq ir =>
    rw [ram_mul (by omega) (by omega) hqr, iq, ir,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hqr]
    push_cast
    ring

theorem majsum_unitMean {q a : ℕ} (h : a.Coprime q) :
    unitMean q a = ((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ) := by
  rw [unitMean_eq_ram h, majsum_ram_one]

theorem majsum_filter_card (q : ℕ) :
    ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  apply filter_congr
  intro a _
  exact Nat.coprime_comm

theorem majsum_mq_norm (q : ℕ) :
    ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ)‖ ≤ 1 / (q.totient : ℝ) := by
  rw [norm_div, Complex.norm_natCast, Complex.norm_intCast, ← Int.cast_abs]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q)))
    (Nat.cast_nonneg _)

theorem majsum_mq_conj (q : ℕ) :
    conj (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ) := by
  rw [map_div₀, map_intCast, map_natCast]

theorem majsum_ram_norm (q n : ℕ) : ‖ram q n‖ ≤ (q.totient : ℝ) := by
  unfold ram
  refine (norm_sum_le _ _).trans ?_
  simp only [majsum_norm_phase, sum_const, majsum_filter_card, nsmul_eq_mul, mul_one]
  exact le_rfl

theorem majsum_coef_norm (q n : ℕ) (hq : 0 < q) :
    ‖coefficient q n‖ ≤ 1 / (q.totient : ℝ) := by
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold coefficient
  rw [majsum_ram_one, norm_mul, norm_pow, Complex.norm_conj]
  have h1 := majsum_mq_norm q
  have h2 := majsum_ram_norm q n
  calc _ ≤ (1 / (q.totient : ℝ))^2 * q.totient :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2 (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

theorem majsum_inv_sqrt_sum (P : ℕ) :
    ∑ q ∈ Icc 1 P, 1 / Real.sqrt q ≤ 2 * Real.sqrt P := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [sum_Icc_succ_top (by omega)]
    have ha := Real.sqrt_nonneg (P:ℝ)
    have hb : 0 < Real.sqrt ((P+1:ℕ):ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hab : Real.sqrt ((P+1:ℕ):ℝ) ^ 2 = Real.sqrt (P:ℝ) ^ 2 + 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have key : 2 * Real.sqrt P + 1 / Real.sqrt ((P+1:ℕ):ℝ) ≤ 2 * Real.sqrt ((P+1:ℕ):ℝ) := by
      have : 1 / Real.sqrt ((P+1:ℕ):ℝ) ≤ 2 * Real.sqrt ((P+1:ℕ):ℝ) - 2 * Real.sqrt P := by
        rw [div_le_iff₀ hb]
        nlinarith [sq_nonneg (Real.sqrt ((P+1:ℕ):ℝ) - Real.sqrt P)]
      linarith
    linarith

theorem majsum_coefSum_bound : ∃ R : ℝ, 0 < R ∧ ∀ n P : ℕ,
    ‖coefSum n P‖ ≤ 2 * R * Real.sqrt P := by
  obtain ⟨R, hR, H⟩ := GoldbachDensity.totient_ratio_bound (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨R, hR, fun n P => ?_⟩
  unfold coefSum
  refine (norm_sum_le _ _).trans ?_
  have hq : ∀ q ∈ Icc 1 P, ‖coefficient q n‖ ≤ R * (1 / Real.sqrt q) := by
    intro q hq
    have hq0 : 0 < q := by have := mem_Icc.mp hq; omega
    have hqr : (0:ℝ) < q := by exact_mod_cast hq0
    have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    refine (majsum_coef_norm q n hq0).trans ?_
    have h := H q hq0
    rw [← Real.sqrt_eq_rpow, div_le_iff₀ hφ] at h
    have hs := Real.sqrt_pos.mpr hqr
    have hss := Real.mul_self_sqrt hqr.le
    rw [div_le_iff₀ hφ]
    rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hs]
    nlinarith
  calc _ ≤ ∑ q ∈ Icc 1 P, R * (1 / Real.sqrt q) := sum_le_sum hq
    _ = R * ∑ q ∈ Icc 1 P, 1 / Real.sqrt q := by rw [mul_sum]
    _ ≤ R * (2 * Real.sqrt P) := mul_le_mul_of_nonneg_left (majsum_inv_sqrt_sum P) hR.le
    _ = _ := by ring

theorem majsum_fourier_coe (m : ℤ) (x : ℝ) :
    fourier m (x : AddCircle (1:ℝ)) = phase ((m:ℝ) * x) := by
  rw [fourier_coe_apply, phase]
  congr 1
  push_cast
  ring

theorem majsum_fourier_norm (m : ℤ) (x : AddCircle (1:ℝ)) : ‖fourier m x‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

theorem majsum_Fsgn_false (X : ℕ) (x : ℝ) : Fsgn false X (x : AddCircle (1:ℝ)) = primeSum X x := by
  unfold Fsgn primeSum
  simp only [Bool.false_eq_true, ite_false, majsum_fourier_coe]
  apply sum_subset
  · intro k hk
    have := mem_Icc.mp hk
    exact mem_range.mpr (by omega)
  · intro k hk hk'
    have hk0 : k = 0 := by
      have := mem_range.mp hk
      by_contra h0
      exact hk' (mem_Icc.mpr ⟨by omega, by omega⟩)
    subst hk0
    simp [w]

theorem majsum_Fsgn_true (X : ℕ) (α : AddCircle (1:ℝ)) : Fsgn true X α = conj (Fsgn false X α) := by
  unfold Fsgn
  simp only [ite_true, Bool.false_eq_true, ite_false, map_sum, map_mul, Complex.conj_ofReal]
  refine sum_congr rfl fun t _ => ?_
  rw [fourier_neg]

theorem majsum_w_le (m N : ℕ) (hm : 0 < m) (hmN : m ≤ N) : w m ≤ Real.log N := by
  unfold w
  split_ifs
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmN)
  · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))

theorem majsum_w_nonneg (m : ℕ) : 0 ≤ w m := by
  unfold w
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

theorem majsum_Gw_bound (N1 N2 : ℕ) (h1 : 1 ≤ N1) (h12 : N1 ≤ N2) (α : AddCircle (1:ℝ)) :
    ‖Gw N1 N2 α‖ ≤ ((N2:ℝ) + 1 - N1) * Real.log N2 := by
  unfold Gw
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ m ∈ Icc N1 N2, ‖((w m : ℝ) : ℂ) * fourier (m:ℤ) α‖ ≤ Real.log N2 := by
    intro m hm
    have := mem_Icc.mp hm
    rw [norm_mul, majsum_fourier_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (majsum_w_nonneg m)]
    exact majsum_w_le m N2 (by omega) this.2
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
  apply le_of_eq
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem majsum_kernel_triv (X : ℕ) (t : ℝ) : ‖kernel X t‖ ≤ (X:ℝ) + 1 := by
  unfold kernel
  refine (norm_sum_le _ _).trans ?_
  simp [majsum_norm_phase]

theorem majsum_kernel_weighted (X : ℕ) (t D : ℝ) (ht : |t| ≤ 1/2) (hD : 0 ≤ D) :
    ‖kernel X t‖ * (1 + |t| * D) ≤ (X:ℝ) + 1 + D / 2 := by
  have h1 := majsum_kernel_triv X t
  have h2 : ‖kernel X t‖ * |t| ≤ 1/2 := by
    by_cases h0 : t = 0
    · subst h0
      simp
    · have hk := GoldbachSharpMajorModel.kernel_decay X t ht h0
      have hb : 0 < |t| := abs_pos.mpr h0
      rw [le_div_iff₀ (by positivity)] at hk
      linarith
  nlinarith

theorem majsum_prod_bound (F G K W E m : ℂ) (hE : ‖E‖ = 1) :
    ‖F * G * E - m^2 * (K * W * E)‖ ≤ ‖F - m * K‖ * ‖G‖ + ‖m‖ * ‖K‖ * ‖G - m * W‖ := by
  have he : F * G * E - m^2 * (K * W * E) = ((F - m * K) * G + m * K * (G - m * W)) * E := by ring
  rw [he, norm_mul, hE, mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul]

theorem majsum_F_err (pl : Bool) (X q a P : ℕ) (h D : ℝ) (hD : 0 < D)
    (HD : GoldbachSharpMinor.RationalPointwise X D) (hq : 1 ≤ q) (hqP : q ≤ P) (ha : a < q)
    (hc : a.Coprime q) (hP : 1 ≤ P) (hPh : 4 * (P:ℝ)^4 ≤ h) (hPX : P^2 ≤ X) (hXh : (X:ℝ) ≤ h)
    (hX4 : 4 ≤ X) (N2 : ℕ) (hhN2 : h ≤ N2) (t : ℝ) (ht : |t| ≤ (P:ℝ)/h) :
    ‖Fsgn pl X (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) -
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ) *
        (if pl then conj (kernel X t) else kernel X t)‖ ≤
      Real.sqrt (2*D) * P * Real.sqrt h * (1 + Real.log N2)^2 := by
  have : NeZero q := ⟨by omega⟩
  have hmod := DigitGoldbachRationalGrid.model_coprime (q := q) (a := a) hc
  have heq : ‖Fsgn pl X (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) -
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ) *
        (if pl then conj (kernel X t) else kernel X t)‖ =
      ‖primeSum X ((a:ℝ)/q + t) - DigitGoldbachRationalGrid.model q (a:ZMod q) * kernel X t‖ := by
    rw [hmod]
    cases pl
    · simp only [majsum_Fsgn_false, Bool.false_eq_true, ite_false]
    · simp only [majsum_Fsgn_true, majsum_Fsgn_false, ite_true]
      rw [show ((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ) * conj (kernel X t) =
          conj (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ) * kernel X t) by
        rw [map_mul, majsum_mq_conj], ← map_sub, Complex.norm_conj]
  rw [heq]
  have hP1 : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqP' : (q:ℝ) ≤ P := by exact_mod_cast hqP
  have hX4' : (4:ℝ) ≤ X := by exact_mod_cast hX4
  have hPX' : (P:ℝ)^2 ≤ X := by exact_mod_cast hPX
  have hP4 : (1:ℝ) ≤ (P:ℝ)^4 := one_le_pow₀ hP1
  have hh0 : 0 < h := by linarith
  have hsx : (P:ℝ) ≤ Real.sqrt X := Real.le_sqrt_of_sq_le hPX'
  have hsh : 2 * (P:ℝ)^2 ≤ Real.sqrt h := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsxh : Real.sqrt X ≤ Real.sqrt h := Real.sqrt_le_sqrt hXh
  have hshh := Real.mul_self_sqrt hh0.le
  have hsx0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
  have hqs : (q:ℝ) ≤ Real.sqrt X := hqP'.trans hsx
  have hβ : |t| ≤ 1 / ((q:ℝ) * Real.sqrt X) := by
    refine ht.trans ?_
    rw [div_le_div_iff₀ hh0 (by positivity), one_mul]
    have h1 : (q:ℝ) * Real.sqrt X * P ≤ P * Real.sqrt h * P := by
      have := mul_le_mul hqP' hsxh hsx0.le (by positivity)
      nlinarith
    have h2 : (P:ℝ) * Real.sqrt h * P ≤ h := by nlinarith [Real.sqrt_nonneg h]
    linarith
  have Hp := HD q a ha hc hqs t hβ
  have hXt : (X:ℝ) * |t| ≤ P := by
    calc (X:ℝ) * |t| ≤ h * ((P:ℝ)/h) := mul_le_mul hXh ht (abs_nonneg _) hh0.le
      _ = P := by field_simp
  have hlogX : 0 ≤ 1 + Real.log X := by
    have := Real.log_nonneg (show (1:ℝ) ≤ X by linarith); linarith
  have hlogXL : 1 + Real.log X ≤ 1 + Real.log N2 := by
    have := Real.log_le_log (by linarith) (hXh.trans hhN2); linarith
  have hL4 : (1 + Real.log X)^4 ≤ (1 + Real.log N2)^4 := pow_le_pow_left₀ hlogX hlogXL 4
  have hbig : D * (X:ℝ) * q * (1 + (X:ℝ) * |t|) * (1 + Real.log X)^4 ≤
      (Real.sqrt (2*D) * P * Real.sqrt h * (1 + Real.log N2)^2)^2 := by
    have e : (Real.sqrt (2*D) * P * Real.sqrt h * (1 + Real.log N2)^2)^2 =
        2 * D * (P:ℝ)^2 * h * (1 + Real.log N2)^4 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hh0.le]
      ring
    rw [e]
    have a1 : D * (X:ℝ) * q ≤ D * h * P := by
      have := mul_le_mul hXh hqP' (by positivity) hh0.le
      nlinarith
    have a2 : (1 + (X:ℝ) * |t|) ≤ 2 * P := by linarith
    have a3 := mul_le_mul a1 a2 (by positivity) (by positivity)
    have a4 := mul_le_mul a3 hL4 (by positivity) (by positivity)
    nlinarith
  have hfin := Hp.trans hbig
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hfin

theorem majsum_arc_point (pl : Bool) (X N1 N2 n q a P : ℕ) (h D Cg : ℝ) (hD : 0 < D) (hCg : 0 < Cg)
    (HD : GoldbachSharpMinor.RationalPointwise X D)
    (HG : ∀ β : ℝ, ‖Gw N1 N2 ((((a : ℝ) / q + β : ℝ)) : AddCircle (1:ℝ)) -
            (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ)) *
              ∑ m ∈ Icc N1 N2, phase ((m : ℝ) * β)‖ ≤
          Cg * q * (1 + |β| * ((N2 : ℝ) - N1)) * Real.sqrt N2 * (Real.log (2 * q * N2)) ^ 2)
    (hq : 1 ≤ q) (hqP : q ≤ P) (ha : a < q) (hc : a.Coprime q) (hP : 1 ≤ P)
    (hPh : 4 * (P:ℝ)^4 ≤ h) (hPX : P^2 ≤ X) (hXh : (X:ℝ) ≤ h) (hX4 : 4 ≤ X) (hN1 : 3 ≤ N1)
    (hPN1 : P < N1) (hN12 : N1 ≤ N2) (hN2 : (N2:ℝ) ≤ N1 + 6*h) (hhN2 : h ≤ N2)
    (t : ℝ) (ht : |t| ≤ (P:ℝ)/h) :
    ‖Fsgn pl X (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) * Gw N1 N2 (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) *
        fourier (-(n:ℤ)) (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) -
      (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ))^2 *
        phase (-(n:ℝ) * ((a:ℝ)/q)) *
        ((if pl then conj (kernel X t) else kernel X t) * (∑ m ∈ Icc N1 N2, phase ((m:ℝ)*t)) *
          phase (-(n:ℝ)*t))‖ ≤
      Real.sqrt (2*D) * P * Real.sqrt h * (1 + Real.log N2)^2 * (7 * h * (1 + Real.log N2)) +
        1 / (q.totient:ℝ) * (45 * Cg * P * h * Real.sqrt N2 * (1 + Real.log N2)^2) := by
  have hF := majsum_F_err pl X q a P h D hD HD hq hqP ha hc hP hPh hPX hXh hX4 N2 hhN2 t ht
  have hGm := HG t
  set mq := ((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ) with hmq
  set K := (if pl then conj (kernel X t) else kernel X t) with hKdef
  set W := ∑ m ∈ Icc N1 N2, phase ((m:ℝ)*t) with hW
  set x : AddCircle (1:ℝ) := (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) with hx
  have hE : fourier (-(n:ℤ)) x = phase (-(n:ℝ) * ((a:ℝ)/q)) * phase (-(n:ℝ)*t) := by
    rw [hx, majsum_fourier_coe, ← majsum_phase_add]
    congr 1
    push_cast
    ring
  have hrw : mq^2 * phase (-(n:ℝ) * ((a:ℝ)/q)) * (K * W * phase (-(n:ℝ)*t)) =
      mq^2 * (K * W * fourier (-(n:ℤ)) x) := by
    rw [hE]
    ring
  rw [hrw]
  refine (majsum_prod_bound _ _ _ _ _ _ (majsum_fourier_norm _ _)).trans ?_
  have hP1 : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hP4 : (P:ℝ) ≤ (P:ℝ)^4 := by
    calc (P:ℝ) = (P:ℝ)^1 := (pow_one _).symm
      _ ≤ (P:ℝ)^4 := pow_le_pow_right₀ hP1 (by norm_num)
  have hh1 : 4 * (P:ℝ) ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hN2r : (3:ℝ) ≤ N2 := by exact_mod_cast (show 3 ≤ N2 by omega)
  have hlogN : 0 ≤ Real.log N2 := Real.log_nonneg (by linarith)
  have hG : ‖Gw N1 N2 x‖ ≤ 7 * h * (1 + Real.log N2) := by
    refine (majsum_Gw_bound N1 N2 (by omega) hN12 x).trans ?_
    have hN12r : (N1:ℝ) ≤ N2 := by exact_mod_cast hN12
    exact mul_le_mul (by linarith) (by linarith) hlogN (by positivity)
  have hm : ‖mq‖ ≤ 1 / (q.totient:ℝ) := majsum_mq_norm q
  have hK : ‖K‖ = ‖kernel X t‖ := by
    rw [hKdef]
    cases pl
    · simp only [Bool.false_eq_true, ite_false]
    · simp only [ite_true, Complex.norm_conj]
  have hhalf : |t| ≤ 1/2 := by
    refine ht.trans ?_
    rw [div_le_iff₀ hh0]
    linarith
  have hDN : (0:ℝ) ≤ (N2:ℝ) - N1 := by
    have : (N1:ℝ) ≤ N2 := by exact_mod_cast hN12
    linarith
  have hKw : ‖kernel X t‖ * (1 + |t| * ((N2:ℝ) - N1)) ≤ 5 * h := by
    refine (majsum_kernel_weighted X t _ hhalf hDN).trans ?_
    linarith
  have hlog : (Real.log (2 * q * N2))^2 ≤ 9 * (1 + Real.log N2)^2 := by
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hqN : (q:ℝ) ≤ N2 := by exact_mod_cast (show q ≤ N2 by omega)
    have h2 : 2 * (q:ℝ) ≤ (N2:ℝ)^2 := by nlinarith
    have h3 : 2 * (q:ℝ) * N2 ≤ (N2:ℝ)^3 := by
      have := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ N2 by linarith)
      linarith [show (N2:ℝ)^2 * N2 = (N2:ℝ)^3 by ring]
    have hl0 : 0 ≤ Real.log (2 * q * N2) := Real.log_nonneg (by nlinarith)
    have hl1 : Real.log (2 * q * N2) ≤ 3 * Real.log N2 := by
      calc Real.log (2 * q * N2) ≤ Real.log ((N2:ℝ)^3) := Real.log_le_log (by positivity) h3
        _ = 3 * Real.log N2 := by rw [Real.log_pow]; norm_num
    nlinarith
  have t1 := mul_le_mul hF hG (norm_nonneg _) (by positivity)
  have hφ : (0:ℝ) < 1 / (q.totient:ℝ) := by
    have : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    positivity
  have hqP' : (q:ℝ) ≤ P := by exact_mod_cast hqP
  have hsN := Real.sqrt_nonneg (N2:ℝ)
  have t2 : ‖mq‖ * ‖K‖ * ‖Gw N1 N2 x - mq * W‖ ≤
      1 / (q.totient:ℝ) * (45 * Cg * P * h * Real.sqrt N2 * (1 + Real.log N2)^2) := by
    rw [hK]
    calc ‖mq‖ * ‖kernel X t‖ * ‖Gw N1 N2 x - mq * W‖ ≤
        1 / (q.totient:ℝ) * (‖kernel X t‖ * (Cg * q * (1 + |t| * ((N2 : ℝ) - N1)) * Real.sqrt N2 *
          (Real.log (2 * q * N2)) ^ 2)) := by
          rw [mul_assoc]
          exact mul_le_mul hm (mul_le_mul_of_nonneg_left hGm (norm_nonneg _))
            (by positivity) hφ.le
      _ = 1 / (q.totient:ℝ) * ((Cg * q * Real.sqrt N2 * (Real.log (2 * q * N2)) ^ 2) *
          (‖kernel X t‖ * (1 + |t| * ((N2 : ℝ) - N1)))) := by ring
      _ ≤ 1 / (q.totient:ℝ) * ((Cg * P * Real.sqrt N2 * (9 * (1 + Real.log N2)^2)) * (5 * h)) := by
          apply mul_le_mul_of_nonneg_left _ hφ.le
          apply mul_le_mul _ hKw (by positivity) (by positivity)
          apply mul_le_mul _ hlog (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right _ hsN
          exact mul_le_mul_of_nonneg_left hqP' hCg.le
      _ = _ := by ring
  linarith

theorem majsum_model_cont (pl : Bool) (X N1 N2 n : ℕ) :
    Continuous (fun t : ℝ => (if pl then conj (kernel X t) else kernel X t) *
      (∑ m ∈ Icc N1 N2, phase ((m:ℝ)*t)) * phase (-(n:ℝ)*t)) := by
  have hk : Continuous (kernel X) := by unfold kernel phase; fun_prop
  have hw : Continuous (fun β : ℝ => ∑ m ∈ Icc N1 N2, phase ((m:ℝ)*β)) := by
    unfold phase; fun_prop
  have hp : Continuous (fun β : ℝ => phase (-(n:ℝ)*β)) := by unfold phase; fun_prop
  cases pl
  · simp only [Bool.false_eq_true, ite_false]
    exact (hk.mul hw).mul hp
  · simp only [ite_true]
    exact ((Complex.continuous_conj.comp hk).mul hw).mul hp

theorem majsum_double_sum (P : ℕ) (T1 T2 c : ℝ) (hT1 : 0 ≤ T1) (hc : 0 ≤ c)
    (g : ℕ → ℕ → ℝ)
    (hg : ∀ q ∈ Icc 1 P, ∀ a ∈ (range q).filter (fun a => a.Coprime q),
      g q a ≤ (T1 + 1 / (q.totient:ℝ) * T2) * c) :
    ∑ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q), g q a ≤
      P * (P * T1 + T2) * c := by
  have inner : ∀ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q), g q a ≤
      (P * T1 + T2) * c := by
    intro q hq
    have hq' := mem_Icc.mp hq
    have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hφP : (q.totient:ℝ) ≤ P := by exact_mod_cast (Nat.totient_le q).trans hq'.2
    refine (sum_le_sum (hg q hq)).trans ?_
    rw [sum_const, majsum_filter_card, nsmul_eq_mul]
    have e : (q.totient:ℝ) * ((T1 + 1 / (q.totient:ℝ) * T2) * c) = ((q.totient:ℝ) * T1 + T2) * c := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hc
  refine (sum_le_sum inner).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp only [Nat.add_sub_cancel, ← mul_assoc]
  exact le_rfl

theorem majsum_main :
    ∃ C : ℝ, 0 < C ∧ ∀ (pl : Bool) (X N1 N2 n P : ℕ) (h : ℝ), 1 ≤ P → 4 * (P : ℝ) ^ 4 ≤ h →
      P ^ 2 ≤ X → (X : ℝ) ≤ h → 4 ≤ X → 3 ≤ N1 → P < N1 → N1 ≤ N2 →
      (N2 : ℝ) ≤ N1 + 6 * h → h ≤ N2 → Contain pl X N1 N2 n →
      ‖(∫ α in Maj P ((P : ℝ) / h), Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α
          ∂AddCircle.haarAddCircle) - ((X : ℂ) + 1) * coefSum n P‖ ≤
        C * ((((P : ℝ) ^ 4 * Real.sqrt h + (P : ℝ) ^ 3 * Real.sqrt N2) * (1 + Real.log N2) ^ 3) +
          h / Real.sqrt P) := by
  obtain ⟨D, hD, HD⟩ := GoldbachSharpMinor.rational_pointwise_of_grh LFunction_ne_zero_of_half_lt_re
  obtain ⟨Cg, hCg, HG⟩ := window_major_approx
  obtain ⟨R, hR, HR⟩ := majsum_coefSum_bound
  refine ⟨14 * Real.sqrt (2*D) + 90 * Cg + 2 * R, by positivity, ?_⟩
  intro pl X N1 N2 n P h hP hPh hPX hXh hX4 hN1 hPN1 hN12 hN2 hhN2 hC
  have HDX := HD X hX4
  have hP1 : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hP4 : (P:ℝ) ≤ (P:ℝ)^4 := by
    calc (P:ℝ) = (P:ℝ)^1 := (pow_one _).symm
      _ ≤ (P:ℝ)^4 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP3 : (P:ℝ)^3 ≤ (P:ℝ)^4 := pow_le_pow_right₀ hP1 (by norm_num)
  have hh0 : 0 < h := by linarith
  have hN2r : (3:ℝ) ≤ N2 := by exact_mod_cast (show 3 ≤ N2 by omega)
  have hlogN : 0 ≤ Real.log N2 := Real.log_nonneg (by linarith)
  set L := 1 + Real.log N2 with hL
  have hL1 : 1 ≤ L := by linarith
  set w0 : ℝ := (P:ℝ)/h with hw0
  have hw0pos : 0 < w0 := by positivity
  have hw0le : w0 ≤ 1/4 := by
    rw [hw0, div_le_iff₀ hh0]
    linarith
  have hsep : 2 * w0 * (P:ℝ)^2 < 1 := by
    rw [hw0, show 2 * ((P:ℝ)/h) * (P:ℝ)^2 = 2 * (P:ℝ)^3 / h by ring, div_lt_one hh0]
    nlinarith
  have hFc : Continuous (Fsgn pl X) := by
    unfold Fsgn
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (fourier _).continuous
  have hGc : Continuous (Gw N1 N2) := by
    unfold Gw
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (fourier _).continuous
  have hfc : Continuous (fun α => Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α) :=
    (hFc.mul hGc).mul (fourier _).continuous
  have hfi : Integrable (fun α => Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α)
      AddCircle.haarAddCircle :=
    hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmaj := GoldbachSharpMajorArcs.integral_major _ hfi P w0 hw0pos.le (by linarith) hsep
  change ‖(∫ α in GoldbachSharpMajorArcs.major P w0, Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α
      ∂AddCircle.haarAddCircle) - _‖ ≤ _
  rw [hmaj]
  -- the model integral
  set I := ∫ t in -w0..w0, (if pl then conj (kernel X t) else kernel X t) *
      (∑ m ∈ Icc N1 N2, phase ((m:ℝ)*t)) * phase (-(n:ℝ)*t) with hIdef
  have hI : ‖I - ((X:ℂ) + 1)‖ ≤ 1 / w0 :=
    majsum_kernel_mass pl X N1 N2 n hC w0 hw0pos (by linarith)
  have hMc := majsum_model_cont pl X N1 N2 n
  -- splitting each arc
  have hsplit : ∀ q a : ℕ,
      (∫ t in -w0..w0, Fsgn pl X ((center q a + t : ℝ) : AddCircle (1:ℝ)) *
        Gw N1 N2 ((center q a + t : ℝ) : AddCircle (1:ℝ)) *
        fourier (-(n:ℤ)) ((center q a + t : ℝ) : AddCircle (1:ℝ))) =
      (∫ t in -w0..w0, (Fsgn pl X (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) *
          Gw N1 N2 (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) *
          fourier (-(n:ℤ)) (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) -
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ))^2 *
          phase (-(n:ℝ) * ((a:ℝ)/q)) *
          ((if pl then conj (kernel X t) else kernel X t) * (∑ m ∈ Icc N1 N2, phase ((m:ℝ)*t)) *
            phase (-(n:ℝ)*t)))) +
      ((((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ))^2 *
          phase (-(n:ℝ) * ((a:ℝ)/q))) * I := by
    intro q a
    have hcc : Continuous (fun t : ℝ => (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ))) :=
      (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.add continuous_id)
    have hi1 : IntervalIntegrable (fun t : ℝ => Fsgn pl X (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) *
          Gw N1 N2 (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) *
          fourier (-(n:ℤ)) (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ))) MeasureTheory.volume (-w0) w0 :=
      (hfc.comp hcc).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ =>
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ))^2 *
          phase (-(n:ℝ) * ((a:ℝ)/q)) *
          ((if pl then conj (kernel X t) else kernel X t) * (∑ m ∈ Icc N1 N2, phase ((m:ℝ)*t)) *
            phase (-(n:ℝ)*t))) MeasureTheory.volume (-w0) w0 :=
      (continuous_const.mul hMc).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    change (∫ t in -w0..w0, Fsgn pl X (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) *
          Gw N1 N2 (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) *
          fourier (-(n:ℤ)) (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ))) = _
    ring
  have hcoef : ∀ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ))^2 *
        phase (-(n:ℝ) * ((a:ℝ)/q)) = coefficient q n := by
    intro q _
    rw [← sum_centers_eq_coefficient]
    refine sum_congr rfl fun a ha => ?_
    rw [majsum_unitMean (mem_filter.mp ha).2]
  let Dd : ℕ → ℕ → ℂ := fun q a => ∫ t in -w0..w0,
      (Fsgn pl X (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) *
          Gw N1 N2 (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) *
          fourier (-(n:ℤ)) (((a:ℝ)/q + t : ℝ) : AddCircle (1:ℝ)) -
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ))^2 *
          phase (-(n:ℝ) * ((a:ℝ)/q)) *
          ((if pl then conj (kernel X t) else kernel X t) * (∑ m ∈ Icc N1 N2, phase ((m:ℝ)*t)) *
            phase (-(n:ℝ)*t)))
  let cc : ℕ → ℕ → ℂ := fun q a =>
      (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ))^2 *
          phase (-(n:ℝ) * ((a:ℝ)/q))
  have hsplit' : ∀ q a : ℕ,
      (∫ t in -w0..w0, Fsgn pl X ((center q a + t : ℝ) : AddCircle (1:ℝ)) *
        Gw N1 N2 ((center q a + t : ℝ) : AddCircle (1:ℝ)) *
        fourier (-(n:ℤ)) ((center q a + t : ℝ) : AddCircle (1:ℝ))) = Dd q a + cc q a * I :=
    hsplit
  rw [sum_congr rfl (fun q _ => sum_congr rfl (fun a _ => hsplit' q a))]
  have hrep : (∑ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q), (Dd q a + cc q a * I)) -
      ((X:ℂ) + 1) * coefSum n P =
      (∑ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q), Dd q a) +
        coefSum n P * (I - ((X:ℂ) + 1)) := by
    have e1 : ∀ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q), (Dd q a + cc q a * I) =
        (∑ a ∈ (range q).filter (fun a => a.Coprime q), Dd q a) + coefficient q n * I := by
      intro q hq
      rw [sum_add_distrib, ← sum_mul, hcoef q hq]
    rw [sum_congr rfl e1, sum_add_distrib, ← sum_mul]
    unfold coefSum
    ring
  rw [hrep]
  set T1 := Real.sqrt (2*D) * P * Real.sqrt h * L^2 * (7 * h * L) with hT1
  set T2 := 45 * Cg * P * h * Real.sqrt N2 * L^2 with hT2
  have hDd : ∀ q ∈ Icc 1 P, ∀ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖Dd q a‖ ≤ (T1 + 1 / (q.totient:ℝ) * T2) * (2 * w0) := by
    intro q hq a ha
    have hq' := mem_Icc.mp hq
    have ha' := mem_filter.mp ha
    have haq := mem_range.mp ha'.1
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := T1 + 1 / (q.totient:ℝ) * T2) ?_).trans_eq ?_
    · intro t ht
      have ht' : |t| ≤ (P:ℝ)/h := by
        rw [Set.uIoc_of_le (by linarith)] at ht
        exact abs_le.mpr ⟨ht.1.le, ht.2⟩
      exact majsum_arc_point pl X N1 N2 n q a P h D Cg hD hCg HDX
        (HG q a (by omega) haq ha'.2 N1 N2 hN1 (by omega) hN12) hq'.1 hq'.2 haq ha'.2 hP hPh hPX
        hXh hX4 hN1 hPN1 hN12 hN2 hhN2 t ht'
    · rw [show w0 - -w0 = 2 * w0 by ring, abs_of_pos (by linarith)]
  have hT1n : 0 ≤ T1 := by positivity
  have hT2n : 0 ≤ T2 := by positivity
  have hD2 := majsum_double_sum P T1 T2 (2 * w0) hT1n (by positivity) (fun q a => ‖Dd q a‖) hDd
  have hcs := HR n P
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr (by linarith)
  have hsPP := Real.mul_self_sqrt (show (0:ℝ) ≤ P by linarith)
  have e1 : (P:ℝ) * (P * T1 + T2) * (2 * w0) =
      14 * Real.sqrt (2*D) * ((P:ℝ)^4 * Real.sqrt h * L^3) +
        90 * Cg * ((P:ℝ)^3 * Real.sqrt N2 * L^2) := by
    rw [hw0, hT1, hT2]
    field_simp
    ring
  have e2 : 2 * R * Real.sqrt P * (1 / w0) = 2 * R * (h / Real.sqrt P) := by
    rw [hw0, one_div_div]
    have hP0 : (P:ℝ) ≠ 0 := by positivity
    have e : h / (P:ℝ) = h / Real.sqrt P / Real.sqrt P := by
      rw [div_div, hsPP]
    rw [e]
    field_simp
  have hL23 : L^2 ≤ L^3 := pow_le_pow_right₀ hL1 (by norm_num)
  have hX1 : 0 ≤ (P:ℝ)^4 * Real.sqrt h * L^3 := by positivity
  have hX2 : 0 ≤ (P:ℝ)^3 * Real.sqrt N2 * L^3 := by positivity
  have hX3 : 0 ≤ h / Real.sqrt P := by positivity
  have hX22 : (P:ℝ)^3 * Real.sqrt N2 * L^2 ≤ (P:ℝ)^3 * Real.sqrt N2 * L^3 :=
    mul_le_mul_of_nonneg_left hL23 (by positivity)
  have hA : 0 ≤ Real.sqrt (2*D) := Real.sqrt_nonneg _
  calc _ ≤ (∑ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q), ‖Dd q a‖) +
        ‖coefSum n P‖ * ‖I - ((X:ℂ) + 1)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul _ _).le)
        exact (norm_sum_le _ _).trans (sum_le_sum fun q _ => norm_sum_le _ _)
    _ ≤ (P:ℝ) * (P * T1 + T2) * (2 * w0) + 2 * R * Real.sqrt P * (1 / w0) :=
        (add_le_add hD2 (mul_le_mul hcs hI (norm_nonneg _) (by positivity)))
    _ = 14 * Real.sqrt (2*D) * ((P:ℝ)^4 * Real.sqrt h * L^3) +
        90 * Cg * ((P:ℝ)^3 * Real.sqrt N2 * L^2) + 2 * R * (h / Real.sqrt P) := by rw [e1, e2]
    _ ≤ _ := by
        have e3 : (14 * Real.sqrt (2*D) + 90 * Cg + 2 * R) *
            ((((P:ℝ)^4 * Real.sqrt h + (P:ℝ)^3 * Real.sqrt N2) * L^3) + h / Real.sqrt P) =
            14 * Real.sqrt (2*D) * ((P:ℝ)^4 * Real.sqrt h * L^3) +
            14 * Real.sqrt (2*D) * ((P:ℝ)^3 * Real.sqrt N2 * L^3) +
            14 * Real.sqrt (2*D) * (h / Real.sqrt P) +
            90 * Cg * ((P:ℝ)^4 * Real.sqrt h * L^3) +
            90 * Cg * ((P:ℝ)^3 * Real.sqrt N2 * L^3) +
            90 * Cg * (h / Real.sqrt P) +
            2 * R * ((P:ℝ)^4 * Real.sqrt h * L^3) +
            2 * R * ((P:ℝ)^3 * Real.sqrt N2 * L^3) +
            2 * R * (h / Real.sqrt P) := by ring
        rw [e3]
        have := mul_le_mul_of_nonneg_left hX22 (show (0:ℝ) ≤ 90 * Cg by positivity)
        have := mul_nonneg (show (0:ℝ) ≤ 14 * Real.sqrt (2*D) by positivity) hX2
        have := mul_nonneg (show (0:ℝ) ≤ 14 * Real.sqrt (2*D) by positivity) hX3
        have := mul_nonneg (show (0:ℝ) ≤ 90 * Cg by positivity) hX1
        have := mul_nonneg (show (0:ℝ) ≤ 90 * Cg by positivity) hX3
        have := mul_nonneg (show (0:ℝ) ≤ 2 * R by positivity) hX1
        have := mul_nonneg (show (0:ℝ) ≤ 2 * R by positivity) hX2
        linarith

end majsum_sec

/-- Model integral on one arc: the full period gives exactly X + 1, the tails beyond w0 are at
most 1 / w0. -/
theorem kernel_mass (pl : Bool) (X N1 N2 n : ℕ) (hC : Contain pl X N1 N2 n) (w0 : ℝ)
    (hw0 : 0 < w0) (hw1 : w0 ≤ 1/2) :
    ‖(∫ β in -w0..w0,
        (if pl then (starRingEnd ℂ) (Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.kernel X β)
          else Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.kernel X β) *
        (∑ m ∈ Finset.Icc N1 N2, Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase
          ((m : ℝ) * β)) *
        Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase (-(n : ℝ) * β)) -
      ((X : ℂ) + 1)‖ ≤ 1 / w0 :=
  majsum_kernel_mass pl X N1 N2 n hC w0 hw0 hw1

/-- Major arc evaluation of the circle integral. -/
theorem major_arc_main :
    ∃ C : ℝ, 0 < C ∧ ∀ (pl : Bool) (X N1 N2 n P : ℕ) (h : ℝ), 1 ≤ P → 4 * (P : ℝ) ^ 4 ≤ h →
      P ^ 2 ≤ X → (X : ℝ) ≤ h → 4 ≤ X → 3 ≤ N1 → P < N1 → N1 ≤ N2 →
      (N2 : ℝ) ≤ N1 + 6 * h → h ≤ N2 → Contain pl X N1 N2 n →
      ‖(∫ α in Maj P ((P : ℝ) / h), Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α
          ∂AddCircle.haarAddCircle) - ((X : ℂ) + 1) * coefSum n P‖ ≤
        C * ((((P : ℝ) ^ 4 * Real.sqrt h + (P : ℝ) ^ 3 * Real.sqrt N2) * (1 + Real.log N2) ^ 3) +
          h / Real.sqrt P) :=
  majsum_main

end KcNPA
