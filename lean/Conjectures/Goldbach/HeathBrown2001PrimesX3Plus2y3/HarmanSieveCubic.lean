import Mathlib

/-!
# Module 8: Harman Sieve, Buchstab Identities, and Heath-Brown K=3 Multilinear Reduction

Pure-Mathlib formalization of the sieve and multilinear combinatorial reduction machinery
used in Heath-Brown (2001) to pass from Type I and Type II comparison-difference bounds
to the von Mangoldt cubic asymptotic S_Lambda(N) = (sigma_0 + o(1)) * N^2:

1. Sifting sets and sifting sums S(X, w, z), exact one-step and multi-step Buchstab
   identities, iterated two-step Buchstab expansion, and prime-indicator extraction.
2. Harman role-reversal and positivity inequalities for nonnegative sequences a, b with
   difference Delta = a - b.
3. General Dirichlet-convolution bilinear identities, discrete Abel summation for
   log-weighted Type I sums, and single/double dyadic Type II decompositions.
4. Self-contained Heath-Brown K = 3 combinatorial reduction and six-factor Type I / Type II
   exponent dichotomy.
5. Asymptotic power-saving / log-power decay lemmas (N^(2 - alpha) * (log N + 2)^k = o(N^2)).
6. Master reduction theorems from Type I + Type II comparison-difference bounds (and from
   Heath-Brown K = 3 or Buchstab sieve decompositions) to S_Lambda(N) = (sigma_0 + o(1)) * N^2.
-/

namespace HeathBrown2001

open Finset Filter Topology ArithmeticFunction

/-! ## Section 1: Sifting Function and Exact Buchstab Identities -/

/-- The z-rough sifting set in [1, X]: integers n in [1, X] with no prime factor < z
    (equivalently, n = 1 or z <= n.minFac). -/
def harmanSiftSet (X z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => n = 1 ∨ z ≤ n.minFac)

/-- Weighted sifting sum S(X, w, z) = sum_{n in [1, X], p | n -> p >= z} w(n). -/
noncomputable def harmanSiftSum (X : ℕ) (w : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ n ∈ harmanSiftSet X z, w n

/-- Characterization of membership in harmanSiftSet X z via prime divisors. -/
lemma mem_harmanSiftSet_iff {X z n : ℕ} :
    n ∈ harmanSiftSet X z ↔
      1 ≤ n ∧ n ≤ X ∧ ∀ p : ℕ, p.Prime → p < z → ¬ p ∣ n := by
  simp only [harmanSiftSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, hX⟩, hrough⟩
    refine ⟨h1, hX, fun p hp hpz hpn => ?_⟩
    rcases hrough with rfl | hmf
    · exact hp.not_dvd_one hpn
    · have hle : n.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpn
      omega
  · rintro ⟨h1, hX, hno⟩
    refine ⟨⟨h1, hX⟩, ?_⟩
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · right
      by_contra hlt
      push Not at hlt
      exact hno n.minFac (Nat.minFac_prime hn1) hlt (Nat.minFac_dvd n)

/-- Sifting at a non-prime step leaves harmanSiftSet unchanged. -/
lemma harmanSiftSet_succ_of_not_prime {X z : ℕ} (hz : ¬ z.Prime) :
    harmanSiftSet X (z + 1) = harmanSiftSet X z := by
  ext n
  rw [mem_harmanSiftSet_iff, mem_harmanSiftSet_iff]
  constructor
  · rintro ⟨h1, hX, hno⟩
    exact ⟨h1, hX, fun p hp hpz => hno p hp (by omega)⟩
  · rintro ⟨h1, hX, hno⟩
    refine ⟨h1, hX, fun p hp hpz => ?_⟩
    by_cases hp_eq : p = z
    · subst hp_eq; exact absurd hp hz
    · exact hno p hp (by omega)

/-- Sifting at a non-prime step leaves harmanSiftSum unchanged. -/
lemma harmanSiftSum_succ_of_not_prime {X z : ℕ} (w : ℕ → ℝ) (hz : ¬ z.Prime) :
    harmanSiftSum X w (z + 1) = harmanSiftSum X w z := by
  unfold harmanSiftSum
  rw [harmanSiftSet_succ_of_not_prime hz]

/-- Monotonicity of harmanSiftSet in the sifting parameter z. -/
lemma harmanSiftSet_anti {X z₁ z₂ : ℕ} (hz : z₁ ≤ z₂) :
    harmanSiftSet X z₂ ⊆ harmanSiftSet X z₁ := by
  intro n hn
  rw [mem_harmanSiftSet_iff] at hn ⊢
  exact ⟨hn.1, hn.2.1, fun p hp hp1 => hn.2.2 p hp (lt_of_lt_of_le hp1 hz)⟩

/-- Exact set partition for one prime sifting step:
    harmanSiftSet X p = harmanSiftSet X (p + 1) ∪ (harmanSiftSet (X / p) p).image (p * ·). -/
lemma harmanSiftSet_eq_union_image {X p : ℕ} (hp : p.Prime) :
    harmanSiftSet X p =
      harmanSiftSet X (p + 1) ∪ (harmanSiftSet (X / p) p).image (fun m => p * m) := by
  ext n
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hn
    rw [mem_harmanSiftSet_iff] at hn
    rcases hn with ⟨h1, hX, hno⟩
    by_cases hpn : p ∣ n
    · right
      rcases hpn with ⟨m, rfl⟩
      refine ⟨m, ?_, rfl⟩
      rw [mem_harmanSiftSet_iff]
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have : m = 0 := by omega
        subst this
        omega
      have hmX : m ≤ X / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
      refine ⟨hm1, hmX, fun q hq hqp hqm => hno q hq hqp (dvd_mul_of_dvd_right hqm p)⟩
    · left
      rw [mem_harmanSiftSet_iff]
      refine ⟨h1, hX, fun q hq hqp1 => ?_⟩
      by_cases hqp : q = p
      · subst hqp; exact hpn
      · exact hno q hq (by omega)
  · rintro (hn | ⟨m, hm, rfl⟩)
    · exact harmanSiftSet_anti (Nat.le_succ p) hn
    · rw [mem_harmanSiftSet_iff] at hm ⊢
      rcases hm with ⟨hm1, hmX, hno⟩
      have hpm1 : 1 ≤ p * m := Nat.mul_pos hp.pos (by omega)
      have hpmX : p * m ≤ X := by
        have h1 := (Nat.le_div_iff_mul_le hp.pos).mp hmX
        linarith
      refine ⟨hpm1, hpmX, fun q hq hqp hqpm => ?_⟩
      rcases hq.dvd_mul.mp hqpm with hqp_dvd | hqm_dvd
      · have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp_dvd
        omega
      · exact hno q hq hqp hqm_dvd

/-- Disjointness of the two pieces in one prime sifting step. -/
lemma harmanSiftSet_disjoint_image {X p : ℕ} (hp : p.Prime) :
    Disjoint (harmanSiftSet X (p + 1)) ((harmanSiftSet (X / p) p).image (fun m => p * m)) := by
  rw [Finset.disjoint_left]
  intro n hn1 hn2
  rw [mem_harmanSiftSet_iff] at hn1
  rcases Finset.mem_image.mp hn2 with ⟨m, _, rfl⟩
  exact hn1.2.2 p hp (Nat.lt_succ_self p) (dvd_mul_right p m)

/-- Exact one-step Buchstab / Eratosthenes identity for a prime p:
    S(X, w, p + 1) = S(X, w, p) - S(X / p, m ↦ w(p * m), p). -/
theorem buchstab_step_prime {X p : ℕ} (w : ℕ → ℝ) (hp : p.Prime) :
    harmanSiftSum X w (p + 1) =
      harmanSiftSum X w p - harmanSiftSum (X / p) (fun m => w (p * m)) p := by
  unfold harmanSiftSum
  have hpart := harmanSiftSet_eq_union_image (X := X) hp
  have hdisj := harmanSiftSet_disjoint_image (X := X) hp
  have hinj : ∀ m₁ ∈ harmanSiftSet (X / p) p, ∀ m₂ ∈ harmanSiftSet (X / p) p,
      p * m₁ = p * m₂ → m₁ = m₂ :=
    fun _ _ _ _ h => mul_left_cancel₀ hp.ne_zero h
  have hsum : ∑ n ∈ harmanSiftSet X p, w n =
      (∑ n ∈ harmanSiftSet X (p + 1), w n) +
        ∑ m ∈ harmanSiftSet (X / p) p, w (p * m) := by
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj]
  linarith

/-- Exact multi-step Buchstab identity for any 0 <= z1 <= z2:
    S(X, w, z2) = S(X, w, z1) - sum_{p in [z1, z2), p prime} S(X / p, m ↦ w(p * m), p). -/
theorem buchstab_identity {X z₁ z₂ : ℕ} (w : ℕ → ℝ) (hz : z₁ ≤ z₂) :
    harmanSiftSum X w z₂ =
      harmanSiftSum X w z₁ -
        ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
          harmanSiftSum (X / p) (fun m => w (p * m)) p := by
  induction z₂, hz using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIco : Finset.Ico z₁ (k + 1) = insert k (Finset.Ico z₁ k) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hk_not : k ∉ Finset.Ico z₁ k := by simp
    by_cases hkp : k.Prime
    · have hfilt : (Finset.Ico z₁ (k + 1)).filter Nat.Prime =
          insert k ((Finset.Ico z₁ k).filter Nat.Prime) := by
        rw [hIco, Finset.filter_insert]
        simp [hkp]
      have hk_not_f : k ∉ (Finset.Ico z₁ k).filter Nat.Prime := by
        intro h; exact hk_not (Finset.mem_filter.mp h).1
      rw [buchstab_step_prime w hkp, ih, hfilt, Finset.sum_insert hk_not_f]
      ring
    · have hfilt : (Finset.Ico z₁ (k + 1)).filter Nat.Prime =
          (Finset.Ico z₁ k).filter Nat.Prime := by
        rw [hIco, Finset.filter_insert]
        simp [hkp]
      rw [harmanSiftSum_succ_of_not_prime w hkp, ih, hfilt]

/-- Iterated two-step Buchstab identity (Harman's fundamental combinatorial expansion):
    for any z1 <= z2,
      S(X, w, z2) = S(X, w, z1)
        - sum_{z1 <= p < z2, p prime} S(X / p, w_p, z1)
        + sum_{z1 <= p < z2, p prime} sum_{z1 <= q < p, q prime} S(X / (p * q), w_{p*q}, q). -/
theorem buchstab_two_step {X z₁ z₂ : ℕ} (w : ℕ → ℝ) (hz : z₁ ≤ z₂) :
    harmanSiftSum X w z₂ =
      harmanSiftSum X w z₁ -
        (∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
          harmanSiftSum (X / p) (fun m => w (p * m)) z₁) +
        (∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
          ∑ q ∈ (Finset.Ico z₁ p).filter Nat.Prime,
            harmanSiftSum (X / (p * q)) (fun m => w (p * q * m)) q) := by
  rw [buchstab_identity w hz]
  have hinner : ∀ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
      harmanSiftSum (X / p) (fun m => w (p * m)) p =
        harmanSiftSum (X / p) (fun m => w (p * m)) z₁ -
          ∑ q ∈ (Finset.Ico z₁ p).filter Nat.Prime,
            harmanSiftSum (X / (p * q)) (fun m => w (p * q * m)) q := by
    intro p hp
    have hp_ge : z₁ ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    rw [buchstab_identity (X := X / p) (fun m => w (p * m)) hp_ge]
    congr 1
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Nat.div_div_eq_div_mul]
    congr 1
    ext m
    rw [mul_assoc]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
  ring

/-- Prime-indicator extraction: when X < z^2 and z >= 2, the z-rough numbers in [1, X]
    are precisely 1 together with all primes p in [z, X]. -/
lemma harmanSiftSet_eq_primes_insert_one {X z : ℕ} (hX : 1 ≤ X) (hz2 : 2 ≤ z) (hzsq : X < z ^ 2) :
    harmanSiftSet X z = insert 1 ((Finset.Icc z X).filter Nat.Prime) := by
  ext n
  rw [mem_harmanSiftSet_iff, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, hX_le, hno⟩
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · right
      have hmf_prime : n.minFac.Prime := Nat.minFac_prime hn1
      have hmf_ge : z ≤ n.minFac := by
        by_contra hlt
        push Not at hlt
        exact hno n.minFac hmf_prime hlt (Nat.minFac_dvd n)
      have hn_ge_z : z ≤ n := le_trans hmf_ge (Nat.minFac_le (by omega))
      have hn_prime : n.Prime := by
        by_contra hnotp
        have hsq : n.minFac ^ 2 ≤ n := by
          have hle := Nat.minFac_sq_le_self (by omega : 0 < n) hnotp
          simpa [sq] using hle
        have hzsq_le : z ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hmf_ge 2
        omega
      exact ⟨⟨hn_ge_z, hX_le⟩, hn_prime⟩
  · rintro (rfl | ⟨⟨hnz, hnX⟩, hnp⟩)
    · refine ⟨le_rfl, hX, fun p hp _ h1 => hp.not_dvd_one h1⟩
    · refine ⟨by omega, hnX, fun p hp hpz hpn => ?_⟩
      have heq : p = n := (Nat.prime_dvd_prime_iff_eq hp hnp).mp hpn
      omega

/-- Exact prime-sum extraction from harmanSiftSum when X < z^2 and 2 <= z. -/
theorem sum_primes_Icc_eq_harmanSiftSum_sub_one {X z : ℕ} (w : ℕ → ℝ)
    (hX : 1 ≤ X) (hz2 : 2 ≤ z) (hzsq : X < z ^ 2) :
    ∑ p ∈ (Finset.Icc z X).filter Nat.Prime, w p = harmanSiftSum X w z - w 1 := by
  unfold harmanSiftSum
  rw [harmanSiftSet_eq_primes_insert_one hX hz2 hzsq]
  have h1not : 1 ∉ (Finset.Icc z X).filter Nat.Prime := by
    intro h
    exact Nat.not_prime_one (Finset.mem_filter.mp h).2
  rw [Finset.sum_insert h1not]
  ring

/-! ## Section 2: Harman Positivity and Role-Reversal Inequalities -/

/-- Linearity of harmanSiftSum under subtraction of weight sequences. -/
lemma harmanSiftSum_sub (X z : ℕ) (a b : ℕ → ℝ) :
    harmanSiftSum X (fun n => a n - b n) z = harmanSiftSum X a z - harmanSiftSum X b z := by
  unfold harmanSiftSum
  exact Finset.sum_sub_distrib _ _

/-- Nonnegativity of harmanSiftSum for nonnegative weights. -/
lemma harmanSiftSum_nonneg {X z : ℕ} {w : ℕ → ℝ} (hw : ∀ n ∈ Finset.Icc 1 X, 0 ≤ w n) :
    0 ≤ harmanSiftSum X w z := by
  unfold harmanSiftSum
  refine Finset.sum_nonneg (fun n hn => hw n (Finset.mem_filter.mp hn).1)

/-- Monotonicity of harmanSiftSum in z for nonnegative weights. -/
lemma harmanSiftSum_anti {X z₁ z₂ : ℕ} {w : ℕ → ℝ}
    (hw : ∀ n ∈ Finset.Icc 1 X, 0 ≤ w n) (hz : z₁ ≤ z₂) :
    harmanSiftSum X w z₂ ≤ harmanSiftSum X w z₁ := by
  unfold harmanSiftSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (harmanSiftSet_anti hz)
    (fun n hn _ => hw n (Finset.mem_filter.mp hn).1)

/-- Harman triangle-inequality bound from one-step Buchstab decomposition:
    if the initial sifted difference |S(X, Delta, z1)| <= E0 and each prime step
    |S(X / p, Delta_p, p)| <= E_p, then |S(X, Delta, z2)| <= E0 + sum_p E_p. -/
theorem abs_harmanSiftSum_le_of_buchstab {X z₁ z₂ : ℕ} {Δ : ℕ → ℝ} {E₀ : ℝ} {Ep : ℕ → ℝ}
    (hz : z₁ ≤ z₂)
    (h0 : |harmanSiftSum X Δ z₁| ≤ E₀)
    (hp : ∀ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
      |harmanSiftSum (X / p) (fun m => Δ (p * m)) p| ≤ Ep p) :
    |harmanSiftSum X Δ z₂| ≤ E₀ + ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime, Ep p := by
  rw [buchstab_identity Δ hz]
  have h1 := abs_sub (harmanSiftSum X Δ z₁)
    (∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime, harmanSiftSum (X / p) (fun m => Δ (p * m)) p)
  have h2 : |∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
        harmanSiftSum (X / p) (fun m => Δ (p * m)) p| ≤
      ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime, Ep p :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hp)
  linarith

/-- Harman's two-step role-reversal lower bound for nonnegative sequences a, b:
    splitting the double-prime sum into a good set G (where a - b is controlled) and
    discarding the remaining nonnegative a-terms outside G gives an explicit lower bound
    for S(X, a, z2) in terms of S(X, b, z2) minus discarded b-terms and difference errors. -/
theorem harman_role_reversal_lower {X z₁ z₂ : ℕ} {a b : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n)
    (hz : z₁ ≤ z₂)
    (good : ℕ → ℕ → Prop) [DecidableRel good] :
    harmanSiftSum X a z₂ ≥
      harmanSiftSum X b z₂
      + harmanSiftSum X (fun n => a n - b n) z₁
      - (∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
          harmanSiftSum (X / p) (fun m => a (p * m) - b (p * m)) z₁)
      + (∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
          ∑ q ∈ ((Finset.Ico z₁ p).filter Nat.Prime).filter (fun q => good p q),
            harmanSiftSum (X / (p * q)) (fun m => a (p * q * m) - b (p * q * m)) q)
      - (∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
          ∑ q ∈ ((Finset.Ico z₁ p).filter Nat.Prime).filter (fun q => ¬ good p q),
            harmanSiftSum (X / (p * q)) (fun m => b (p * q * m)) q) := by
  have hdiff : harmanSiftSum X a z₂ - harmanSiftSum X b z₂ =
      harmanSiftSum X (fun n => a n - b n) z₁
      - (∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
          harmanSiftSum (X / p) (fun m => a (p * m) - b (p * m)) z₁)
      + (∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
          ∑ q ∈ (Finset.Ico z₁ p).filter Nat.Prime,
            harmanSiftSum (X / (p * q)) (fun m => a (p * q * m) - b (p * q * m)) q) := by
    rw [← harmanSiftSum_sub, buchstab_two_step (fun n => a n - b n) hz]
  have hsplit_inner : ∀ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
      (∑ q ∈ (Finset.Ico z₁ p).filter Nat.Prime,
        harmanSiftSum (X / (p * q)) (fun m => a (p * q * m) - b (p * q * m)) q) ≥
      (∑ q ∈ ((Finset.Ico z₁ p).filter Nat.Prime).filter (fun q => good p q),
        harmanSiftSum (X / (p * q)) (fun m => a (p * q * m) - b (p * q * m)) q) -
      (∑ q ∈ ((Finset.Ico z₁ p).filter Nat.Prime).filter (fun q => ¬ good p q),
        harmanSiftSum (X / (p * q)) (fun m => b (p * q * m)) q) := by
    intro p _
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Ico z₁ p).filter Nat.Prime) (good p)]
    have hdrop :
        ∑ q ∈ ((Finset.Ico z₁ p).filter Nat.Prime).filter (fun q => ¬ good p q),
          harmanSiftSum (X / (p * q)) (fun m => a (p * q * m) - b (p * q * m)) q ≥
        -(∑ q ∈ ((Finset.Ico z₁ p).filter Nat.Prime).filter (fun q => ¬ good p q),
          harmanSiftSum (X / (p * q)) (fun m => b (p * q * m)) q) := by
      have hterm : ∀ q ∈ ((Finset.Ico z₁ p).filter Nat.Prime).filter (fun q => ¬ good p q),
          -harmanSiftSum (X / (p * q)) (fun m => b (p * q * m)) q ≤
            harmanSiftSum (X / (p * q)) (fun m => a (p * q * m) - b (p * q * m)) q := by
        intro q _
        rw [harmanSiftSum_sub]
        have ha_nn : 0 ≤ harmanSiftSum (X / (p * q)) (fun m => a (p * q * m)) q :=
          harmanSiftSum_nonneg (fun m _ => ha (p * q * m))
        linarith
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hterm
    linarith
  have hsum_ge :
      (∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
        ∑ q ∈ (Finset.Ico z₁ p).filter Nat.Prime,
          harmanSiftSum (X / (p * q)) (fun m => a (p * q * m) - b (p * q * m)) q) ≥
      (∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
        ∑ q ∈ ((Finset.Ico z₁ p).filter Nat.Prime).filter (fun q => good p q),
          harmanSiftSum (X / (p * q)) (fun m => a (p * q * m) - b (p * q * m)) q) -
      (∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
        ∑ q ∈ ((Finset.Ico z₁ p).filter Nat.Prime).filter (fun q => ¬ good p q),
          harmanSiftSum (X / (p * q)) (fun m => b (p * q * m)) q) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hsplit_inner
  linarith

/-! ## Section 3: Dirichlet Convolution Bilinear Identities and Dyadic Decomposition -/

/-- Exact bilinear rearrangement for any weighted Dirichlet convolution over [1, X]:
    sum_{n in [1, X]} Delta(n) * (f * g)(n)
      = sum_{d in [1, X]} f(d) * sum_{m in [1, X / d]} g(m) * Delta(d * m). -/
theorem sum_weighted_dirichlet_conv (X : ℕ) (Δ : ℕ → ℝ) (f g : ArithmeticFunction ℝ) :
    ∑ n ∈ Finset.Icc 1 X, Δ n * (f * g) n =
      ∑ d ∈ Finset.Icc 1 X, f d * ∑ m ∈ Finset.Icc 1 (X / d), g m * Δ (d * m) := by
  have hlhs : ∑ n ∈ Finset.Icc 1 X, Δ n * (f * g) n =
      ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X,
        if d ∣ n then Δ n * (f d * g (n / d)) else 0 := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
    rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (f := fun a b => f a * g b),
        Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 X).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hdn⟩
        exact ⟨hdn, by omega⟩
      · rintro ⟨hdn, _⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
        have hdX : d ≤ X := le_trans (Nat.le_of_dvd (by omega) hdn) hnX
        exact ⟨⟨hd1, hdX⟩, hdn⟩
    rw [hfilt]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.mul_sum]
  have hbij : (Finset.Icc 1 X).filter (fun n => d ∣ n) =
      (Finset.Icc 1 (X / d)).image (fun m => d * m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnX⟩, ⟨m, rfl⟩⟩
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have : m = 0 := by omega
        subst this
        omega
      have hmX : m ≤ X / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      exact ⟨m, ⟨hm1, hmX⟩, rfl⟩
    · rintro ⟨m, ⟨hm1, hmX⟩, rfl⟩
      have hdm1 : 1 ≤ d * m := Nat.mul_pos (by omega) (by omega)
      have hdmX : d * m ≤ X := by
        have h1 := (Nat.le_div_iff_mul_le (by omega)).mp hmX
        linarith
      exact ⟨⟨hdm1, hdmX⟩, dvd_mul_right d m⟩
  rw [hbij, Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ (by omega) h)]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Nat.mul_div_cancel_left m (by omega)]
  ring

/-- Type I bound for a weighted divisor sum over moduli d in [1, D]:
    |sum_{d in [1, D]} f(d) * sum_{n in [1, X], d | n} Delta(n)|
      <= sum_{d in [1, D]} |f(d)| * |sum_{n in [1, X], d | n} Delta(n)|. -/
theorem abs_typeI_weighted_le (X D : ℕ) (f Δ : ℕ → ℝ) :
    |∑ d ∈ Finset.Icc 1 D, f d * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n), Δ n| ≤
      ∑ d ∈ Finset.Icc 1 D, |f d| * |∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n), Δ n| := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun d _ => ?_))
  rw [abs_mul]

/-- Dyadic block [2^k, min(2^(k+1) - 1, M)] for bilinear Type II decomposition. -/
def harmanDyadicBlock (M k : ℕ) : Finset ℕ :=
  Finset.Icc (2 ^ k) (min (2 ^ (k + 1) - 1) M)

lemma harmanDyadicBlock_pairwiseDisjoint (M : ℕ) :
    Set.PairwiseDisjoint (Finset.Icc 0 (Nat.log 2 M) : Set ℕ) (harmanDyadicBlock M) := by
  intro k₁ _ k₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  simp only [harmanDyadicBlock, Finset.mem_Icc] at hn₁ hn₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 1 ≤ 2 ^ (k₁ + 1) := Nat.one_le_pow _ 2 (by norm_num)
    have h1 : n ≤ 2 ^ (k₁ + 1) - 1 := le_trans hn₁.2 (min_le_left _ _)
    have h2 : 2 ^ (k₁ + 1) ≤ n := le_trans hpow hn₂.1
    omega
  · have hpow : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 1 ≤ 2 ^ (k₂ + 1) := Nat.one_le_pow _ 2 (by norm_num)
    have h1 : n ≤ 2 ^ (k₂ + 1) - 1 := le_trans hn₂.2 (min_le_left _ _)
    have h2 : 2 ^ (k₂ + 1) ≤ n := le_trans hpow hn₁.1
    omega

lemma Icc_eq_biUnion_harmanDyadicBlock (M : ℕ) :
    Finset.Icc 1 M = (Finset.Icc 0 (Nat.log 2 M)).biUnion (harmanDyadicBlock M) := by
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_Icc, harmanDyadicBlock]
  constructor
  · rintro ⟨hn1, hnM⟩
    refine ⟨Nat.log 2 n, ⟨Nat.zero_le _, Nat.log_mono_right hnM⟩, ?_, ?_⟩
    · exact Nat.pow_log_le_self 2 (by omega)
    · refine le_min ?_ hnM
      have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      omega
  · rintro ⟨k, _, hlo, hhi⟩
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    exact ⟨le_trans hpow_pos hlo, le_trans hhi (min_le_right _ _)⟩

/-- Dyadic Type II reduction: if every dyadic block k in [0, log_2(M)] of a bilinear sum
    is bounded in absolute value by E_II, then the full sum over m in [1, M] is bounded by
    (log_2(M) + 1) * E_II. -/
theorem abs_bilinear_le_of_dyadic_bound {X M : ℕ} {α β Δ : ℕ → ℝ} {E_II : ℝ}
    (hblock : ∀ k ∈ Finset.Icc 0 (Nat.log 2 M),
      |∑ m ∈ harmanDyadicBlock M k,
        α m * ∑ r ∈ Finset.Icc 1 (X / m), β r * Δ (m * r)| ≤ E_II) :
    |∑ m ∈ Finset.Icc 1 M, α m * ∑ r ∈ Finset.Icc 1 (X / m), β r * Δ (m * r)| ≤
      ((Nat.log 2 M + 1 : ℕ) : ℝ) * E_II := by
  rw [Icc_eq_biUnion_harmanDyadicBlock M,
      Finset.sum_biUnion (harmanDyadicBlock_pairwiseDisjoint M)]
  have h1 := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hblock)
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at h1
  simpa using h1

/-- Restricted-range dyadic Type II reduction over m in [M1, M2]:
    if every dyadic slice (harmanDyadicBlock M2 k) ∩ [M1, M2] has absolute value <= E_II,
    then the sum over m in [M1, M2] is bounded by (log_2(M2) + 1) * E_II. -/
theorem abs_bilinear_Icc_le_of_dyadic_bound {X M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁)
    {α β Δ : ℕ → ℝ} {E_II : ℝ}
    (hblock : ∀ k ∈ Finset.Icc 0 (Nat.log 2 M₂),
      |∑ m ∈ (harmanDyadicBlock M₂ k).filter (fun m => M₁ ≤ m),
        α m * ∑ r ∈ Finset.Icc 1 (X / m), β r * Δ (m * r)| ≤ E_II) :
    |∑ m ∈ Finset.Icc M₁ M₂, α m * ∑ r ∈ Finset.Icc 1 (X / m), β r * Δ (m * r)| ≤
      ((Nat.log 2 M₂ + 1 : ℕ) : ℝ) * E_II := by
  have hpart : Finset.Icc M₁ M₂ =
      (Finset.Icc 0 (Nat.log 2 M₂)).biUnion
        (fun k => (harmanDyadicBlock M₂ k).filter (fun m => M₁ ≤ m)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨hm1, hm2⟩
      have hm_mem : m ∈ Finset.Icc 1 M₂ := Finset.mem_Icc.mpr ⟨le_trans hM₁ hm1, hm2⟩
      rw [Icc_eq_biUnion_harmanDyadicBlock M₂] at hm_mem
      rcases Finset.mem_biUnion.mp hm_mem with ⟨k, hk, hmk⟩
      exact ⟨k, Finset.mem_Icc.mp hk, hmk, hm1⟩
    · rintro ⟨k, hk, hmk, hm1⟩
      have hm_mem : m ∈ (Finset.Icc 0 (Nat.log 2 M₂)).biUnion (harmanDyadicBlock M₂) :=
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr hk, hmk⟩
      rw [← Icc_eq_biUnion_harmanDyadicBlock M₂] at hm_mem
      exact ⟨hm1, (Finset.mem_Icc.mp hm_mem).2⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 0 (Nat.log 2 M₂) : Set ℕ)
      (fun k => (harmanDyadicBlock M₂ k).filter (fun m => M₁ ≤ m)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    exact (harmanDyadicBlock_pairwiseDisjoint M₂ hk₁ hk₂ hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hpart, Finset.sum_biUnion hdisj]
  have h1 := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hblock)
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at h1
  simpa using h1

/-! ## Section 4: Heath-Brown K = 3 Reduction and Six-Factor Type I / Type II Dichotomy -/

/-- Six-factor (and general m-factor) Type I / Type II combinatorial dichotomy for
    Heath-Brown 2001: given factors a_0, ..., a_{m-1} >= 1 with product X and bilinear
    thresholds 1 <= U <= V <= X, either:
    (1) Type I: some single factor a_i exceeds V / U (so the complementary product is < X * U / V),
    (2) Type II: some leading product prod_{i < k} a_i lies in [U, V]. -/
theorem hb2001_factor_dichotomy {m : ℕ} {a : ℕ → ℝ} {U V X : ℝ}
    (hU : 1 ≤ U) (hUV : U ≤ V) (hVX : V ≤ X)
    (ha : ∀ i < m, 1 ≤ a i)
    (hprod : ∏ i ∈ Finset.range m, a i = X) :
    (∃ i < m, V / U < a i ∧ (∏ j ∈ (Finset.range m).erase i, a j) < X * U / V) ∨
    (∃ k ≤ m, U ≤ (∏ i ∈ Finset.range k, a i) ∧ (∏ i ∈ Finset.range k, a i) ≤ V) := by
  have hU_pos : 0 < U := by linarith
  have hV_pos : 0 < V := by linarith
  have hX_pos : 0 < X := by linarith
  by_cases hbig : ∃ i < m, V / U < a i
  · left
    obtain ⟨i, him, hai⟩ := hbig
    refine ⟨i, him, hai, ?_⟩
    have hi_mem : i ∈ Finset.range m := Finset.mem_range.mpr him
    have hsplit : (∏ j ∈ (Finset.range m).erase i, a j) * a i = X := by
      rw [Finset.prod_erase_mul (Finset.range m) a hi_mem, hprod]
    have hai_pos : 0 < a i := by linarith [ha i him]
    have hrem_pos : 0 < ∏ j ∈ (Finset.range m).erase i, a j :=
      Finset.prod_pos (fun j hj => by
        have hjm : j < m := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
        linarith [ha j hjm])
    have h1 : (∏ j ∈ (Finset.range m).erase i, a j) * (V / U) <
        (∏ j ∈ (Finset.range m).erase i, a j) * a i :=
      mul_lt_mul_of_pos_left hai hrem_pos
    rw [hsplit] at h1
    have hVU_pos : 0 < V / U := div_pos hV_pos hU_pos
    have h2 : (∏ j ∈ (Finset.range m).erase i, a j) < X / (V / U) :=
      (lt_div_iff₀ hVU_pos).mpr h1
    have hdiv_eq : X / (V / U) = X * U / V := by
      field_simp [hU_pos.ne', hV_pos.ne']
    rwa [hdiv_eq] at h2
  · right
    push Not at hbig
    have hUX : U ≤ ∏ i ∈ Finset.range m, a i := by linarith
    have hex : ∃ k, k ≤ m ∧ U ≤ ∏ i ∈ Finset.range k, a i := ⟨m, le_rfl, hUX⟩
    classical
    let k := Nat.find hex
    have hk_spec : k ≤ m ∧ U ≤ ∏ i ∈ Finset.range k, a i := Nat.find_spec hex
    refine ⟨k, hk_spec.1, hk_spec.2, ?_⟩
    by_cases hk0 : k = 0
    · rw [hk0, Finset.range_zero, Finset.prod_empty]
      linarith
    · have hkm1_lt : k - 1 < k := by omega
      have hkm1_le : k - 1 ≤ m := by omega
      have hnot : ¬ (k - 1 ≤ m ∧ U ≤ ∏ i ∈ Finset.range (k - 1), a i) :=
        Nat.find_min hex hkm1_lt
      have hprev_lt : (∏ i ∈ Finset.range (k - 1), a i) < U := by
        by_contra hge
        push Not at hge
        exact hnot ⟨hkm1_le, hge⟩
      have hsplit : (∏ i ∈ Finset.range k, a i) =
          (∏ i ∈ Finset.range (k - 1), a i) * a (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.prod_range_succ]
      have ha_le : a (k - 1) ≤ V / U := hbig (k - 1) (by omega)
      have ha_nn : 0 ≤ a (k - 1) := by linarith [ha (k - 1) (by omega)]
      calc (∏ i ∈ Finset.range k, a i)
          = (∏ i ∈ Finset.range (k - 1), a i) * a (k - 1) := hsplit
        _ ≤ U * (V / U) := mul_le_mul hprev_lt.le ha_le ha_nn hU_pos.le
        _ = V := mul_div_cancel₀ V hU_pos.ne'

/-- Triangle bound for the three Heath-Brown K = 3 terms:
    if D = 3 * T1 - 3 * T2 + T3 with |T1| <= E1, |T2| <= E2, |T3| <= E3,
    then |D| <= 3 * E1 + 3 * E2 + E3. -/
lemma abs_heathBrown_three_le {D T₁ T₂ T₃ E₁ E₂ E₃ : ℝ}
    (hD : D = 3 * T₁ - 3 * T₂ + T₃)
    (h1 : |T₁| ≤ E₁) (h2 : |T₂| ≤ E₂) (h3 : |T₃| ≤ E₃) :
    |D| ≤ 3 * E₁ + 3 * E₂ + E₃ := by
  rw [hD]
  have ht1 := abs_add_le (3 * T₁ - 3 * T₂) T₃
  have ht2 := abs_sub (3 * T₁) (3 * T₂)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at ht2
  linarith

/-! ## Section 5: Asymptotic Power-Saving and Log-Power Decay Lemmas -/

/-- For any alpha > 0 and natural k, (log N)^k / N^alpha -> 0 as N -> infinity. -/
theorem tendsto_log_pow_div_rpow_nat {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ k / (N : ℝ) ^ α) atTop (nhds 0) := by
  have hreal : Tendsto (fun x : ℝ => (Real.log x) ^ k / x ^ α) atTop (nhds 0) := by
    have hbase : Tendsto (fun u : ℝ => (Real.log u) ^ k / u) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
    have hcomp := hbase.comp (tendsto_rpow_atTop hα)
    have hmul := hcomp.const_mul (α ^ k)⁻¹
    simp only [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply]
    rw [Real.log_rpow hx, mul_pow]
    have hαk : α ^ k ≠ 0 := pow_ne_zero k hα.ne'
    field_simp [hαk]
  exact hreal.comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Power-saving error decay: if |E(N)| <= C * N^(2 - alpha) * (log N + 2)^k for all N >= 3
    with alpha > 0, then E(N) / N^2 -> 0 as N -> infinity. -/
theorem tendsto_div_sq_of_power_saving {E : ℕ → ℝ} {C α : ℝ} {k : ℕ}
    (hα : 0 < α)
    (hbound : ∀ N : ℕ, 3 ≤ N →
      |E N| ≤ C * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ) + 2) ^ k) :
    Tendsto (fun N : ℕ => E N / (N : ℝ) ^ 2) atTop (nhds 0) := by
  have hlog2 : Tendsto (fun N : ℕ => (Real.log (N : ℝ) + 2) ^ k / (N : ℝ) ^ α) atTop (nhds 0) := by
    have h3 : Tendsto (fun N : ℕ => (3 * Real.log (N : ℝ)) ^ k / (N : ℝ) ^ α) atTop (nhds 0) := by
      have h1 := (tendsto_log_pow_div_rpow_nat hα k).const_mul ((3 : ℝ) ^ k)
      simp only [mul_zero] at h1
      refine h1.congr (fun N => ?_)
      rw [mul_pow, mul_div_assoc]
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards [eventually_ge_atTop 3] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      positivity
    · filter_upwards [eventually_ge_atTop 3] with N hN
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
        have he : Real.exp 1 ≤ (N : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hN3
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) he
      have hle : Real.log (N : ℝ) + 2 ≤ 3 * Real.log (N : ℝ) := by linarith
      have hpow_le : (Real.log (N : ℝ) + 2) ^ k ≤ (3 * Real.log (N : ℝ)) ^ k :=
        pow_le_pow_left₀ (by linarith) hle k
      have hrpos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos (by linarith) α
      exact (div_le_div_iff_of_pos_right hrpos).mpr hpow_le
  have hupper : Tendsto (fun N : ℕ => C * ((Real.log (N : ℝ) + 2) ^ k / (N : ℝ) ^ α))
      atTop (nhds 0) := by
    simpa using hlog2.const_mul C
  have hlower : Tendsto (fun N : ℕ => -(C * ((Real.log (N : ℝ) + 2) ^ k / (N : ℝ) ^ α)))
      atTop (nhds 0) := by
    simpa using hupper.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have habs := hbound N hN
    have hlo := (abs_le.mp habs).1
    have hpow_eq : (N : ℝ) ^ (2 - α) / (N : ℝ) ^ 2 = ((N : ℝ) ^ α)⁻¹ := by
      rw [Real.rpow_sub hNpos, show (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 : ℕ) by
        exact_mod_cast Real.rpow_natCast (N : ℝ) 2]
      field_simp [hNsq_pos.ne', (Real.rpow_pos_of_pos hNpos α).ne']
    have hrhs_eq : C * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ) + 2) ^ k / (N : ℝ) ^ 2 =
        C * ((Real.log (N : ℝ) + 2) ^ k / (N : ℝ) ^ α) := by
      calc C * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ) + 2) ^ k / (N : ℝ) ^ 2
          = C * ((N : ℝ) ^ (2 - α) / (N : ℝ) ^ 2) * (Real.log (N : ℝ) + 2) ^ k := by ring
        _ = C * ((N : ℝ) ^ α)⁻¹ * (Real.log (N : ℝ) + 2) ^ k := by rw [hpow_eq]
        _ = C * ((Real.log (N : ℝ) + 2) ^ k / (N : ℝ) ^ α) := by ring
    have hdiv : -(C * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ) + 2) ^ k) / (N : ℝ) ^ 2 ≤
        E N / (N : ℝ) ^ 2 :=
      (div_le_div_iff_of_pos_right hNsq_pos).mpr hlo
    rw [neg_div, hrhs_eq] at hdiv
    exact hdiv
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have habs := hbound N hN
    have hhi := (abs_le.mp habs).2
    have hpow_eq : (N : ℝ) ^ (2 - α) / (N : ℝ) ^ 2 = ((N : ℝ) ^ α)⁻¹ := by
      rw [Real.rpow_sub hNpos, show (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 : ℕ) by
        exact_mod_cast Real.rpow_natCast (N : ℝ) 2]
      field_simp [hNsq_pos.ne', (Real.rpow_pos_of_pos hNpos α).ne']
    have hrhs_eq : C * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ) + 2) ^ k / (N : ℝ) ^ 2 =
        C * ((Real.log (N : ℝ) + 2) ^ k / (N : ℝ) ^ α) := by
      calc C * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ) + 2) ^ k / (N : ℝ) ^ 2
          = C * ((N : ℝ) ^ (2 - α) / (N : ℝ) ^ 2) * (Real.log (N : ℝ) + 2) ^ k := by ring
        _ = C * ((N : ℝ) ^ α)⁻¹ * (Real.log (N : ℝ) + 2) ^ k := by rw [hpow_eq]
        _ = C * ((Real.log (N : ℝ) + 2) ^ k / (N : ℝ) ^ α) := by ring
    have hdiv : E N / (N : ℝ) ^ 2 ≤
        C * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ) + 2) ^ k / (N : ℝ) ^ 2 :=
      (div_le_div_iff_of_pos_right hNsq_pos).mpr hhi
    rwa [hrhs_eq] at hdiv

/-! ## Section 6: Master Reduction Theorems to S_Lambda(N) = (sigma_0 + o(1)) * N^2 -/

/-- Master Type I / Type II Asymptotic Reduction (Tendsto form):
    suppose S_Lambda(N) is compared against a family of smooth comparison sums M(Y, N)
    satisfying:
    1. M(Y, N) / N^2 -> c(Y) as N -> infinity for each fixed Y,
    2. c(Y) -> sigma_0 as Y -> infinity,
    3. |S_Lambda(N) - M(Y, N)| <= E_I(Y, N) + E_II(Y, N) for all N >= 3,
    4. For every delta > 0 and Y_0, there exists Y >= Y_0 such that eventually
       E_I(Y, N) <= delta * N^2 and E_II(Y, N) <= delta * N^2.
    Then S_Lambda(N) / N^2 -> sigma_0 as N -> infinity, and explicitly
    |S_Lambda(N) - sigma_0 * N^2| <= delta * N^2 eventually for every delta > 0. -/
theorem vonMangoldt_asymptotic_of_typeI_typeII_bounds
    {SΛ : ℕ → ℝ} {M E_I E_II : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {σ₀ : ℝ}
    (hc : Tendsto c atTop (nhds σ₀))
    (hM : ∀ Y : ℕ, Tendsto (fun N : ℕ => M Y N / (N : ℝ) ^ 2) atTop (nhds (c Y)))
    (hdecomp : ∀ Y N : ℕ, 3 ≤ N → |SΛ N - M Y N| ≤ E_I Y N + E_II Y N)
    (hEI_EII : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        E_I Y N ≤ δ * (N : ℝ) ^ 2 ∧ E_II Y N ≤ δ * (N : ℝ) ^ 2) :
    (∀ δ : ℝ, 0 < δ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |SΛ N - σ₀ * (N : ℝ) ^ 2| ≤ δ * (N : ℝ) ^ 2) ∧
    Tendsto (fun N : ℕ => SΛ N / (N : ℝ) ^ 2) atTop (nhds σ₀) := by
  have heps : ∀ δ : ℝ, 0 < δ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |SΛ N - σ₀ * (N : ℝ) ^ 2| ≤ δ * (N : ℝ) ^ 2 := by
    intro δ hδ
    have hδ4 : 0 < δ / 4 := by positivity
    rw [Metric.tendsto_atTop] at hc
    obtain ⟨Y₀, hY₀⟩ := hc (δ / 4) hδ4
    obtain ⟨Y, hYY₀, N₁, hN₁3, hN₁⟩ := hEI_EII (δ / 4) hδ4 Y₀
    have hcY : |c Y - σ₀| < δ / 4 := by
      simpa [Real.dist_eq] using hY₀ Y hYY₀
    have hMY := hM Y
    rw [Metric.tendsto_atTop] at hMY
    obtain ⟨N₂, hN₂⟩ := hMY (δ / 4) hδ4
    refine ⟨max N₁ (max N₂ 3), le_trans (le_max_right _ _) (le_max_right _ _), fun N hN => ?_⟩
    have hN_ge_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hN_ge_N₂ : N₂ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    have hN_ge_3 : 3 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
    have hNsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      positivity
    have h1 : |SΛ N - M Y N| ≤ (δ / 2) * (N : ℝ) ^ 2 := by
      have hdec := hdecomp Y N hN_ge_3
      have ⟨hI, hII⟩ := hN₁ N hN_ge_N₁
      linarith
    have h2_div : |M Y N / (N : ℝ) ^ 2 - c Y| < δ / 4 := by
      simpa [Real.dist_eq] using hN₂ N hN_ge_N₂
    have h2 : |M Y N - c Y * (N : ℝ) ^ 2| ≤ (δ / 4) * (N : ℝ) ^ 2 := by
      have hrew : M Y N - c Y * (N : ℝ) ^ 2 = (M Y N / (N : ℝ) ^ 2 - c Y) * (N : ℝ) ^ 2 := by
        field_simp [hNsq_pos.ne']
      rw [hrew, abs_mul, abs_of_pos hNsq_pos]
      exact mul_le_mul_of_nonneg_right h2_div.le hNsq_pos.le
    have h3 : |c Y * (N : ℝ) ^ 2 - σ₀ * (N : ℝ) ^ 2| ≤ (δ / 4) * (N : ℝ) ^ 2 := by
      rw [← sub_mul, abs_mul, abs_of_pos hNsq_pos]
      exact mul_le_mul_of_nonneg_right hcY.le hNsq_pos.le
    have hsplit : SΛ N - σ₀ * (N : ℝ) ^ 2 =
        (SΛ N - M Y N) + (M Y N - c Y * (N : ℝ) ^ 2) + (c Y * (N : ℝ) ^ 2 - σ₀ * (N : ℝ) ^ 2) := by
      ring
    rw [hsplit]
    have ht1 := abs_add_le ((SΛ N - M Y N) + (M Y N - c Y * (N : ℝ) ^ 2))
      (c Y * (N : ℝ) ^ 2 - σ₀ * (N : ℝ) ^ 2)
    have ht2 := abs_add_le (SΛ N - M Y N) (M Y N - c Y * (N : ℝ) ^ 2)
    linarith
  refine ⟨heps, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀3, hN₀⟩ := heps (ε / 2) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
  have hbound := hN₀ N hN
  rw [Real.dist_eq]
  have hrew : SΛ N / (N : ℝ) ^ 2 - σ₀ = (SΛ N - σ₀ * (N : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
    rw [sub_div, mul_div_cancel_right₀ _ hNsq_pos.ne']
  rw [hrew, abs_div, abs_of_pos hNsq_pos]
  have hdiv : |SΛ N - σ₀ * (N : ℝ) ^ 2| / (N : ℝ) ^ 2 ≤ ε / 2 := by
    rw [div_le_iff₀ hNsq_pos]
    exact hbound
  linarith

/-- Fixed-Y little-o specialization of the Master Type I / Type II Reduction:
    if E_I(Y, N) / N^2 -> 0 and E_II(Y, N) / N^2 -> 0 as N -> infinity for EVERY fixed Y
    (or for all Y >= Y_min), then S_Lambda(N) = (sigma_0 + o(1)) * N^2. -/
theorem vonMangoldt_asymptotic_of_fixedY_typeI_typeII_tendsto
    {SΛ : ℕ → ℝ} {M E_I E_II : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {σ₀ : ℝ}
    (hc : Tendsto c atTop (nhds σ₀))
    (hM : ∀ Y : ℕ, Tendsto (fun N : ℕ => M Y N / (N : ℝ) ^ 2) atTop (nhds (c Y)))
    (hdecomp : ∀ Y N : ℕ, 3 ≤ N → |SΛ N - M Y N| ≤ E_I Y N + E_II Y N)
    (hEI : ∀ Y : ℕ, Tendsto (fun N : ℕ => E_I Y N / (N : ℝ) ^ 2) atTop (nhds 0))
    (hEII : ∀ Y : ℕ, Tendsto (fun N : ℕ => E_II Y N / (N : ℝ) ^ 2) atTop (nhds 0)) :
    (∀ δ : ℝ, 0 < δ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |SΛ N - σ₀ * (N : ℝ) ^ 2| ≤ δ * (N : ℝ) ^ 2) ∧
    Tendsto (fun N : ℕ => SΛ N / (N : ℝ) ^ 2) atTop (nhds σ₀) := by
  refine vonMangoldt_asymptotic_of_typeI_typeII_bounds hc hM hdecomp ?_
  intro δ hδ Y₀
  have h1 := hEI Y₀
  have h2 := hEII Y₀
  rw [Metric.tendsto_atTop] at h1 h2
  obtain ⟨N₁, hN₁⟩ := h1 δ hδ
  obtain ⟨N₂, hN₂⟩ := h2 δ hδ
  refine ⟨Y₀, le_rfl, max N₁ (max N₂ 3), le_trans (le_max_right _ _) (le_max_right _ _),
    fun N hN => ?_⟩
  have hN_ge_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_N₂ : N₂ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_ge_3 : 3 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
  have hI_lt : |E_I Y₀ N| / (N : ℝ) ^ 2 < δ := by
    simpa [Real.dist_eq] using hN₁ N hN_ge_N₁
  have hII_lt : |E_II Y₀ N| / (N : ℝ) ^ 2 < δ := by
    simpa [Real.dist_eq] using hN₂ N hN_ge_N₂
  constructor
  · have hle : E_I Y₀ N / (N : ℝ) ^ 2 ≤ δ :=
      le_trans (div_le_div_of_nonneg_right (le_abs_self _) hNsq_pos.le) hI_lt.le
    exact (div_le_iff₀ hNsq_pos).mp hle
  · have hle : E_II Y₀ N / (N : ℝ) ^ 2 ≤ δ :=
      le_trans (div_le_div_of_nonneg_right (le_abs_self _) hNsq_pos.le) hII_lt.le
    exact (div_le_iff₀ hNsq_pos).mp hle

/-- Master Heath-Brown K = 3 Asymptotic Reduction:
    combines the K = 3 decomposition S_Lambda(N) - M(Y, N) = 3 * T1 - 3 * T2 + T3 with
    Type I / Type II o(N^2) bounds on T1, T2, T3 to conclude
    S_Lambda(N) = (sigma_0 + o(1)) * N^2. -/
theorem vonMangoldt_asymptotic_of_heathBrown_three
    {SΛ : ℕ → ℝ} {M T₁ T₂ T₃ : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {σ₀ : ℝ}
    (hc : Tendsto c atTop (nhds σ₀))
    (hM : ∀ Y : ℕ, Tendsto (fun N : ℕ => M Y N / (N : ℝ) ^ 2) atTop (nhds (c Y)))
    (hHB : ∀ Y N : ℕ, 3 ≤ N → SΛ N - M Y N = 3 * T₁ Y N - 3 * T₂ Y N + T₃ Y N)
    (hT₁ : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |T₁ Y N| ≤ δ * (N : ℝ) ^ 2 ∧
        |T₂ Y N| ≤ δ * (N : ℝ) ^ 2 ∧
        |T₃ Y N| ≤ δ * (N : ℝ) ^ 2) :
    (∀ δ : ℝ, 0 < δ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |SΛ N - σ₀ * (N : ℝ) ^ 2| ≤ δ * (N : ℝ) ^ 2) ∧
    Tendsto (fun N : ℕ => SΛ N / (N : ℝ) ^ 2) atTop (nhds σ₀) := by
  refine vonMangoldt_asymptotic_of_typeI_typeII_bounds
    (E_I := fun Y N => 3 * |T₁ Y N|)
    (E_II := fun Y N => 3 * |T₂ Y N| + |T₃ Y N|) hc hM ?_ ?_
  · intro Y N hN
    have h1 := abs_heathBrown_three_le (hHB Y N hN) le_rfl le_rfl le_rfl
    linarith
  · intro δ hδ Y₀
    obtain ⟨Y, hYY₀, N₀, hN₀3, hN₀⟩ := hT₁ (δ / 4) (by positivity) Y₀
    refine ⟨Y, hYY₀, N₀, hN₀3, fun N hN => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN₀ N hN
    have hnn : 0 ≤ δ * (N : ℝ) ^ 2 := by positivity
    constructor <;> linarith

/-- Master Harman Sieve / Buchstab Asymptotic Reduction:
    if S_Lambda(N) - M(Y, N) is controlled by the Buchstab sifting sum harmanSiftSum X Delta z2
    plus a prime-power remainder R(Y, N), and the sifted difference at z1 plus the prime-step
    bilinear sums over p in [z1, z2) and R(Y, N) are o(N^2), then
    S_Lambda(N) = (sigma_0 + o(1)) * N^2. -/
theorem vonMangoldt_asymptotic_of_buchstab_sieve
    {SΛ : ℕ → ℝ} {M R : ℕ → ℕ → ℝ} {X z₁ z₂ : ℕ → ℕ} {Δ : ℕ → ℕ → ℕ → ℝ}
    {c : ℕ → ℝ} {σ₀ : ℝ}
    (hc : Tendsto c atTop (nhds σ₀))
    (hM : ∀ Y : ℕ, Tendsto (fun N : ℕ => M Y N / (N : ℝ) ^ 2) atTop (nhds (c Y)))
    (hz : ∀ N : ℕ, 3 ≤ N → z₁ N ≤ z₂ N)
    (hbridge : ∀ Y N : ℕ, 3 ≤ N →
      |SΛ N - M Y N| ≤ |harmanSiftSum (X N) (Δ Y N) (z₂ N)| + |R Y N|)
    (hErr : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |harmanSiftSum (X N) (Δ Y N) (z₁ N)| ≤ δ * (N : ℝ) ^ 2 ∧
        (∑ p ∈ (Finset.Ico (z₁ N) (z₂ N)).filter Nat.Prime,
          |harmanSiftSum (X N / p) (fun m => Δ Y N (p * m)) p|) ≤ δ * (N : ℝ) ^ 2 ∧
        |R Y N| ≤ δ * (N : ℝ) ^ 2) :
    (∀ δ : ℝ, 0 < δ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |SΛ N - σ₀ * (N : ℝ) ^ 2| ≤ δ * (N : ℝ) ^ 2) ∧
    Tendsto (fun N : ℕ => SΛ N / (N : ℝ) ^ 2) atTop (nhds σ₀) := by
  refine vonMangoldt_asymptotic_of_typeI_typeII_bounds
    (E_I := fun Y N => |harmanSiftSum (X N) (Δ Y N) (z₁ N)| + |R Y N|)
    (E_II := fun Y N =>
      ∑ p ∈ (Finset.Ico (z₁ N) (z₂ N)).filter Nat.Prime,
        |harmanSiftSum (X N / p) (fun m => Δ Y N (p * m)) p|)
    hc hM ?_ ?_
  · intro Y N hN
    have hb := abs_harmanSiftSum_le_of_buchstab (hz N hN)
      (E₀ := |harmanSiftSum (X N) (Δ Y N) (z₁ N)|)
      (Ep := fun p => |harmanSiftSum (X N / p) (fun m => Δ Y N (p * m)) p|)
      le_rfl (fun _ _ => le_rfl)
    have hbr := hbridge Y N hN
    linarith
  · intro δ hδ Y₀
    obtain ⟨Y, hYY₀, N₀, hN₀3, hN₀⟩ := hErr (δ / 2) (by positivity) Y₀
    refine ⟨Y, hYY₀, N₀, hN₀3, fun N hN => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN₀ N hN
    have hnn : 0 ≤ δ * (N : ℝ) ^ 2 := by positivity
    constructor <;> linarith

end HeathBrown2001
