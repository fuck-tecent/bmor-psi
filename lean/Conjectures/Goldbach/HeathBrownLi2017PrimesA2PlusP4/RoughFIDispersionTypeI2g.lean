import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI2f

/-!
# Type I Dispersion Core (Part 2g): Swapped Decomposition, Regime C, and Regime B

Completes the swapped half (`q_odd < d * R_cut`) of the fixed-`z` separated `d ≥ 2` Jacobi sum:
1. `quadrantSpinSign_eq_ite`, `sqfRoot`, `sqfCore`, and `swapped_divisor_decomp`:
   exact squarefree-core factorization `r = s^2 * r_sf` and Möbius detection of
   `Squarefree (q_odd / r)` separating `s > B_sq`, `k > B_sq`, Regime C (`r_sf < R_small`),
   and Regime B (`R_small ≤ r_sf ≤ (R_cut - 1) / s^2`).
2. `regimeC_fixedZ_single_w1_le`: complete Regime C bound for fixed `w₁` via
   `gSpin_eq_zero_of_not_primitive`, `ite_factorization_two_eq_sub`, and
   `regimeC_allSquares_sum_le`.
3. `regimeB_fixedZ_total_le`: complete Regime B bilinear bound via `projLineKeyAny`,
   `card_primaryPrimitiveSet_re_dvd_le`, `regimeB_dyadic_pv_le` (`D ≤ M^(1/5)`), and
   `regimeB_dyadic_qls_le` (`M^(1/5) < D`).
-/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-! ## Section 1: Quadrant Sign Factorization, Squarefree Core, and Swapped Decomposition -/

/-- Exact rank-1 factorization of `quadrantSpinSign w₁ w₂` on each half-plane `0 < w₁.im` vs `w₁.im ≤ 0`. -/
lemma quadrantSpinSign_eq_ite (w₁ w₂ : GaussianInt) :
    quadrantSpinSign w₁ w₂ =
      if 0 < w₁.im then 1
      else (if 0 < w₁.re then 1 else -1) * (if 0 < w₂.re then 1 else -1) := by
  unfold quadrantSpinSign
  by_cases him : 0 < w₁.im
  · simp [him]
  · simp only [him, ↓reduceIte]
    by_cases h1 : 0 < w₁.re <;> by_cases h2 : 0 < w₂.re <;> simp [h1, h2]

private lemma abs_jacobiSym_le_one_2g (a : ℤ) (b : ℕ) :
    |(jacobiSym a b : ℝ)| ≤ 1 := by
  rcases jacobiSym.trichotomy a b with h | h | h <;> simp [h]

private lemma abs_gSpin_le_one (w : GaussianInt) :
    |(gSpin w : ℝ)| ≤ 1 :=
  abs_jacobiSym_le_one_2g w.im w.re.natAbs

private lemma abs_moebius_le_one_2g (k : ℕ) :
    |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
  by_cases h : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

private lemma oddSqf_subset_Icc_2g (B : ℕ) : oddSqf B ⊆ Finset.Icc 1 B := fun x hx => by
  unfold oddSqf at hx; simp only [Finset.mem_filter] at hx; exact hx.1

/-- Square root of the largest square dividing `r`. -/
def sqfRoot (r : ℕ) : ℕ :=
  ∏ p ∈ r.primeFactors, p ^ (r.factorization p / 2)

/-- Squarefree core of `r`. -/
def sqfCore2g (r : ℕ) : ℕ :=
  ∏ p ∈ r.primeFactors, p ^ (r.factorization p % 2)

lemma sqfRoot_sq_mul_sqfCore2g {r : ℕ} (hr : 1 ≤ r) :
    sqfRoot r ^ 2 * sqfCore2g r = r := by
  have hr0 : r ≠ 0 := by omega
  unfold sqfRoot sqfCore2g
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have heq : (∏ p ∈ r.primeFactors, (p ^ (r.factorization p / 2)) ^ 2 * p ^ (r.factorization p % 2)) =
      ∏ p ∈ r.primeFactors, p ^ (r.factorization p) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, ← pow_add, mul_comm (r.factorization p / 2) 2, Nat.div_add_mod]
  rw [heq]
  have hprod := Nat.prod_factorization_pow_eq_self hr0
  rwa [Finsupp.prod, Nat.support_factorization] at hprod

lemma sqfRoot_pos {r : ℕ} (hr : 1 ≤ r) : 1 ≤ sqfRoot r := by
  have h := sqfRoot_sq_mul_sqfCore2g hr
  by_contra h0; push Not at h0
  have : sqfRoot r = 0 := by omega
  rw [this] at h; simp at h; omega

lemma sqfCore2g_pos {r : ℕ} (hr : 1 ≤ r) : 1 ≤ sqfCore2g r := by
  have h := sqfRoot_sq_mul_sqfCore2g hr
  by_contra h0; push Not at h0
  have : sqfCore2g r = 0 := by omega
  rw [this] at h; simp at h; omega

lemma sqfRoot_odd {r : ℕ} (hr : 1 ≤ r) (hodd : Odd r) : Odd (sqfRoot r) := by
  have hdvd : sqfRoot r ∣ r := ⟨sqfRoot r * sqfCore2g r, by
    have := sqfRoot_sq_mul_sqfCore2g hr; nlinarith⟩
  exact hodd.of_dvd_nat hdvd

lemma sqfCore2g_odd {r : ℕ} (hr : 1 ≤ r) (hodd : Odd r) : Odd (sqfCore2g r) := by
  have hdvd : sqfCore2g r ∣ r := ⟨sqfRoot r ^ 2, by
    have := sqfRoot_sq_mul_sqfCore2g hr; linarith⟩
  exact hodd.of_dvd_nat hdvd

lemma sqfCore2g_squarefree {r : ℕ} (hr : 1 ≤ r) : Squarefree (sqfCore2g r) := by
  have hc_ne : sqfCore2g r ≠ 0 := by have := sqfCore2g_pos hr; omega
  rw [Nat.squarefree_iff_factorization_le_one hc_ne]
  intro p
  by_cases hp : p.Prime
  · unfold sqfCore2g
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    have hsum_app : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ),
        (∑ q ∈ s, f q) p = ∑ q ∈ s, f q p := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    rw [hsum_app]
    have hterm : ∀ q ∈ r.primeFactors,
        (q ^ (r.factorization q % 2)).factorization p = if q = p then r.factorization p % 2 else 0 := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hqp.factorization, Finsupp.single_apply]
      split_ifs with h
      · subst h; simp
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs <;> omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; omega

lemma sqf_decomp_unique {s₁ c₁ s₂ c₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hc₁ : Squarefree c₁) (hc₂ : Squarefree c₂)
    (heq : s₁ ^ 2 * c₁ = s₂ ^ 2 * c₂) :
    s₁ = s₂ ∧ c₁ = c₂ := by
  have hc₁_ne : c₁ ≠ 0 := hc₁.ne_zero
  have hc₂_ne : c₂ ≠ 0 := hc₂.ne_zero
  have hfac : ∀ p : ℕ, s₁.factorization p = s₂.factorization p ∧ c₁.factorization p = c₂.factorization p := by
    intro p
    have h1 := congrArg (fun n : ℕ => n.factorization p) heq
    rw [Nat.factorization_mul (pow_ne_zero 2 (by omega)) hc₁_ne,
      Nat.factorization_mul (pow_ne_zero 2 (by omega)) hc₂_ne,
      Nat.factorization_pow, Nat.factorization_pow] at h1
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    have hle1 : c₁.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hc₁_ne).mp hc₁ p
    have hle2 : c₂.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hc₂_ne).mp hc₂ p
    omega
  exact ⟨Nat.eq_of_factorization_eq (by omega) (by omega) (fun p => (hfac p).1),
    Nat.eq_of_factorization_eq hc₁_ne hc₂_ne (fun p => (hfac p).2)⟩

/-- Odd integers in `[1, B]`. -/
def oddIcc (B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter Odd

/-- Detection of `Squarefree m` by `∑_{k^2 ∣ m} μ(k)` over `ℝ`. -/
lemma sum_moebius_sq_divisors_eq_ite {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ (Finset.Icc 1 m).filter (fun k => k ^ 2 ∣ m), (ArithmeticFunction.moebius k : ℝ)) =
      if Squarefree m then 1 else 0 := by
  have hrew : (Finset.Icc 1 m).filter (fun k => k ^ 2 ∣ m) = (sqfRoot m).divisors := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    have hsr_pos := sqfRoot_pos hm
    have hsr_ne : sqfRoot m ≠ 0 := by omega
    have hsr_eq := sqfRoot_sq_mul_sqfCore2g hm
    have hsc_sqf := sqfCore2g_squarefree hm
    have hsc_ne : sqfCore2g m ≠ 0 := hsc_sqf.ne_zero
    constructor
    · rintro ⟨⟨hk1, _⟩, hk2⟩
      refine ⟨?_, hsr_ne⟩
      rw [← Nat.factorization_le_iff_dvd (by omega) hsr_ne]
      intro p
      have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (by omega)) (by omega)).mpr hk2 p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
      have hm_fac : m.factorization p = 2 * (sqfRoot m).factorization p + (sqfCore2g m).factorization p := by
        conv_lhs => rw [← hsr_eq]
        rw [Nat.factorization_mul (pow_ne_zero 2 hsr_ne) hsc_ne,
          Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have hle1 : (sqfCore2g m).factorization p ≤ 1 :=
        (Nat.squarefree_iff_factorization_le_one hsc_ne).mp hsc_sqf p
      omega
    · rintro ⟨hkd, _⟩
      have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkd hsr_pos
      have hk2_dvd : k ^ 2 ∣ m := by
        have h1 : k ^ 2 ∣ sqfRoot m ^ 2 := pow_dvd_pow_of_dvd hkd 2
        exact dvd_trans h1 ⟨sqfCore2g m, hsr_eq.symm⟩
      have hk_le : k ≤ m := (Nat.le_of_dvd (by omega) (dvd_trans ⟨k, by ring⟩ hk2_dvd))
      exact ⟨⟨hk1, hk_le⟩, hk2_dvd⟩
  rw [hrew, sum_moebius_divisors_eq_ite_real (sqfRoot_pos hm)]
  have hiff : sqfRoot m = 1 ↔ Squarefree m := by
    constructor
    · intro h1
      have h := sqfRoot_sq_mul_sqfCore2g hm
      rw [h1, one_pow, one_mul] at h
      rw [← h]; exact sqfCore2g_squarefree hm
    · intro hsqf
      have h := sqfRoot_sq_mul_sqfCore2g hm
      have huniq := sqf_decomp_unique (sqfRoot_pos hm) le_rfl (sqfCore2g_squarefree hm) hsqf
        (by rw [h]; ring)
      exact huniq.1
  by_cases h : Squarefree m
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h1 => h (hiff.mp h1)), ite_eq_right h]

/-- Exact swapped algebraic decomposition of `∑_{d ∣ q_odd, Sqf d, 2 ≤ d, q_odd < d * R_cut} (λ₂ / d)`
into: (1) `s > B_sq` tail, (2) `k > B_sq` tail, (3) Regime C (`r_sf < R_small`), and
(4) Regime B (`R_small ≤ r_sf ≤ (R_cut - 1) / s^2`). -/
theorem swapped_divisor_decomp {M E_2 B_sq R_small R_cut : ℕ}
    (hE : 1 ≤ E_2) (hBsq : 1 ≤ B_sq) (hRs : 1 ≤ R_small) (hR : 1 ≤ R_cut)
    (hprod_le : B_sq ^ 2 * R_small ≤ R_cut)
    {w₁ w₂ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0) (hdot : 0 < dotRe w₁ w₂)
    (hre8 : (w₁.re : ZMod 8) = (w₂.re : ZMod 8))
    (he_le : 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2)
    (hq_gt : E_2 * R_cut < (detIm w₁ w₂).natAbs) :
    let q := (detIm w₁ w₂).natAbs
    let q_odd := q / 2 ^ (q.factorization 2)
    let spin := (quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ)
    let S_C := spin *
      ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
        ∑ r_sf ∈ oddSqf (R_small - 1),
          if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0
    let S_B := spin *
      ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
        ∑ r_sf ∈ (oddSqf ((R_cut - 1) / s ^ 2)).filter (fun r => R_small ≤ r),
          if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0
    |(∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ q_odd < d * R_cut),
        (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) - (S_C + S_B)| ≤
      (if ∃ s > B_sq, s ^ 2 ∣ q_odd then (q_odd.divisors.card : ℝ) else 0) +
      ∑ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ q_odd),
        ((q_odd / k ^ 2).divisors.card : ℝ) := by
  dsimp only
  set q := (detIm w₁ w₂).natAbs
  set q_odd := q / 2 ^ (q.factorization 2)
  set spin : ℝ := (quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
  have hqo1 : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
  have hqo_odd : Odd q_odd := Nat.odd_iff.mpr (by
    have := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q ≠ 0); omega)
  have hqo_gt_R : R_cut < q_odd := by
    have hmul : 2 ^ (q.factorization 2) * q_odd = q := Nat.mul_div_cancel' (Nat.ordProj_dvd q 2)
    have hle : q ≤ E_2 * q_odd := by rw [← hmul]; exact Nat.mul_le_mul_right q_odd he_le
    nlinarith
  -- Step 1: Bijection `d ↦ r = q_odd / d` + quadratic reciprocity swap
  have hbij_r :
      (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ q_odd < d * R_cut),
        (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) =
      spin * ∑ r ∈ q_odd.divisors.filter (fun r => r < R_cut ∧ Squarefree (q_odd / r)),
        (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => q_odd / d) ?_ ?_ ?_ ?_
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_sqf, hd2, hd_gt⟩
      have hd_dvd : d ∣ q_odd := Nat.dvd_of_mem_divisors hd_div
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hr_dvd : q_odd / d ∣ q_odd := Nat.div_dvd_of_dvd hd_dvd
      have hmul : d * (q_odd / d) = q_odd := Nat.mul_div_cancel' hd_dvd
      have hr_lt : q_odd / d < R_cut := by nlinarith
      have hdiv_back : q_odd / (q_odd / d) = d := Nat.div_div_self hd_dvd (by omega)
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hr_dvd, by omega⟩, hr_lt, by rw [hdiv_back]; exact hd_sqf⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 : d₁ ∣ q_odd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1
      have h2 : d₂ ∣ q_odd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1
      calc d₁ = q_odd / (q_odd / d₁) := (Nat.div_div_self h1 (by omega)).symm
        _ = q_odd / (q_odd / d₂) := by rw [heq]
        _ = d₂ := Nat.div_div_self h2 (by omega)
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_div, hr_lt, hsqf_d⟩
      have hr_dvd : r ∣ q_odd := Nat.dvd_of_mem_divisors hr_div
      have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
      set d := q_odd / r
      have hmul : r * d = q_odd := Nat.mul_div_cancel' hr_dvd
      have hd_dvd : d ∣ q_odd := Nat.div_dvd_of_dvd hr_dvd
      have hd2 : 2 ≤ d := by nlinarith
      have hd_gt : q_odd < d * R_cut := by
        have hd_pos : 0 < d := by omega
        nlinarith
      refine ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩, hsqf_d, hd2, hd_gt⟩, ?_⟩
      exact Nat.div_div_self hr_dvd (by omega)
    · intro d hd
      have hd_dvd : d ∣ q_odd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      have hr_dvd : q_odd / d ∣ q_odd := Nat.div_dvd_of_dvd hd_dvd
      have hr1 : 1 ≤ q_odd / d := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
      have hswap := jacobiSym_canonicalLam2_swap hw₁ hw₂ hdet hdot hre8 hd_dvd
      dsimp only at hswap
      have hr_eq := sqfRoot_sq_mul_sqfCore2g hr1
      have hs_sq_dvd : sqfRoot (q_odd / d) ^ 2 ∣ q_odd :=
        dvd_trans ⟨sqfCore2g (q_odd / d), hr_eq.symm⟩ hr_dvd
      have hsq1 := jacobiSym_canonicalLam2_sq_eq_one hw₁ hw₂ hdet hs_sq_dvd
      have hjac_r : jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (q_odd / d) =
          jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g (q_odd / d)) := by
        conv_lhs => rw [← hr_eq]
        have hne1 : sqfRoot (q_odd / d) ^ 2 ≠ 0 := by intro h0; rw [h0, zero_mul] at hr_eq; omega
        have hne2 : sqfCore2g (q_odd / d) ≠ 0 := by intro h0; rw [h0, mul_zero] at hr_eq; omega
        rw [jacobiSym.mul_right' _ hne1 hne2, hsq1, one_mul]
      rw [hswap, hjac_r]
      dsimp only [spin]
      push_cast; ring
  -- Step 2: Split `r` into `sqfRoot r > B_sq` vs `sqfRoot r ≤ B_sq`
  set Rset := q_odd.divisors.filter (fun r => r < R_cut ∧ Squarefree (q_odd / r))
  set R_hi := Rset.filter (fun r => B_sq < sqfRoot r)
  set R_lo := Rset.filter (fun r => sqfRoot r ≤ B_sq)
  have hR_split : (∑ r ∈ Rset, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ)) =
      (∑ r ∈ R_hi, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ)) +
      (∑ r ∈ R_lo, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Rset (fun r => B_sq < sqfRoot r)]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext r; simp only [R_lo, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
  -- Bound `|spin| ≤ 1`
  have hspin_abs : |spin| ≤ 1 := by
    dsimp only [spin]
    rw [abs_mul, abs_mul]
    have hq_abs : |(quadrantSpinSign w₁ w₂ : ℝ)| ≤ 1 := by
      unfold quadrantSpinSign; split_ifs <;> norm_num
    have h1_abs := abs_gSpin_le_one w₁
    have h2_abs := abs_gSpin_le_one w₂
    calc |(quadrantSpinSign w₁ w₂ : ℝ)| * |(gSpin w₁ : ℝ)| * |(gSpin w₂ : ℝ)|
        ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul hq_abs h1_abs (abs_nonneg _) (by norm_num))
            h2_abs (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  -- Bound `R_hi`
  have hR_hi_le : |spin * ∑ r ∈ R_hi, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ)| ≤
      if ∃ s > B_sq, s ^ 2 ∣ q_odd then (q_odd.divisors.card : ℝ) else 0 := by
    by_cases hex : ∃ s > B_sq, s ^ 2 ∣ q_odd
    · rw [ite_eq_left hex, abs_mul]
      refine (mul_le_mul hspin_abs ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _) (by norm_num)).trans
        (by rw [one_mul])
      have hterm : ∀ r ∈ R_hi, |(jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ)| ≤ 1 :=
        fun r _ => abs_jacobiSym_le_one_2g _ _
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : R_hi ⊆ q_odd.divisors := fun r hr =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
      exact_mod_cast Finset.card_le_card hsub
    · rw [ite_eq_right hex]
      have hemp : R_hi = ∅ := by
        ext r; simp only [R_hi, Rset, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hr_div, _, _⟩, hgt⟩
        have hr_dvd := Nat.dvd_of_mem_divisors hr_div
        have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
        exact hex ⟨sqfRoot r, hgt, dvd_trans ⟨sqfCore2g r, (sqfRoot_sq_mul_sqfCore2g hr1).symm⟩ hr_dvd⟩
      rw [hemp, Finset.sum_empty, mul_zero, abs_zero]
  -- Step 3: On `R_lo`, expand `Squarefree (q_odd / r)` via Möbius `∑_{k^2 ∣ q_odd / r} μ(k)`
  set R_all := q_odd.divisors.filter (fun r => r < R_cut ∧ sqfRoot r ≤ B_sq)
  have hR_lo_mob :
      (∑ r ∈ R_lo, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ)) =
      (∑ r ∈ R_all, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ) *
        ∑ k ∈ (Finset.Icc 1 B_sq).filter (fun k => k ^ 2 ∣ (q_odd / r)), (ArithmeticFunction.moebius k : ℝ)) +
      (∑ r ∈ R_all, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ) *
        ∑ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ (q_odd / r)), (ArithmeticFunction.moebius k : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    have hrew_lo : (∑ r ∈ R_lo, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ)) =
        ∑ r ∈ R_all, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ) *
          (if Squarefree (q_odd / r) then 1 else 0) := by
      have h1 : (∑ r ∈ R_all, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ) *
            (if Squarefree (q_odd / r) then 1 else 0)) =
          ∑ r ∈ R_all, if Squarefree (q_odd / r) then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ) else 0 :=
        Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [R_all, R_lo, Rset, Finset.mem_filter]; tauto
    rw [hrew_lo]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← mul_add]
    congr 1
    have hr_dvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
    have hqdiv_pos : 1 ≤ q_odd / r := Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd) hr_pos
    rw [← sum_moebius_sq_divisors_eq_ite hqdiv_pos]
    have hdisj : Disjoint
        ((Finset.Icc 1 B_sq).filter (fun k => k ^ 2 ∣ (q_odd / r)))
        ((Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ (q_odd / r))) :=
      Finset.disjoint_left.mpr fun k h1 h2 => by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
        omega
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    have hqdiv_le : q_odd / r ≤ q_odd := Nat.div_le_self _ _
    constructor
    · rintro ⟨⟨hk1, hk_le⟩, hk2⟩
      by_cases hle : k ≤ B_sq
      · exact Or.inl ⟨⟨hk1, hle⟩, hk2⟩
      · exact Or.inr ⟨⟨by omega, hk_le.trans hqdiv_le⟩, hk2⟩
    · rintro (⟨⟨hk1, _⟩, hk2⟩ | ⟨⟨hk1, _⟩, hk2⟩)
      · exact ⟨⟨hk1, Nat.le_of_dvd (by omega) (dvd_trans ⟨k, by ring⟩ hk2)⟩, hk2⟩
      · exact ⟨⟨by omega, Nat.le_of_dvd (by omega) (dvd_trans ⟨k, by ring⟩ hk2)⟩, hk2⟩
  -- Step 4: Bound the `k > B_sq` tail cleanly by swapping `k` outside!
  have hTailK_le :
      |spin * ∑ r ∈ R_all, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ) *
        ∑ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ (q_odd / r)), (ArithmeticFunction.moebius k : ℝ)| ≤
      ∑ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ q_odd),
        ((q_odd / k ^ 2).divisors.card : ℝ) := by
    rw [abs_mul]
    refine (mul_le_mul hspin_abs ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _) (by norm_num)).trans
      (by rw [one_mul])
    have hstep1 :
        (∑ r ∈ R_all, |(jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ) *
          ∑ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ (q_odd / r)), (ArithmeticFunction.moebius k : ℝ)|) ≤
        ∑ r ∈ q_odd.divisors, ∑ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ q_odd),
          if r * k ^ 2 ∣ q_odd then (1 : ℝ) else 0 := by
      refine (Finset.sum_le_sum fun r hr => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
      rw [abs_mul]
      have hj1 := abs_jacobiSym_le_one_2g (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r)
      refine (mul_le_mul hj1 ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _) (by norm_num)).trans
        (by rw [one_mul])
      have hm1 : ∀ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ (q_odd / r)),
          |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := fun k _ => abs_moebius_le_one_2g k
      refine (Finset.sum_le_sum hm1).trans ?_
      rw [← Finset.sum_filter]
      have hsub_k : (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ (q_odd / r)) ⊆
          ((Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ q_odd)).filter (fun k => r * k ^ 2 ∣ q_odd) := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkI, hk2⟩
        have hr_dvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
        have hmul : r * k ^ 2 ∣ q_odd := by
          rcases hk2 with ⟨t, ht⟩
          exact ⟨t, by have := Nat.mul_div_cancel' hr_dvd; rw [← this, ht]; ring⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkI, dvd_trans ⟨r, by ring⟩ hmul⟩, hmul⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_k (fun _ _ _ => by norm_num)
    refine hstep1.trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hk2_dvd := (Finset.mem_filter.mp hk).2
    have hsub_r : q_odd.divisors.filter (fun r => r * k ^ 2 ∣ q_odd) ⊆ (q_odd / k ^ 2).divisors := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, hrk⟩
      have hk2_pos : 0 < k ^ 2 := pow_pos (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1; omega) 2
      have hdiv_pos : 0 < q_odd / k ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hk2_dvd) hk2_pos
      refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
      rcases hrk with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul := Nat.mul_div_cancel' hk2_dvd
      exact Nat.eq_of_mul_eq_mul_left hk2_pos (by nlinarith)
    exact_mod_cast Finset.card_le_card hsub_r
  -- Step 5: Match the `k ≤ B_sq` part identically with `S_C + S_B`!
  have hMain_eq :
      spin * (∑ r ∈ R_all, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ) *
        ∑ k ∈ (Finset.Icc 1 B_sq).filter (fun k => k ^ 2 ∣ (q_odd / r)), (ArithmeticFunction.moebius k : ℝ)) =
      (spin * ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
        ∑ r_sf ∈ oddSqf (R_small - 1),
          if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0) +
      (spin * ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
        ∑ r_sf ∈ (oddSqf ((R_cut - 1) / s ^ 2)).filter (fun r => R_small ≤ r),
          if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0) := by
    rw [← mul_add]
    congr 1
    -- Combine `S_C + S_B` over `r_sf ∈ oddSqf ((R_cut - 1) / s^2)`!
    have hcomb_CB :
        (∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
          ∑ r_sf ∈ oddSqf (R_small - 1),
            if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0) +
        (∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
          ∑ r_sf ∈ (oddSqf ((R_cut - 1) / s ^ 2)).filter (fun r => R_small ≤ r),
            if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0) =
        ∑ s ∈ oddIcc B_sq, ∑ r_sf ∈ oddSqf ((R_cut - 1) / s ^ 2),
          (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) *
            ∑ k ∈ oddSqf B_sq, if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (ArithmeticFunction.moebius k : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← Finset.sum_add_distrib]
      have hs_le : s ≤ B_sq := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
      have hRs_le_div : R_small - 1 ≤ (R_cut - 1) / s ^ 2 := by
        rw [Nat.le_div_iff_mul_le (pow_pos (by omega) 2)]
        have hs2_le : s ^ 2 ≤ B_sq ^ 2 := Nat.pow_le_pow_left hs_le 2
        have h1 : (R_small - 1) * s ^ 2 + s ^ 2 = R_small * s ^ 2 := by
          cases R_small with | zero => omega | succ n => simp [Nat.succ_mul]
        have h2 : R_small * s ^ 2 ≤ R_cut := by
          calc R_small * s ^ 2 = s ^ 2 * R_small := mul_comm _ _
            _ ≤ B_sq ^ 2 * R_small := Nat.mul_le_mul_right _ hs2_le
            _ ≤ R_cut := hprod_le
        have hs2_pos : 1 ≤ s ^ 2 := by nlinarith
        omega
      have hunion_rsf : oddSqf (R_small - 1) ∪ (oddSqf ((R_cut - 1) / s ^ 2)).filter (fun r => R_small ≤ r) =
          oddSqf ((R_cut - 1) / s ^ 2) := by
        ext r; unfold oddSqf; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨⟨h1, h2⟩, h3, h4⟩, _⟩)
          · exact ⟨⟨h1, h2.trans hRs_le_div⟩, h3, h4⟩
          · exact ⟨⟨h1, h2⟩, h3, h4⟩
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          by_cases hlt : r < R_small
          · exact Or.inl ⟨⟨h1, by omega⟩, h3, h4⟩
          · exact Or.inr ⟨⟨⟨h1, h2⟩, h3, h4⟩, by omega⟩
      have hdisj_rsf : Disjoint (oddSqf (R_small - 1))
          ((oddSqf ((R_cut - 1) / s ^ 2)).filter (fun r => R_small ≤ r)) :=
        Finset.disjoint_left.mpr fun r h1 h2 => by
          unfold oddSqf at h1; simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
      have hstep_k : ∀ k ∈ oddSqf B_sq,
          (ArithmeticFunction.moebius k : ℝ) * (∑ r_sf ∈ oddSqf (R_small - 1),
            if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0) +
          (ArithmeticFunction.moebius k : ℝ) * (∑ r_sf ∈ (oddSqf ((R_cut - 1) / s ^ 2)).filter (fun r => R_small ≤ r),
            if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0) =
          ∑ r_sf ∈ oddSqf ((R_cut - 1) / s ^ 2),
            if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
              (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) * (ArithmeticFunction.moebius k : ℝ) else 0 := fun k _ => by
        rw [← mul_add, ← Finset.sum_union hdisj_rsf, hunion_rsf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r_sf _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hstep_k, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r_sf _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hcomb_CB]
    -- Now match `r ∈ R_all` bijectively with `(s, r_sf)` (`s ∈ oddIcc B_sq`, `r_sf ∈ oddSqf ((R_cut - 1) / s^2)`)!
    set SigR := ((oddIcc B_sq).sigma (fun s => oddSqf ((R_cut - 1) / s ^ 2))).filter
      (fun p => p.1 ^ 2 * p.2 ∣ q_odd)
    have hrhs_sig :
        (∑ s ∈ oddIcc B_sq, ∑ r_sf ∈ oddSqf ((R_cut - 1) / s ^ 2),
          (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) *
            ∑ k ∈ oddSqf B_sq, if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (ArithmeticFunction.moebius k : ℝ) else 0) =
        ∑ p ∈ SigR, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) p.2 : ℝ) *
          ∑ k ∈ oddSqf B_sq, if (p.1 ^ 2 * k ^ 2 * p.2) ∣ q_odd then (ArithmeticFunction.moebius k : ℝ) else 0 := by
      symm; rw [Finset.sum_filter, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r_sf _ => ?_
      by_cases hdvd : s ^ 2 * r_sf ∣ q_odd
      · rw [ite_eq_left hdvd]
      · rw [ite_eq_right hdvd]; symm; rw [mul_eq_zero]; right
        exact Finset.sum_eq_zero fun k _ => ite_eq_right fun h =>
          hdvd (dvd_trans ⟨k ^ 2, by ring⟩ h)
    rw [hrhs_sig]
    refine Finset.sum_bij (fun r _ => (⟨sqfRoot r, sqfCore2g r⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_div, hr_lt, hsr_le⟩
      have hr_dvd := Nat.dvd_of_mem_divisors hr_div
      have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
      have hr_odd : Odd r := hqo_odd.of_dvd_nat hr_dvd
      have hsr1 := sqfRoot_pos hr1
      have hsc1 := sqfCore2g_pos hr1
      have heq := sqfRoot_sq_mul_sqfCore2g hr1
      refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, heq.symm ▸ hr_dvd⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsr1, hsr_le⟩, sqfRoot_odd hr1 hr_odd⟩
      · unfold oddSqf; simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hsc1, (Nat.le_div_iff_mul_le (pow_pos (by omega) 2)).mpr ?_⟩,
          sqfCore2g_odd hr1 hr_odd, sqfCore2g_squarefree hr1⟩
        rw [mul_comm, heq]; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : 1 ≤ r₁ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₁).1) (by omega)
      have h2 : 1 ≤ r₂ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₂).1) (by omega)
      have hf := congrArg Sigma.fst heq; have hs := congrArg Sigma.snd heq
      dsimp only at hf hs
      rw [← sqfRoot_sq_mul_sqfCore2g h1, ← sqfRoot_sq_mul_sqfCore2g h2, hf, hs]
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_sig, hp_dvd⟩
      rcases Finset.mem_sigma.mp hp_sig with ⟨hs_m, hc_m⟩
      rcases Finset.mem_filter.mp hs_m with ⟨hsI, _⟩
      rcases Finset.mem_Icc.mp hsI with ⟨hs1, hs_le⟩
      unfold oddSqf at hc_m; simp only [Finset.mem_filter, Finset.mem_Icc] at hc_m
      rcases hc_m with ⟨⟨hc1, hc_le⟩, _, hc_sqf⟩
      set r := p.1 ^ 2 * p.2
      have hr1 : 1 ≤ r := Nat.mul_pos (pow_pos (by omega) 2) (by omega)
      have hr_lt : r < R_cut := by
        have h := (Nat.le_div_iff_mul_le (pow_pos (by omega) 2)).mp hc_le
        dsimp only [r]; rw [mul_comm]; omega
      have huniq := sqf_decomp_unique (sqfRoot_pos hr1) hs1 (sqfCore2g_squarefree hr1) hc_sqf
        (sqfRoot_sq_mul_sqfCore2g hr1)
      refine ⟨r, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hp_dvd, by omega⟩, hr_lt, huniq.1 ▸ hs_le⟩, ?_⟩
      cases p; simp only [Sigma.mk.injEq] at *; exact ⟨huniq.1, heq_of_eq huniq.2⟩
    · intro r hr
      dsimp only
      congr 1
      have hr_dvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
      have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
      have heq := sqfRoot_sq_mul_sqfCore2g hr1
      rw [← Finset.sum_filter]
      symm
      rw [← Finset.sum_subset (s₁ := (oddSqf B_sq).filter (fun k => sqfRoot r ^ 2 * k ^ 2 * sqfCore2g r ∣ q_odd))
        (s₂ := (Finset.Icc 1 B_sq).filter (fun k => k ^ 2 ∣ q_odd / r))]
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hk_odd, hmul⟩
        unfold oddSqf at hk_odd; simp only [Finset.mem_filter] at hk_odd
        refine Finset.mem_filter.mpr ⟨hk_odd.1, ?_⟩
        rcases hmul with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have h1 := Nat.mul_div_cancel' hr_dvd
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r)
          (by calc r * (q_odd / r) = q_odd := h1
            _ = sqfRoot r ^ 2 * k ^ 2 * sqfCore2g r * t := ht
            _ = (sqfRoot r ^ 2 * sqfCore2g r) * (k ^ 2 * t) := by ring
            _ = r * (k ^ 2 * t) := by rw [heq])
      · intro k hk hnot
        rcases Finset.mem_filter.mp hk with ⟨hkI, hk2⟩
        by_cases hsqf : Squarefree k
        · exfalso
          have hmul : sqfRoot r ^ 2 * k ^ 2 * sqfCore2g r ∣ q_odd := by
            rcases hk2 with ⟨t, ht⟩
            have h1 := Nat.mul_div_cancel' hr_dvd
            exact ⟨t, by calc q_odd = r * (q_odd / r) := h1.symm
              _ = (sqfRoot r ^ 2 * sqfCore2g r) * (k ^ 2 * t) := by rw [heq, ht]
              _ = sqfRoot r ^ 2 * k ^ 2 * sqfCore2g r * t := by ring⟩
          have hk_odd : Odd k := hqo_odd.of_dvd_nat (dvd_trans ⟨sqfRoot r ^ 2 * k * sqfCore2g r, by ring⟩ hmul)
          exact hnot (Finset.mem_filter.mpr ⟨by unfold oddSqf; simp only [Finset.mem_filter]; exact ⟨hkI, hk_odd, hsqf⟩, hmul⟩)
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqf]; simp
  rw [hbij_r, hR_split, mul_add, hR_lo_mob, mul_add, hMain_eq]
  have halg : ∀ a b c : ℝ, a + (b + c) - b = a + c := fun _ _ _ => by ring
  rw [halg]
  linarith [abs_add_le
    (spin * ∑ r ∈ R_hi, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ))
    (spin * ∑ r ∈ R_all, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (sqfCore2g r) : ℝ) *
      ∑ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ (q_odd / r)), (ArithmeticFunction.moebius k : ℝ)),
    hR_hi_le, hTailK_le]

/-! ## Section 2: Complete Regime C Bound for Fixed `w₁` (`regimeC_fixedZ_single_w1_le`) -/

/-- Exact pair factorization of `r_sf ∈ oddSqf (R_small - 1)` dividing `q_odd` into
`r_b = gcd(r_sf, |w₁.re|)` and `r_a = r_sf / r_b`. -/
private lemma regimeC_rsf_pair_sum {M R_small s k : ℕ}
    (_hs : 1 ≤ s) (_hk : 1 ≤ k) (hs_odd : Odd s) (hk_odd : Odd k)
    {w₁ w₂ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0) :
    let q := (detIm w₁ w₂).natAbs
    let q_odd := q / 2 ^ (q.factorization 2)
    (∑ r_sf ∈ oddSqf (R_small - 1),
      if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0) =
    ∑ r_b ∈ (oddSqf (R_small - 1)).filter (fun r_b => r_b ∣ w₁.re.natAbs),
      ∑ r_a ∈ (oddSqf (R_small - 1)).filter (fun r_a => Nat.Coprime r_a w₁.re.natAbs ∧ r_b * r_a ≤ R_small - 1),
        if (r_b : ℤ) ∣ w₂.re ∧ ((s ^ 2 * k ^ 2 * r_a * r_b : ℕ) : ℤ) ∣ detIm w₁ w₂ then
          (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ) *
            ((jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ))
        else 0 := by
  dsimp only
  set q := (detIm w₁ w₂).natAbs
  set q_odd := q / 2 ^ (q.factorization 2)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
  have hqo1 : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
  set Bset := (oddSqf (R_small - 1)).filter (fun r_b => r_b ∣ w₁.re.natAbs)
  let Aset : ℕ → Finset ℕ := fun r_b =>
    (oddSqf (R_small - 1)).filter (fun r_a => Nat.Coprime r_a w₁.re.natAbs ∧ r_b * r_a ≤ R_small - 1)
  set Sig := (Bset.sigma Aset).filter
    (fun p => (p.1 : ℤ) ∣ w₂.re ∧ ((s ^ 2 * k ^ 2 * p.2 * p.1 : ℕ) : ℤ) ∣ detIm w₁ w₂)
  have hrhs_sig :
      (∑ r_b ∈ Bset, ∑ r_a ∈ Aset r_b,
        if (r_b : ℤ) ∣ w₂.re ∧ ((s ^ 2 * k ^ 2 * r_a * r_b : ℕ) : ℤ) ∣ detIm w₁ w₂ then
          (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ) *
            ((jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ))
        else 0) =
      ∑ p ∈ Sig, (jacobiSym w₁.im p.1 : ℝ) * (jacobiSym w₁.re p.2 : ℝ) *
        ((jacobiSym w₂.im p.1 : ℝ) * (jacobiSym w₂.re p.2 : ℝ)) := by
    symm; rw [Finset.sum_filter, Finset.sum_sigma]
  rw [hrhs_sig, ← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ => (⟨Nat.gcd r w₁.re.natAbs, r / Nat.gcd r w₁.re.natAbs⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_sq, hdvd_all⟩
    unfold oddSqf at hr_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hr_sq
    rcases hr_sq with ⟨⟨hr1, hr_le⟩, hr_odd, hr_sqf⟩
    have hr_qo : r ∣ q_odd := dvd_trans ⟨s ^ 2 * k ^ 2, by ring⟩ hdvd_all
    have hsp := jacobiSym_canonicalLam2_dvd_split hw₁ hw₂ hdet hr1 hr_odd hr_sqf hr_qo
    dsimp only at hsp
    rcases hsp with ⟨hr_eq, hrb_re1, hrb_re2, hra_cop1, _, _⟩
    set r_b := Nat.gcd r w₁.re.natAbs
    set r_a := r / r_b
    have hrb_dvd_r : r_b ∣ r := Nat.gcd_dvd_left _ _
    have hra_dvd_r : r_a ∣ r := ⟨r_b, by rw [mul_comm]; exact hr_eq⟩
    have hrb1 : 1 ≤ r_b := Nat.pos_of_dvd_of_pos hrb_dvd_r (by omega)
    have hra1 : 1 ≤ r_a := Nat.pos_of_dvd_of_pos hra_dvd_r (by omega)
    have hrb_le : r_b ≤ R_small - 1 := (Nat.le_of_dvd (by omega) hrb_dvd_r).trans hr_le
    have hra_le : r_a ≤ R_small - 1 := (Nat.le_of_dvd (by omega) hra_dvd_r).trans hr_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, Int.natCast_dvd.mpr hrb_re2, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, hrb_re1⟩
      unfold oddSqf; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hrb1, hrb_le⟩, hr_odd.of_dvd_nat hrb_dvd_r, hr_sqf.squarefree_of_dvd hrb_dvd_r⟩
    · refine Finset.mem_filter.mpr ⟨?_, hra_cop1, by rw [← hr_eq]; exact hr_le⟩
      unfold oddSqf; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hra1, hra_le⟩, hr_odd.of_dvd_nat hra_dvd_r, hr_sqf.squarefree_of_dvd hra_dvd_r⟩
    · have hprod_eq : s ^ 2 * k ^ 2 * r_a * r_b = s ^ 2 * k ^ 2 * r := by
        calc s ^ 2 * k ^ 2 * r_a * r_b = s ^ 2 * k ^ 2 * (r_b * r_a) := by ring
          _ = s ^ 2 * k ^ 2 * r := by rw [← hr_eq]
      dsimp only
      rw [hprod_eq]
      exact Int.natCast_dvd.mpr (dvd_trans hdvd_all (Nat.ordCompl_dvd q 2))
  · intro r₁ _ r₂ _ heq
    have h1 := congrArg Sigma.fst heq; have h2 := congrArg Sigma.snd heq; dsimp only at h1 h2
    calc r₁ = Nat.gcd r₁ w₁.re.natAbs * (r₁ / Nat.gcd r₁ w₁.re.natAbs) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ w₁.re.natAbs)).symm
      _ = Nat.gcd r₂ w₁.re.natAbs * (r₂ / Nat.gcd r₂ w₁.re.natAbs) := by rw [h2, h1]
      _ = r₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left r₂ w₁.re.natAbs)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_sig, hrb_re2Z, hdvdZ⟩
    rcases Finset.mem_sigma.mp hp_sig with ⟨hrb_m, hra_m⟩
    rcases Finset.mem_filter.mp hrb_m with ⟨hrb_sq, hrb_re1⟩
    rcases Finset.mem_filter.mp hra_m with ⟨hra_sq, hra_cop1, hprod_le⟩
    unfold oddSqf at hrb_sq hra_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hrb_sq hra_sq
    rcases hrb_sq with ⟨⟨hrb1, _⟩, hrb_odd, hrb_sqf⟩
    rcases hra_sq with ⟨⟨hra1, _⟩, hra_odd, hra_sqf⟩
    set r := p.1 * p.2
    have hcop_ab : Nat.Coprime p.2 p.1 := hra_cop1.coprime_dvd_right hrb_re1
    have hr_odd : Odd r := hrb_odd.mul hra_odd
    have hr_sqf : Squarefree r := (Nat.squarefree_mul hcop_ab.symm).mpr ⟨hrb_sqf, hra_sqf⟩
    have hall_odd : Odd (s ^ 2 * k ^ 2 * r) := ((hs_odd.pow).mul (hk_odd.pow)).mul hr_odd
    have hall_q : s ^ 2 * k ^ 2 * r ∣ q := by
      have h1 : s ^ 2 * k ^ 2 * p.2 * p.1 ∣ q := Int.natCast_dvd.mp hdvdZ
      have heq : s ^ 2 * k ^ 2 * p.2 * p.1 = s ^ 2 * k ^ 2 * r := by dsimp only [r]; ring
      rwa [heq] at h1
    have hall_qo : s ^ 2 * k ^ 2 * r ∣ q_odd := (odd_dvd_oddPart_iff hall_odd hq1).mpr hall_q
    have hgcd_eq : Nat.gcd r w₁.re.natAbs = p.1 := by
      dsimp only [r]; rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel p.1 hra_cop1, Nat.gcd_eq_left hrb_re1]
    have hdiv_eq : r / Nat.gcd r w₁.re.natAbs = p.2 := by
      rw [hgcd_eq]; exact Nat.mul_div_cancel_left p.2 (by omega)
    refine ⟨r, Finset.mem_filter.mpr ⟨?_, hall_qo⟩, ?_⟩
    · unfold oddSqf; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hrb1 hra1, hprod_le⟩, hr_odd, hr_sqf⟩
    · cases p; simp only [Sigma.mk.injEq] at *; exact ⟨hgcd_eq, heq_of_eq hdiv_eq⟩
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_sq, hdvd_all⟩
    unfold oddSqf at hr_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hr_sq
    rcases hr_sq with ⟨⟨hr1, _⟩, hr_odd, hr_sqf⟩
    have hr_qo : r ∣ q_odd := dvd_trans ⟨s ^ 2 * k ^ 2, by ring⟩ hdvd_all
    have hsp := jacobiSym_canonicalLam2_dvd_split hw₁ hw₂ hdet hr1 hr_odd hr_sqf hr_qo
    dsimp only at hsp
    rw [hsp.2.2.2.2.2]; push_cast; ring

/-- Bad squares including the `w₂.re = 0` axis line, bounded by `(6 * H + 42) * N`. -/
private lemma regimeC_badSquares_tau_le {X z₀ H M L_sq : ℕ}
    (hM : 1 ≤ M) (hLsq : 1 ≤ L_sq) (hLsq_le : L_sq ≤ Nat.sqrt (2 * M))
    {z : ℝ × ℝ} (hz : z.1 ≠ 0 ∨ z.2 ≠ 0)
    {w₁ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M) :
    let L := Nat.sqrt (2 * M)
    let N := gridCount L L_sq
    let badSqC := (Finset.range N ×ˢ Finset.range N).filter fun p =>
      ¬ isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2 ∨
      ((∃ u ∈ gridSquare L L_sq p.1 p.2, (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ) ≤ 0) ∧
       (∃ u ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ))) ∨
      ((∃ u ∈ gridSquare L L_sq p.1 p.2, (1 : ℝ) * (u.re : ℝ) + (0 : ℝ) * (u.im : ℝ) ≤ 0) ∧
       (∃ u ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (1 : ℝ) * (u.re : ℝ) + (0 : ℝ) * (u.im : ℝ)))
    (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ =>
        detIm w₁ w₂ ≠ 0 ∧ ∃ p ∈ badSqC, w₂ ∈ gridSquare L L_sq p.1 p.2),
      (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) ≤
      12 * Real.sqrt ((6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
        (Real.log (2 * (M : ℝ)) + 1) ^ 2 := by
  dsimp only
  set L := Nat.sqrt (2 * M)
  set N := gridCount L L_sq
  set badSqC := (Finset.range N ×ˢ Finset.range N).filter fun p =>
    ¬ isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2 ∨
    ((∃ u ∈ gridSquare L L_sq p.1 p.2, (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ) ≤ 0) ∧
     (∃ u ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ))) ∨
    ((∃ u ∈ gridSquare L L_sq p.1 p.2, (1 : ℝ) * (u.re : ℝ) + (0 : ℝ) * (u.im : ℝ) ≤ 0) ∧
     (∃ u ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (1 : ℝ) * (u.re : ℝ) + (0 : ℝ) * (u.im : ℝ)))
  set badSq1 := (Finset.range N ×ˢ Finset.range N).filter fun p =>
    ¬ isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2 ∨
    ((∃ u ∈ gridSquare L L_sq p.1 p.2, (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ) ≤ 0) ∧
     (∃ u ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ)))
  set badAxis := (Finset.range N ×ˢ Finset.range N).filter fun p =>
    (∃ u ∈ gridSquare L L_sq p.1 p.2, (1 : ℝ) * (u.re : ℝ) + (0 : ℝ) * (u.im : ℝ) ≤ 0) ∧
    (∃ u ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (1 : ℝ) * (u.re : ℝ) + (0 : ℝ) * (u.im : ℝ))
  have hS_sub : (primaryPrimitiveSet M).filter (fun w₂ =>
      detIm w₁ w₂ ≠ 0 ∧ ∃ p ∈ badSqC, w₂ ∈ gridSquare L L_sq p.1 p.2) ⊆
      badSqC.biUnion (fun p => gridSquare L L_sq p.1 p.2) := by
    intro w₂ hw₂
    rcases (Finset.mem_filter.mp hw₂).2.2 with ⟨p, hp, hwp⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp, hwp⟩
  have hbad_card : badSqC.card ≤ (6 * H + 42) * N := by
    have hsub : badSqC ⊆
        ((Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2)) ∪
        ((Finset.range N ×ˢ Finset.range N).filter (fun p =>
          (∃ u ∈ gridSquare L L_sq p.1 p.2, (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ) ≤ 0) ∧
          (∃ u ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ)))) ∪
        badAxis := by
      intro p hp
      simp only [badSqC, badAxis, Finset.mem_union, Finset.mem_filter] at hp ⊢
      rcases hp with ⟨h1, h2 | h3 | h4⟩
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h1, h3⟩)
      · exact Or.inr ⟨h1, h4⟩
    have hbd : ((Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2)).card ≤
        (6 * H + 36) * N :=
      card_boundaryGridSquares_le (X := X) (z₀ := z₀) (H := H) (M := M) (L := L) hLsq hz
    have hline1 : ((Finset.range N ×ˢ Finset.range N).filter (fun p =>
        (∃ u ∈ gridSquare L L_sq p.1 p.2, (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ) ≤ 0) ∧
        (∃ u ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ)))).card ≤ 3 * N := by
      have hre_ne : w₁.re ≠ 0 := by rcases (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1 with ⟨h, _, _⟩; omega
      exact card_gridSquares_crossing_line hLsq (w₁.im : ℝ) (-w₁.re : ℝ) 0 (Or.inr (by exact_mod_cast neg_ne_zero.mpr hre_ne))
    have hline2 : badAxis.card ≤ 3 * N :=
      card_gridSquares_crossing_line hLsq 1 0 0 (Or.inl one_ne_zero)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le
      ((Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2))
      ((Finset.range N ×ˢ Finset.range N).filter (fun p =>
        (∃ u ∈ gridSquare L L_sq p.1 p.2, (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ) ≤ 0) ∧
        (∃ u ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ))))
    calc badSqC.card ≤ (6 * H + 36) * N + 3 * N + 3 * N := by omega
      _ = (6 * H + 42) * N := by ring
  set S := (primaryPrimitiveSet M).filter (fun w₂ =>
    detIm w₁ w₂ ≠ 0 ∧ ∃ p ∈ badSqC, w₂ ∈ gridSquare L L_sq p.1 p.2)
  have hS_card : (S.card : ℝ) ≤ 4 * (6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) := by
    have hsq_card : ∀ p ∈ badSqC, (gridSquare L L_sq p.1 p.2).card ≤ L_sq * L_sq := fun p _ => by
      unfold gridSquare
      refine (Finset.card_image_le).trans ?_
      rw [Finset.card_product, Finset.card_range]
    have hc1 : S.card ≤ badSqC.card * (L_sq * L_sq) := by
      refine (Finset.card_le_card hS_sub).trans ?_
      refine (Finset.card_biUnion_le).trans ?_
      exact (Finset.sum_le_sum hsq_card).trans (by rw [Finset.sum_const, smul_eq_mul])
    have hc2 : S.card ≤ (6 * H + 42) * (N * L_sq) * L_sq := by
      calc S.card ≤ badSqC.card * (L_sq * L_sq) := hc1
        _ ≤ ((6 * H + 42) * N) * (L_sq * L_sq) := Nat.mul_le_mul_right _ hbad_card
        _ = (6 * H + 42) * (N * L_sq) * L_sq := by ring
    have hNL : N * L_sq ≤ 4 * L := (gridCount_mul_le (L := L) hLsq).trans (by omega)
    have hc3 : S.card ≤ 4 * (6 * H + 42) * L * L_sq := by
      calc S.card ≤ (6 * H + 42) * (N * L_sq) * L_sq := hc2
        _ ≤ (6 * H + 42) * (4 * L) * L_sq := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNL)
        _ = 4 * (6 * H + 42) * L * L_sq := by ring
    exact_mod_cast hc3
  have hL2_tau : (∑ w₂ ∈ S, (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) ^ 2) ≤
      36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4 := by
    have hsub_all : S ⊆ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0) := fun w₂ hw₂ => by
      rcases Finset.mem_filter.mp hw₂ with ⟨h1, h2, _⟩; exact Finset.mem_filter.mpr ⟨h1, h2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun _ _ _ => sq_nonneg _)).trans ?_
    have hpt : ∀ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) ^ 2 ≤
        ((detIm w₁ w₂).natAbs.divisors.card : ℝ) ^ 2 := fun w₂ hw₂ => by
      have hq1 : 1 ≤ (detIm w₁ w₂).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Finset.mem_filter.mp hw₂).2)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_divisors_oddPart_le _ hq1) 2
    refine (Finset.sum_le_sum hpt).trans ?_
    have hfiber : (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          ((detIm w₁ w₂).natAbs.divisors.card : ℝ) ^ 2) ≤
        ∑ m ∈ Finset.Icc 1 (2 * M), (18 : ℝ) * ((m.divisors.card : ℝ) ^ 2) := by
      have hmaps : ∀ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          (detIm w₁ w₂).natAbs ∈ Finset.Icc 1 (2 * M) := fun w₂ hw₂ =>
        Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Finset.mem_filter.mp hw₂).2),
          detIm_natAbs_le_two_mul hw₁ (Finset.mem_filter.mp hw₂).1⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun m _ => ?_
      have hcongr : (∑ w₂ ∈ ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter
            (fun w₂ => (detIm w₁ w₂).natAbs = m), ((detIm w₁ w₂).natAbs.divisors.card : ℝ) ^ 2) =
          ((((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter
            (fun w₂ => (detIm w₁ w₂).natAbs = m)).card : ℝ) * ((m.divisors.card : ℝ) ^ 2) := by
        rw [Finset.sum_congr rfl (fun w₂ hw₂ => by rw [(Finset.mem_filter.mp hw₂).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      have hsub_m : ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter
          (fun w₂ => (detIm w₁ w₂).natAbs = m) ⊆
          (primaryPrimitiveSet M).filter (fun w₂ => (detIm w₁ w₂).natAbs = m) := fun w₂ hw₂ =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).1, (Finset.mem_filter.mp hw₂).2⟩
      have hc : ((((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter
          (fun w₂ => (detIm w₁ w₂).natAbs = m)).card : ℝ) ≤ 18 := by
        exact_mod_cast (Finset.card_le_card hsub_m).trans (card_w2_of_detIm_eq_le hM hw₁ (m := m))
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    refine hfiber.trans ?_
    rw [← Finset.mul_sum]
    have hsum := sum_divisors_pow_le 2 (2 * M) (by omega)
    have h2 : (18 : ℝ) * ((2 * M : ℕ) : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 =
        36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4 := by push_cast; ring
    calc (18 : ℝ) * (∑ m ∈ Finset.Icc 1 (2 * M), (m.divisors.card : ℝ) ^ 2)
        ≤ (18 : ℝ) * (((2 * M : ℕ) : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ (2 ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4 := by norm_num; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
    (fun w₂ => (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsq_le : (∑ w₂ ∈ S, (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) ^ 2 ≤
      (12 * Real.sqrt ((6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
        (Real.log (2 * (M : ℝ)) + 1) ^ 2) ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) + 1 := by
      have : (1 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
      linarith [Real.log_nonneg this]
    calc _ ≤ (4 * (6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ)) *
            (36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4) :=
          hcs.trans (mul_le_mul hS_card hL2_tau (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      _ = 144 * ((6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 4 := by ring
      _ = (12 * Real.sqrt ((6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
            (Real.log (2 * (M : ℝ)) + 1) ^ 2) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
    linarith [Real.log_nonneg this]
  exact le_of_sq_le_sq hsq_le (by positivity)

set_option maxHeartbeats 800000 in
/-- **Complete Regime C Bound for a Single Fixed `w₁ ∈ primaryPrimitiveSet M`**:
uses `gSpin_eq_zero_of_not_primitive` (zero Möbius inversion needed on `w₂`!),
`ite_factorization_two_eq_sub`, and `regimeC_allSquares_sum_le`. -/
theorem regimeC_fixedZ_single_w1_le {X z₀ H G₀ M E_2 B_sq R_small L_sq : ℕ}
    (hX : 100000 ≤ X) (hM : 1 ≤ M) (hG₀ : 1 ≤ G₀) (hE : 1 ≤ E_2)
    (hBsq : 1 ≤ B_sq) (hRs : 1 ≤ R_small) (hLsq : 1 ≤ L_sq) (hLsq_le : L_sq ≤ Nat.sqrt (2 * M))
    {z : ℝ × ℝ} (hz : z.1 ≠ 0 ∨ z.2 ≠ 0)
    {w₁ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M) :
    let L := Nat.sqrt (2 * M)
    let N := gridCount L L_sq
    let e_max := Nat.log 2 E_2
    let q_im_max : ℕ := 2 ^ (e_max + 3) * G₀ * B_sq ^ 4 * R_small ^ 2
    |∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ =>
        detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2),
      let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
      normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
        (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
        ((quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
          ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
            ∑ r_sf ∈ oddSqf (R_small - 1),
              if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0)| ≤
      4 * (B_sq : ℝ) ^ 2 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (12 * Real.sqrt ((6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
          (Real.log (2 * (M : ℝ)) + 1) ^ 2 +
         18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) +
      8 * ((e_max + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (B_sq : ℝ) ^ 2 * (R_small : ℝ) ^ 2 *
        (8 * (L : ℝ) * (q_im_max : ℝ) * ((Nat.sqrt (2 * L) + 1 : ℕ) : ℝ) +
         8 * (N : ℝ) * (q_im_max : ℝ) * ((R_small : ℝ) ^ 2) * (L : ℝ) *
           Real.sqrt (2 * (L : ℝ) * (R_small : ℝ)) *
           (Real.log (2 * (L : ℝ) * (R_small : ℝ)) + 1) ^ 3) := by
  dsimp only
  set L := Nat.sqrt (2 * M)
  set N := gridCount L L_sq
  set e_max := Nat.log 2 E_2
  set q_im_max := 2 ^ (e_max + 3) * G₀ * B_sq ^ 4 * R_small ^ 2
  have hpri₁ : IsPrimary w₁ := (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1
  have hw₁_odd : Odd w₁.re.natAbs := by
    rcases hpri₁ with ⟨h1, _, _⟩
    rw [Nat.odd_iff]; omega
  have hlogG_nn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀
    linarith [Real.log_nonneg this]
  set badSqC := (Finset.range N ×ˢ Finset.range N).filter fun p =>
    ¬ isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2 ∨
    ((∃ u ∈ gridSquare L L_sq p.1 p.2, (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ) ≤ 0) ∧
     (∃ u ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ))) ∨
    ((∃ u ∈ gridSquare L L_sq p.1 p.2, (1 : ℝ) * (u.re : ℝ) + (0 : ℝ) * (u.im : ℝ) ≤ 0) ∧
     (∃ u ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (1 : ℝ) * (u.re : ℝ) + (0 : ℝ) * (u.im : ℝ)))
  set goodSqC := (Finset.range N ×ˢ Finset.range N).filter (fun p => p ∉ badSqC)
  let F_C : GaussianInt → ℝ := fun w₂ =>
    if detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2 then
      let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
      normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
        (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
        ((quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
          ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
            ∑ r_sf ∈ oddSqf (R_small - 1),
              if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0)
    else 0
  have hFC_bound : ∀ w₂ ∈ primaryPrimitiveSet M,
      |F_C w₂| ≤ if detIm w₁ w₂ ≠ 0 then
        4 * (B_sq : ℝ) ^ 2 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
          (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)
      else 0 := by
    intro w₂ hw₂
    dsimp only [F_C]
    by_cases hcond : detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2
    · rw [ite_eq_left hcond, ite_eq_left hcond.1]
      set q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
      have hq1 : 1 ≤ (detIm w₁ w₂).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcond.1)
      have hqo1 : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
      have hf1 : |normBoxF X z₀ H z w₂| ≤ 1 := by
        rw [abs_of_nonneg (normBoxF_nonneg _ _ _ _ _)]; exact normBoxF_le_one hX _ _
      have hc8 : |dispC8 w₁ w₂| ≤ 4 := by
        unfold dispC8; rw [c8_count_primary hpri₁ (mem_primaryPrimitiveSet_iff.mp hw₂).2.2.1]
        split_ifs <;> norm_num
      have hg : |∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)| ≤
          (Real.log (G₀ : ℝ) + 1) ^ 2 := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
        exact sum_divisors_inv_totient_le hG₀
      have hspin : |(quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ)| ≤ 1 := by
        rw [abs_mul, abs_mul]
        have hq_a : |(quadrantSpinSign w₁ w₂ : ℝ)| ≤ 1 := by unfold quadrantSpinSign; split_ifs <;> norm_num
        have h1_a := abs_gSpin_le_one w₁
        have h2_a := abs_gSpin_le_one w₂
        calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul hq_a h1_a (abs_nonneg _) (by norm_num)) h2_a (abs_nonneg _) (by norm_num)
          _ = 1 := by ring
      have hsum_s : |∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
            ∑ r_sf ∈ oddSqf (R_small - 1),
              if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0| ≤
          (B_sq : ℝ) ^ 2 * (q_odd.divisors.card : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hper_s : ∀ s ∈ oddIcc B_sq,
            |∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
              ∑ r_sf ∈ oddSqf (R_small - 1),
                if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                  (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0| ≤
            (B_sq : ℝ) * (q_odd.divisors.card : ℝ) := fun s _ => by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hper_k : ∀ k ∈ oddSqf B_sq,
              |(ArithmeticFunction.moebius k : ℝ) *
                ∑ r_sf ∈ oddSqf (R_small - 1),
                  if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                    (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0| ≤ (q_odd.divisors.card : ℝ) := fun k _ => by
            rw [abs_mul]
            have hm1 := abs_moebius_le_one_2g k
            refine (mul_le_mul hm1 ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
            have hpt : ∀ r ∈ oddSqf (R_small - 1),
                |if (s ^ 2 * k ^ 2 * r) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r : ℝ) else 0| ≤
                if r ∣ q_odd then (1 : ℝ) else 0 := fun r _ => by
              split_ifs with h1 h2
              · exact abs_jacobiSym_le_one_2g _ _
              · exact absurd (dvd_trans ⟨s ^ 2 * k ^ 2, by ring⟩ h1) h2
              · norm_num
              · norm_num
            refine (Finset.sum_le_sum hpt).trans ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hsub : (oddSqf (R_small - 1)).filter (fun r => r ∣ q_odd) ⊆ q_odd.divisors := fun r hr =>
              Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hr).2, by omega⟩
            exact_mod_cast Finset.card_le_card hsub
          refine (Finset.sum_le_sum hper_k).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((oddSqf B_sq).card : ℝ) ≤ (B_sq : ℝ) := by
            exact_mod_cast (Finset.card_le_card (oddSqf_subset_Icc_2g B_sq)).trans (by rw [Nat.card_Icc]; omega)
          exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)
        refine (Finset.sum_le_sum hper_s).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((oddIcc B_sq).card : ℝ) ≤ (B_sq : ℝ) := by
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
        calc ((oddIcc B_sq).card : ℝ) * ((B_sq : ℝ) * (q_odd.divisors.card : ℝ))
            ≤ (B_sq : ℝ) * ((B_sq : ℝ) * (q_odd.divisors.card : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (B_sq : ℝ) ^ 2 * (q_odd.divisors.card : ℝ) := by ring
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      calc |normBoxF X z₀ H z w₂| * |dispC8 w₁ w₂| *
            |∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)| *
            (|(quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ)| * |∑ s ∈ oddIcc B_sq, _|)
          ≤ 1 * 4 * (Real.log (G₀ : ℝ) + 1) ^ 2 * (1 * ((B_sq : ℝ) ^ 2 * (q_odd.divisors.card : ℝ))) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul hf1 hc8 (abs_nonneg _) (by norm_num))
              hg (abs_nonneg _) (by norm_num))
              (mul_le_mul hspin hsum_s (abs_nonneg _) (by norm_num))
              (by positivity) (by positivity)
        _ = 4 * (B_sq : ℝ) ^ 2 * (Real.log (G₀ : ℝ) + 1) ^ 2 * (q_odd.divisors.card : ℝ) := by ring
    · rw [ite_eq_right hcond, abs_zero]; split_ifs <;> positivity
  have hrew_F : (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ =>
        detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2),
      let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
      normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
        (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
        ((quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
          ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
            ∑ r_sf ∈ oddSqf (R_small - 1),
              if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0)) =
      ∑ w₂ ∈ primaryPrimitiveSet M, F_C w₂ := Finset.sum_filter _ _
  rw [hrew_F, sum_primaryPrimitiveSet_eq_sum_gridSquares hLsq F_C]
  have hdisj_bg : Disjoint badSqC goodSqC :=
    Finset.disjoint_filter.mpr (fun p hp h1 h2 => h2 (Finset.mem_filter.mpr ⟨hp, h1⟩))
  have hunion_bg : badSqC ∪ goodSqC = Finset.range N ×ˢ Finset.range N := by
    ext p; simp only [Finset.mem_union, badSqC, goodSqC, Finset.mem_filter]; tauto
  have hsq_split :
      (∑ p ∈ Finset.range N ×ˢ Finset.range N,
        ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M), F_C w₂) =
      (∑ p ∈ badSqC, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M), F_C w₂) +
      (∑ p ∈ goodSqC, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ w₂.norm = (M : ℤ)), F_C w₂) +
      (∑ p ∈ goodSqC, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm), F_C w₂) := by
    rw [← hunion_bg, Finset.sum_union hdisj_bg, add_assoc]
    congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hdisj2 : Disjoint
        ((gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ w₂.norm = (M : ℤ)))
        ((gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hunion2 :
        ((gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ w₂.norm = (M : ℤ))) ∪
        ((gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm)) =
        (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M) := by
      ext w₂; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le (mem_primaryPrimitiveSet_iff.mp h2).1 with heq | hlt
        · exact Or.inl ⟨h1, h2, heq.symm⟩
        · exact Or.inr ⟨h1, h2, hlt⟩
    rw [← Finset.sum_union hdisj2, hunion2]
  rw [hsq_split]
  -- Part A: badSqC
  have hPartA :
      |∑ p ∈ badSqC, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M), F_C w₂| ≤
      4 * (B_sq : ℝ) ^ 2 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (12 * Real.sqrt ((6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
          (Real.log (2 * (M : ℝ)) + 1) ^ 2) := by
    have hrew : (∑ p ∈ badSqC, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M), F_C w₂) =
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => ∃ p ∈ badSqC, w₂ ∈ gridSquare L L_sq p.1 p.2), F_C w₂ := by
      have h1 := sum_primaryPrimitiveSet_eq_sum_gridSquares (M := M) hLsq
        (fun w₂ => if ∃ p ∈ badSqC, w₂ ∈ gridSquare L L_sq p.1 p.2 then F_C w₂ else 0)
      dsimp only at h1; rw [← Finset.sum_filter] at h1; rw [h1, ← hunion_bg, Finset.sum_union hdisj_bg]
      have hgood0 : (∑ p ∈ goodSqC, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
            if ∃ q ∈ badSqC, w₂ ∈ gridSquare L L_sq q.1 q.2 then F_C w₂ else 0) = 0 := by
        refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun w₂ hw₂ => ?_
        rcases Finset.mem_filter.mp hw₂ with ⟨hw₂_sq, hw₂_M⟩
        refine ite_eq_right fun ⟨q, hq_bad, hw₂_q⟩ => ?_
        obtain ⟨h1, h2, h3, h4⟩ := primaryPrimitiveSet_coords_le hw₂_M
        obtain ⟨_, _, _, huniq⟩ := mem_gridSquare_unique (L := L) hLsq ⟨h1, h2⟩ ⟨h3, h4⟩
        have hpeq := huniq p.1 p.2 hw₂_sq; have hqeq := huniq q.1 q.2 hw₂_q
        have hpq : p = q := Prod.ext (by omega) (by omega)
        rw [hpq] at hp; exact (Finset.mem_filter.mp hp).2 hq_bad
      rw [hgood0, add_zero]
      exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun w₂ hw₂ =>
        (ite_eq_left ⟨p, hp, (Finset.mem_filter.mp hw₂).1⟩).symm
    rw [hrew]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun w₂ hw₂ => hFC_bound w₂ (Finset.mem_filter.mp hw₂).1).trans ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hfeq : ((primaryPrimitiveSet M).filter (fun w₂ => ∃ p ∈ badSqC, w₂ ∈ gridSquare L L_sq p.1 p.2)).filter
        (fun w₂ => detIm w₁ w₂ ≠ 0) =
        (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ ∃ p ∈ badSqC, w₂ ∈ gridSquare L L_sq p.1 p.2) := by
      ext w₂; simp only [Finset.mem_filter]; tauto
    rw [hfeq]
    exact mul_le_mul_of_nonneg_left (regimeC_badSquares_tau_le hM hLsq hLsq_le hz hw₁) (by positivity)
  -- Part B: circle `w₂.norm = M`
  have hPartB :
      |∑ p ∈ goodSqC, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ w₂.norm = (M : ℤ)), F_C w₂| ≤
      4 * (B_sq : ℝ) ^ 2 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : (∑ p ∈ goodSqC, |∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ w₂.norm = (M : ℤ)), F_C w₂|) ≤
        ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
            if w₂.norm = (M : ℤ) then |F_C w₂| else 0 := by
      refine (Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))
      rw [← Finset.sum_filter]
      have heq : ((gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M)).filter
          (fun w₂ => w₂.norm = (M : ℤ)) =
          (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ w₂.norm = (M : ℤ)) := by
        ext w₂; simp only [Finset.mem_filter]; tauto
      rw [heq]
    refine h1.trans ?_
    rw [← sum_primaryPrimitiveSet_eq_sum_gridSquares hLsq (fun w₂ => if w₂.norm = (M : ℤ) then |F_C w₂| else 0),
      ← Finset.sum_filter]
    refine (Finset.sum_le_sum fun w₂ hw₂ => hFC_bound w₂ (Finset.mem_filter.mp hw₂).1).trans ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hfeq : ((primaryPrimitiveSet M).filter (fun w₂ => w₂.norm = (M : ℤ))).filter (fun w₂ => detIm w₁ w₂ ≠ 0) =
        (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ w₂.norm = (M : ℤ)) := by
      ext w₂; simp only [Finset.mem_filter]; tauto
    rw [hfeq]
    exact mul_le_mul_of_nonneg_left (sum_tau_norm_eq_le hM hw₁) (by positivity)
  -- Part C: active interior squares `actSqC`
  let actSqC := goodSqC.filter fun p =>
    ∃ w₀ ∈ gridSquare L L_sq p.1 p.2, (M : ℤ) < w₀.norm ∧ w₀.norm ≤ (2 * M : ℤ)
  have hact_sub : actSqC ⊆ Finset.range N ×ˢ Finset.range N :=
    fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hact_prop : ∀ p ∈ actSqC, ∀ w₂ ∈ gridSquare L L_sq p.1 p.2,
      detIm w₁ w₂ ≠ 0 ∧ (M : ℤ) < w₂.norm ∧ w₂.norm ≤ (2 * M : ℤ) ∧
      (∀ w₃ ∈ gridSquare L L_sq p.1 p.2, normBoxF X z₀ H z w₂ = normBoxF X z₀ H z w₃) ∧
      (∀ w₃ ∈ gridSquare L L_sq p.1 p.2, quadrantSpinSign w₁ w₂ = quadrantSpinSign w₁ w₃) := by
    intro p hp w₂ hw₂
    rcases Finset.mem_filter.mp hp with ⟨hp_good, w₀, hw₀_sq, hw₀_gt, hw₀_le⟩
    have hp_not_bad := (Finset.mem_filter.mp hp_good).2
    have hp_box := (Finset.mem_filter.mp hp_good).1
    have hint : isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2 := by
      by_contra hni; exact hp_not_bad (Finset.mem_filter.mpr ⟨hp_box, Or.inl hni⟩)
    have hnc : ¬ ((∃ u ∈ gridSquare L L_sq p.1 p.2, (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ) ≤ 0) ∧
        (∃ u ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ))) := fun hc =>
      hp_not_bad (Finset.mem_filter.mpr ⟨hp_box, Or.inr (Or.inl hc)⟩)
    have hnc_re : ¬ ((∃ u ∈ gridSquare L L_sq p.1 p.2, (1 : ℝ) * (u.re : ℝ) + (0 : ℝ) * (u.im : ℝ) ≤ 0) ∧
        (∃ u ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (1 : ℝ) * (u.re : ℝ) + (0 : ℝ) * (u.im : ℝ))) := fun hc =>
      hp_not_bad (Finset.mem_filter.mpr ⟨hp_box, Or.inr (Or.inr hc)⟩)
    have hgp := goodSquare_properties hint hnc hw₀_sq hw₀_gt hw₀_le
    obtain ⟨hbox2, hdet2, ⟨hgt2, hle2⟩, _, _⟩ := hgp w₂ hw₂
    refine ⟨hdet2, hgt2, hle2, fun w₃ hw₃ => by unfold normBoxF; rw [hbox2, (hgp w₃ hw₃).1], fun w₃ hw₃ => ?_⟩
    rw [quadrantSpinSign_eq_ite, quadrantSpinSign_eq_ite]
    have hsgn : (0 < w₂.re ↔ 0 < w₃.re) := by
      constructor <;> intro hpos
      · by_contra hle; push Not at hle
        exact hnc_re ⟨⟨w₃, hw₃, by simp only [one_mul, zero_mul, add_zero]; exact_mod_cast hle⟩,
          ⟨w₂, hw₂, by simp only [one_mul, zero_mul, add_zero]; exact_mod_cast hpos.le⟩⟩
      · by_contra hle; push Not at hle
        exact hnc_re ⟨⟨w₂, hw₂, by simp only [one_mul, zero_mul, add_zero]; exact_mod_cast hle⟩,
          ⟨w₃, hw₃, by simp only [one_mul, zero_mul, add_zero]; exact_mod_cast hpos.le⟩⟩
    by_cases h1 : 0 < w₂.re
    · simp [h1, hsgn.mp h1]
    · have h3 : ¬ 0 < w₃.re := fun h => h1 (hsgn.mpr h)
      simp [h1, h3]
  let cSq : ℕ × ℕ → ℝ := fun p =>
    if h : p ∈ actSqC then
      normBoxF X z₀ H z (Classical.choose (Finset.mem_filter.mp h).2) *
        (quadrantSpinSign w₁ (Classical.choose (Finset.mem_filter.mp h).2) : ℝ)
    else 0
  have hcSq_eq : ∀ p ∈ actSqC, ∀ w₂ ∈ gridSquare L L_sq p.1 p.2,
      normBoxF X z₀ H z w₂ * (quadrantSpinSign w₁ w₂ : ℝ) = cSq p := fun p hp w₂ hw₂ => by
    dsimp only [cSq]; rw [dite_eq_left hp]
    have hch := (Classical.choose_spec (Finset.mem_filter.mp hp).2).1
    rw [(hact_prop p hp w₂ hw₂).2.2.2.1 _ hch, (hact_prop p hp w₂ hw₂).2.2.2.2 _ hch]
  have hcSq_abs : ∀ p, |cSq p| ≤ 1 := fun p => by
    dsimp only [cSq]; split_ifs with h
    · rw [abs_mul, abs_of_nonneg (normBoxF_nonneg _ _ _ _ _)]
      have h1 := normBoxF_le_one hX z (Classical.choose (Finset.mem_filter.mp h).2) (z₀ := z₀) (H := H)
      have h2 : |(quadrantSpinSign w₁ (Classical.choose (Finset.mem_filter.mp h).2) : ℝ)| ≤ 1 := by
        unfold quadrantSpinSign; split_ifs <;> norm_num
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    · simp
  set Bset := (oddSqf (R_small - 1)).filter (fun r_b => r_b ∣ w₁.re.natAbs)
  let Aset : ℕ → Finset ℕ := fun r_b =>
    (oddSqf (R_small - 1)).filter (fun r_a => Nat.Coprime r_a w₁.re.natAbs ∧ r_b * r_a ≤ R_small - 1)
  have hPartC :
      |∑ p ∈ goodSqC, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm), F_C w₂| ≤
      8 * ((e_max + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (B_sq : ℝ) ^ 2 * (R_small : ℝ) ^ 2 *
        (8 * (L : ℝ) * (q_im_max : ℝ) * ((Nat.sqrt (2 * L) + 1 : ℕ) : ℝ) +
         8 * (N : ℝ) * (q_im_max : ℝ) * ((R_small : ℝ) ^ 2) * (L : ℝ) *
           Real.sqrt (2 * (L : ℝ) * (R_small : ℝ)) *
           (Real.log (2 * (L : ℝ) * (R_small : ℝ)) + 1) ^ 3) := by
    have hgood_eq_act :
        (∑ p ∈ goodSqC, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm), F_C w₂) =
        ∑ p ∈ actSqC, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M), F_C w₂ := by
      have h1 : (∑ p ∈ actSqC, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm), F_C w₂) =
          ∑ p ∈ goodSqC, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm), F_C w₂ := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
        have hemp : (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm) = ∅ := by
          ext w₂; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hw₂_sq, hw₂_M, hw₂_gt⟩
          exact hnot (Finset.mem_filter.mpr ⟨hp, w₂, hw₂_sq, hw₂_gt, (mem_primaryPrimitiveSet_iff.mp hw₂_M).2.1⟩)
        rw [hemp, Finset.sum_empty]
      rw [← h1]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w₂; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, (hact_prop p hp w₂ h1).2.1⟩⟩
    rw [hgood_eq_act]
    -- Per-square expansion dropping `w₂ ∈ primaryPrimitiveSet M` via `gSpin_eq_zero_of_not_primitive`!
    have hper_sq : ∀ p ∈ actSqC,
        (∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M), F_C w₂) =
        ∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
          ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
            ∑ r_b ∈ Bset, ∑ r_a ∈ Aset r_b,
              ((gSpin w₁ : ℝ) * (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ)) *
                (cSq p * ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                  if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                     (r_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                     ((Nat.lcm g (s ^ 2 * k ^ 2 * r_a * r_b) : ℕ) : ℤ) ∣ detIm w₁ w₂ then
                    (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ)
                  else 0) := by
      intro p hp
      -- First expand each `w₂ ∈ gridSquare L L_sq p.1 p.2`
      rw [Finset.sum_filter]
      have hpt_w2 : ∀ w₂ ∈ gridSquare L L_sq p.1 p.2,
          (if w₂ ∈ primaryPrimitiveSet M then F_C w₂ else 0) =
          ∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
            ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
              ∑ r_b ∈ Bset, ∑ r_a ∈ Aset r_b,
                ((gSpin w₁ : ℝ) * (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ)) *
                  (cSq p * if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                     (r_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                     ((Nat.lcm g (s ^ 2 * k ^ 2 * r_a * r_b) : ℕ) : ℤ) ∣ detIm w₁ w₂ then
                    (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0) := by
        intro w₂ hw₂
        obtain ⟨hdet, hgtM, hle2M, _, _⟩ := hact_prop p hp w₂ hw₂
        by_cases hprim2 : IsPrimitive w₂
        · by_cases hc8_ok : (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4
          · have hpri2 := isPrimary_of_zmod8_im4 hpri₁ hc8_ok.1 hc8_ok.2
            have hw₂_M : w₂ ∈ primaryPrimitiveSet M := mem_primaryPrimitiveSet_iff.mpr ⟨hgtM.le, hle2M, hpri2, hprim2⟩
            rw [ite_eq_left hw₂_M]
            set q := (detIm w₁ w₂).natAbs; set q_odd := q / 2 ^ (q.factorization 2)
            have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
            have hqo_odd : Odd q_odd := Nat.odd_iff.mpr (by have := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q ≠ 0); omega)
            have h2_iff : 2 ^ (q.factorization 2) ≤ E_2 ↔ q.factorization 2 ∈ Finset.range (e_max + 1) := by
              rw [Finset.mem_range]
              exact ⟨fun hle => by have := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hle; omega,
                fun hlt => (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mp (by omega)⟩
            have hc8 : dispC8 w₁ w₂ = 4 := by
              unfold dispC8; rw [c8_count_primary hpri₁ hpri2, ite_eq_left hc8_ok]
            have hg_rew : (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) =
                ∑ g ∈ oddSqf G₀, if (g : ℤ) ∣ detIm w₁ w₂ then (1 : ℝ) / (Nat.totient g : ℝ) else 0 := by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext g; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
              constructor
              · rintro ⟨⟨hdvd, _⟩, hsqf, hle⟩
                have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hdvd (Nat.ordCompl_pos 2 (by omega))
                have hg_odd : Odd g := hqo_odd.of_dvd_nat hdvd
                exact ⟨⟨⟨hg1, hle⟩, hg_odd, hsqf⟩, Int.natCast_dvd.mpr ((odd_dvd_oddPart_iff hg_odd hq1).mp hdvd)⟩
              · rintro ⟨⟨⟨_, hle⟩, hg_odd, hsqf⟩, hdivZ⟩
                exact ⟨⟨(odd_dvd_oddPart_iff hg_odd hq1).mpr (Int.natCast_dvd.mp hdivZ), (Nat.ordCompl_pos 2 (by omega)).ne'⟩, hsqf, hle⟩
            dsimp only [F_C]
            by_cases he_ok : 2 ^ (q.factorization 2) ≤ E_2
            · rw [ite_eq_left ⟨hdet, he_ok⟩, hc8, hg_rew]
              have hcsq_w := hcSq_eq p hp w₂ hw₂
              symm
              rw [Finset.sum_eq_single (q.factorization 2)
                (fun e _ hne => Finset.sum_eq_zero fun g _ => by
                  rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => by
                    rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun r_b _ => Finset.sum_eq_zero fun r_a _ => by
                      rw [ite_eq_right (fun h => hne h.2.2.2.1.symm)]; ring)
                (fun hnot => absurd (h2_iff.mp he_ok) hnot)]
              have hrhs_pull :
                  normBoxF X z₀ H z w₂ * 4 *
                    (∑ g ∈ oddSqf G₀, if (g : ℤ) ∣ detIm w₁ w₂ then (1 : ℝ) / (Nat.totient g : ℝ) else 0) *
                    ((quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
                      ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
                        ∑ r_sf ∈ oddSqf (R_small - 1),
                          if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0) =
                  ∑ g ∈ oddSqf G₀,
                    (if (g : ℤ) ∣ detIm w₁ w₂ then (4 / (Nat.totient g : ℝ)) else 0) *
                      (cSq p * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
                        ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
                          ∑ r_sf ∈ oddSqf (R_small - 1),
                            if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0) := by
                rw [← Finset.sum_mul]
                have hfac_g : (∑ g ∈ oddSqf G₀, if (g : ℤ) ∣ detIm w₁ w₂ then (4 : ℝ) / (Nat.totient g : ℝ) else 0) =
                    4 * ∑ g ∈ oddSqf G₀, if (g : ℤ) ∣ detIm w₁ w₂ then (1 : ℝ) / (Nat.totient g : ℝ) else 0 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
                rw [hfac_g, ← hcsq_w]; ring
              rw [hrhs_pull]
              refine Finset.sum_congr rfl fun g _ => ?_
              by_cases hg_ok : (g : ℤ) ∣ detIm w₁ w₂
              · rw [ite_eq_left hg_ok]; congr 1
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
                have hs_odd : Odd s := (Finset.mem_filter.mp hs).2
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k hk => ?_
                unfold oddSqf at hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk
                have hk1 : 1 ≤ k := hk.1.1
                have hk_odd : Odd k := hk.2.1
                have hrsf := regimeC_rsf_pair_sum (R_small := R_small) hs1 hk1 hs_odd hk_odd hw₁ hw₂_M hdet
                dsimp only at hrsf
                rw [hrsf]
                have hpull : (cSq p * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ)) *
                    ((ArithmeticFunction.moebius k : ℝ) * ∑ r_b ∈ Bset, ∑ r_a ∈ Aset r_b,
                      if (r_b : ℤ) ∣ w₂.re ∧ ((s ^ 2 * k ^ 2 * r_a * r_b : ℕ) : ℤ) ∣ detIm w₁ w₂ then
                        (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ) *
                          ((jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ)) else 0) =
                    (ArithmeticFunction.moebius k : ℝ) * ∑ r_b ∈ Bset, ∑ r_a ∈ Aset r_b,
                      ((gSpin w₁ : ℝ) * (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ)) *
                        (cSq p * if (r_b : ℤ) ∣ w₂.re ∧ ((s ^ 2 * k ^ 2 * r_a * r_b : ℕ) : ℤ) ∣ detIm w₁ w₂ then
                          (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0) := by
                  rw [← mul_assoc, mul_comm (cSq p * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ)), mul_assoc]
                  congr 1; simp_rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r_b _ => Finset.sum_congr rfl fun r_a _ => by split_ifs <;> ring
                rw [hpull]; congr 1
                refine Finset.sum_congr rfl fun r_b _ => Finset.sum_congr rfl fun r_a _ => ?_
                congr 2
                have hlcm_iff : ((Nat.lcm g (s ^ 2 * k ^ 2 * r_a * r_b) : ℕ) : ℤ) ∣ detIm w₁ w₂ ↔
                    ((s ^ 2 * k ^ 2 * r_a * r_b : ℕ) : ℤ) ∣ detIm w₁ w₂ := by
                  rw [Int.natCast_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]
                  exact ⟨fun h => h.2, fun h => ⟨Int.natCast_dvd.mp hg_ok, h⟩⟩
                by_cases hcond : (r_b : ℤ) ∣ w₂.re ∧ ((s ^ 2 * k ^ 2 * r_a * r_b : ℕ) : ℤ) ∣ detIm w₁ w₂
                · rw [ite_eq_left hcond, ite_eq_left ⟨hc8_ok.1, hc8_ok.2, hcond.1, rfl, hlcm_iff.mpr hcond.2⟩]
                · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond ⟨h.2.2.1, hlcm_iff.mp h.2.2.2.2⟩)]
              · rw [ite_eq_right hg_ok, zero_mul, mul_eq_zero]; right
                exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => by
                  rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun r_b _ => Finset.sum_eq_zero fun r_a _ => by
                    have hnot : ¬ ((Nat.lcm g (s ^ 2 * k ^ 2 * r_a * r_b) : ℕ) : ℤ) ∣ detIm w₁ w₂ := fun hd =>
                      hg_ok (Int.natCast_dvd.mpr (dvd_trans (Nat.dvd_lcm_left _ _) (Int.natCast_dvd.mp hd)))
                    rw [ite_eq_right (fun h => hnot h.2.2.2.2)]; ring
            · rw [ite_eq_right (fun h => he_ok h.2)]; symm
              exact Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun g _ => by
                have hne_e : q.factorization 2 ≠ e := fun heq => he_ok (h2_iff.mpr (heq ▸ he))
                rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => by
                  rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun r_b _ => Finset.sum_eq_zero fun r_a _ => by
                    rw [ite_eq_right (fun h => hne_e h.2.2.2.1)]; ring
          · have hzeroL : (if w₂ ∈ primaryPrimitiveSet M then F_C w₂ else 0) = 0 := by
              split_ifs with hw₂_M
              · dsimp only [F_C]; split_ifs
                · have hc0 : dispC8 w₁ w₂ = 0 := by
                    unfold dispC8; rw [c8_count_primary hpri₁ (mem_primaryPrimitiveSet_iff.mp hw₂_M).2.2.1, ite_eq_right hc8_ok]
                  rw [hc0]; ring
                · rfl
              · rfl
            rw [hzeroL]; symm
            exact Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun g _ => by
              rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => by
                rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun r_b _ => Finset.sum_eq_zero fun r_a _ => by
                  rw [ite_eq_right (fun h => hc8_ok ⟨h.1, h.2.1⟩)]; ring
        · have hnotM : w₂ ∉ primaryPrimitiveSet M := fun h => hprim2 (mem_primaryPrimitiveSet_iff.mp h).2.2.2
          rw [ite_eq_right hnotM]; symm
          exact Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun g _ => by
            rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => by
              rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun r_b _ => Finset.sum_eq_zero fun r_a _ => by
                by_cases hcond : (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                    (r_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                    ((Nat.lcm g (s ^ 2 * k ^ 2 * r_a * r_b) : ℕ) : ℤ) ∣ detIm w₁ w₂
                · have hpri2 := isPrimary_of_zmod8_im4 hpri₁ hcond.1 hcond.2.1
                  have hodd2 : Odd w₂.re.natAbs := by rcases hpri2 with ⟨h1, _, _⟩; rw [Nat.odd_iff]; omega
                  have hgs0 := gSpin_eq_zero_of_not_primitive hodd2 hprim2
                  rw [ite_eq_left hcond, hgs0]; simp
                · rw [ite_eq_right hcond]; ring
      rw [Finset.sum_congr rfl hpt_w2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun r_b _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r_a _ => ?_; rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hper_sq]
    -- Commute `∑ p ∈ actSqC` all the way inside!
    have hcomm_p :
        (∑ p ∈ actSqC, ∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
          ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
            ∑ r_b ∈ Bset, ∑ r_a ∈ Aset r_b,
              ((gSpin w₁ : ℝ) * (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ)) *
                (cSq p * ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                  if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                     (r_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                     ((Nat.lcm g (s ^ 2 * k ^ 2 * r_a * r_b) : ℕ) : ℤ) ∣ detIm w₁ w₂ then
                    (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0)) =
        ∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
          ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
            ∑ r_b ∈ Bset, ∑ r_a ∈ Aset r_b,
              ((gSpin w₁ : ℝ) * (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ)) *
                ∑ p ∈ actSqC, cSq p * ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                  if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                     (r_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                     ((Nat.lcm g (s ^ 2 * k ^ 2 * r_a * r_b) : ℕ) : ℤ) ∣ detIm w₁ w₂ then
                    (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun r_b _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r_a _ => ?_; rw [← Finset.mul_sum]
    rw [hcomm_p]
    -- Now apply triangle inequality and `regimeC_allSquares_sum_le`!
    set C_bd : ℝ := 8 * (L : ℝ) * (q_im_max : ℝ) * ((Nat.sqrt (2 * L) + 1 : ℕ) : ℝ) +
      8 * (N : ℝ) * (q_im_max : ℝ) * ((R_small : ℝ) ^ 2) * (L : ℝ) *
        Real.sqrt (2 * (L : ℝ) * (R_small : ℝ)) * (Real.log (2 * (L : ℝ) * (R_small : ℝ)) + 1) ^ 3
    have hL1 : 1 ≤ L := Nat.le_sqrt.mpr (by omega)
    have hlogLR_nn : 0 ≤ Real.log (2 * (L : ℝ) * (R_small : ℝ)) + 1 := by
      have : (1 : ℝ) ≤ 2 * (L : ℝ) * (R_small : ℝ) := by
        have h1 : 1 ≤ 2 * L * R_small := by nlinarith
        exact_mod_cast h1
      linarith [Real.log_nonneg this]
    have hCbd_nn : 0 ≤ C_bd := by dsimp only [C_bd]; positivity
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_e : ∀ e ∈ Finset.range (e_max + 1),
        |∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
          ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
            ∑ r_b ∈ Bset, ∑ r_a ∈ Aset r_b,
              ((gSpin w₁ : ℝ) * (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ)) *
                ∑ p ∈ actSqC, cSq p * ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                  if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                     (r_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                     ((Nat.lcm g (s ^ 2 * k ^ 2 * r_a * r_b) : ℕ) : ℤ) ∣ detIm w₁ w₂ then
                    (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0| ≤
        8 * (Real.log (G₀ : ℝ) + 1) ^ 2 * (B_sq : ℝ) ^ 2 * (R_small : ℝ) ^ 2 * C_bd := by
      intro e he
      have he_le : e ≤ e_max := by have := Finset.mem_range.mp he; omega
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper_g : ∀ g ∈ oddSqf G₀,
          |(4 / (Nat.totient g : ℝ)) *
            ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
              ∑ r_b ∈ Bset, ∑ r_a ∈ Aset r_b,
                ((gSpin w₁ : ℝ) * (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ)) *
                  ∑ p ∈ actSqC, cSq p * ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                    if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                       (r_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                       ((Nat.lcm g (s ^ 2 * k ^ 2 * r_a * r_b) : ℕ) : ℤ) ∣ detIm w₁ w₂ then
                      (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0| ≤
          (4 / (Nat.totient g : ℝ)) * (2 * (B_sq : ℝ) ^ 2 * (R_small : ℝ) ^ 2 * C_bd) := by
        intro g hg
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (Nat.totient g : ℝ))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        unfold oddSqf at hg; simp only [Finset.mem_filter, Finset.mem_Icc] at hg
        rcases hg with ⟨⟨hg1, hg_le⟩, _, _⟩
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hper_s : ∀ s ∈ oddIcc B_sq,
            |∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
              ∑ r_b ∈ Bset, ∑ r_a ∈ Aset r_b,
                ((gSpin w₁ : ℝ) * (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ)) *
                  ∑ p ∈ actSqC, cSq p * ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                    if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                       (r_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                       ((Nat.lcm g (s ^ 2 * k ^ 2 * r_a * r_b) : ℕ) : ℤ) ∣ detIm w₁ w₂ then
                      (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0| ≤
            (B_sq : ℝ) * (2 * (R_small : ℝ) ^ 2 * C_bd) := by
          intro s hs
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1 with ⟨hs1, hs_le⟩
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hper_k : ∀ k ∈ oddSqf B_sq,
              |(ArithmeticFunction.moebius k : ℝ) *
                ∑ r_b ∈ Bset, ∑ r_a ∈ Aset r_b,
                  ((gSpin w₁ : ℝ) * (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ)) *
                    ∑ p ∈ actSqC, cSq p * ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                      if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                         (r_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                         ((Nat.lcm g (s ^ 2 * k ^ 2 * r_a * r_b) : ℕ) : ℤ) ∣ detIm w₁ w₂ then
                        (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0| ≤
              2 * (R_small : ℝ) ^ 2 * C_bd := by
            intro k hk
            unfold oddSqf at hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk
            rcases hk with ⟨⟨hk1, hk_le⟩, _, _⟩
            rw [abs_mul]
            have hm1 := abs_moebius_le_one_2g k
            refine (mul_le_mul hm1 ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
            have hper_rb : ∀ r_b ∈ Bset,
                |∑ r_a ∈ Aset r_b,
                  ((gSpin w₁ : ℝ) * (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ)) *
                    ∑ p ∈ actSqC, cSq p * ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                      if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                         (r_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                         ((Nat.lcm g (s ^ 2 * k ^ 2 * r_a * r_b) : ℕ) : ℤ) ∣ detIm w₁ w₂ then
                        (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0| ≤
                (R_small : ℝ) * (2 * C_bd) := by
              intro r_b hrb
              have hrb_sq := (Finset.mem_filter.mp hrb).1
              unfold oddSqf at hrb_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hrb_sq
              rcases hrb_sq with ⟨⟨hrb1, hrb_le⟩, hrb_odd, _⟩
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              have hper_ra : ∀ r_a ∈ Aset r_b,
                  |((gSpin w₁ : ℝ) * (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ)) *
                    ∑ p ∈ actSqC, cSq p * ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                      if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                         (r_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                         ((Nat.lcm g (s ^ 2 * k ^ 2 * r_a * r_b) : ℕ) : ℤ) ∣ detIm w₁ w₂ then
                        (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0| ≤
                  2 * C_bd := by
                intro r_a hra
                have hra_sq := (Finset.mem_filter.mp hra).1
                unfold oddSqf at hra_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hra_sq
                rcases hra_sq with ⟨⟨hra1, hra_le⟩, _, _⟩
                have hba_le : r_b * r_a ≤ R_small - 1 := (Finset.mem_filter.mp hra).2.2
                rw [abs_mul]
                have hj1 : |(gSpin w₁ : ℝ) * (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_a : ℝ)| ≤ 1 := by
                  rw [abs_mul, abs_mul]
                  have ha := abs_gSpin_le_one w₁
                  have hb := abs_jacobiSym_le_one_2g w₁.im r_b
                  have hc := abs_jacobiSym_le_one_2g w₁.re r_a
                  calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (by norm_num)) hc (abs_nonneg _) (by norm_num)
                    _ = 1 := by ring
                refine (mul_le_mul hj1 ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
                set m_det := Nat.lcm g (s ^ 2 * k ^ 2 * r_a * r_b)
                have hm_pos : 1 ≤ m_det := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by positivity))
                have hsplit_e : ∀ p ∈ actSqC,
                    |cSq p * ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                      if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                         (r_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                         (m_det : ℤ) ∣ detIm w₁ w₂ then
                        (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0| ≤
                    |∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                      if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                         (r_b : ℤ) ∣ w₂.re ∧ ((2 ^ e : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
                         (m_det : ℤ) ∣ detIm w₁ w₂ then
                        (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0| +
                    |∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                      if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                         (r_b : ℤ) ∣ w₂.re ∧ ((2 ^ (e + 1) : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
                         (m_det : ℤ) ∣ detIm w₁ w₂ then
                        (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0| := by
                  intro p hp
                  rw [abs_mul]
                  refine (mul_le_mul (hcSq_abs p) (le_refl _) (abs_nonneg _) (by norm_num)).trans ?_
                  rw [one_mul]
                  have hsub_eq :
                      (∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                        if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                           (r_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                           (m_det : ℤ) ∣ detIm w₁ w₂ then
                          (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0) =
                      (∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                        if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                           (r_b : ℤ) ∣ w₂.re ∧ ((2 ^ e : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
                           (m_det : ℤ) ∣ detIm w₁ w₂ then
                          (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0) -
                      (∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                        if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                           (r_b : ℤ) ∣ w₂.re ∧ ((2 ^ (e + 1) : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
                           (m_det : ℤ) ∣ detIm w₁ w₂ then
                          (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0) := by
                    rw [← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun w₂ hw₂ => ?_
                    have hq1 : 1 ≤ (detIm w₁ w₂).natAbs :=
                      Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hact_prop p hp w₂ hw₂).1)
                    by_cases hbase : (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                        (r_b : ℤ) ∣ w₂.re ∧ (m_det : ℤ) ∣ detIm w₁ w₂
                    · have hfac := ite_factorization_two_eq_sub (e := e) hq1
                        ((gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ))
                      have hd1 : ((2 ^ e : ℕ) : ℤ) ∣ detIm w₁ w₂ ↔ 2 ^ e ∣ (detIm w₁ w₂).natAbs := Int.natCast_dvd
                      have hd2 : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ detIm w₁ w₂ ↔ 2 ^ (e + 1) ∣ (detIm w₁ w₂).natAbs := Int.natCast_dvd
                      simp only [hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, true_and, and_true, hd1, hd2]
                      exact hfac
                    · have h1 : ¬ ((w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                          (r_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧ (m_det : ℤ) ∣ detIm w₁ w₂) :=
                        fun h => hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
                      have h2 : ¬ ((w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                          (r_b : ℤ) ∣ w₂.re ∧ ((2 ^ e : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (m_det : ℤ) ∣ detIm w₁ w₂) :=
                        fun h => hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
                      have h3 : ¬ ((w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                          (r_b : ℤ) ∣ w₂.re ∧ ((2 ^ (e + 1) : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (m_det : ℤ) ∣ detIm w₁ w₂) :=
                        fun h => hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
                      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, sub_zero]
                  rw [hsub_eq]; exact abs_sub _ _
                refine (Finset.sum_le_sum hsplit_e).trans ?_
                rw [Finset.sum_add_distrib]
                have hbd_e' : ∀ e' : ℕ, e' ≤ e_max + 1 →
                    (∑ p ∈ actSqC,
                      |∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                        if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                           (r_b : ℤ) ∣ w₂.re ∧ ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
                           (m_det : ℤ) ∣ detIm w₁ w₂ then
                          (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ) else 0|) ≤ C_bd := by
                  intro e' he'
                  have hrc := regimeC_allSquares_sum_le hM hLsq hLsq_le hm_pos hrb1 hrb_odd hw₁_odd actSqC hact_sub
                    (e' := e') (r_a := r_a)
                  dsimp only at hrc
                  refine hrc.trans ?_
                  have hqim_le : ((2 ^ (e' + 2) * m_det * r_b : ℕ) : ℝ) ≤ (q_im_max : ℝ) := by
                    have hnat : 2 ^ (e' + 2) * m_det * r_b ≤ q_im_max := by
                      have h1 : 2 ^ (e' + 2) ≤ 2 ^ (e_max + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
                      have h2 : m_det ≤ g * (s ^ 2 * k ^ 2 * r_a * r_b) :=
                        Nat.lcm_le_mul (by omega : 0 < g) (by positivity)
                      have h3 : g * (s ^ 2 * k ^ 2 * r_a * r_b) * r_b ≤ G₀ * B_sq ^ 4 * R_small ^ 2 := by
                        have hsk : s ^ 2 * k ^ 2 ≤ B_sq ^ 4 := by
                          calc s ^ 2 * k ^ 2 ≤ B_sq ^ 2 * B_sq ^ 2 :=
                                Nat.mul_le_mul (Nat.pow_le_pow_left hs_le 2) (Nat.pow_le_pow_left hk_le 2)
                            _ = B_sq ^ 4 := by ring
                        have hrab : r_a * r_b * r_b ≤ R_small ^ 2 := by
                          calc r_a * r_b * r_b = (r_b * r_a) * r_b := by ring
                            _ ≤ R_small * R_small := Nat.mul_le_mul (by omega) (by omega)
                            _ = R_small ^ 2 := by ring
                        calc g * (s ^ 2 * k ^ 2 * r_a * r_b) * r_b
                            = g * (s ^ 2 * k ^ 2) * (r_a * r_b * r_b) := by ring
                          _ ≤ G₀ * B_sq ^ 4 * R_small ^ 2 :=
                              Nat.mul_le_mul (Nat.mul_le_mul hg_le hsk) hrab
                      calc 2 ^ (e' + 2) * m_det * r_b
                          = 2 ^ (e' + 2) * (m_det * r_b) := by ring
                        _ ≤ 2 ^ (e_max + 3) * (G₀ * B_sq ^ 4 * R_small ^ 2) :=
                            Nat.mul_le_mul h1 ((Nat.mul_le_mul_right r_b h2).trans h3)
                        _ = q_im_max := by ring
                    exact_mod_cast hnat
                  have hrb_leR : (r_b : ℝ) ≤ (R_small : ℝ) := by exact_mod_cast (by omega : r_b ≤ R_small)
                  have h2LR_pos : (0 : ℝ) < 2 * (L : ℝ) * (r_b : ℝ) := by positivity
                  have hlog_le : Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1 ≤
                      Real.log (2 * (L : ℝ) * (R_small : ℝ)) + 1 := by
                    have hle : 2 * (L : ℝ) * (r_b : ℝ) ≤ 2 * (L : ℝ) * (R_small : ℝ) := by gcongr
                    linarith [Real.log_le_log h2LR_pos hle]
                  have hlog_rb_nn : 0 ≤ Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1 := by
                    have : (1 : ℝ) ≤ 2 * (L : ℝ) * (r_b : ℝ) := by
                      have : 1 ≤ 2 * L * r_b := by nlinarith
                      exact_mod_cast this
                    linarith [Real.log_nonneg this]
                  dsimp only [C_bd]
                  gcongr
                have h1 := hbd_e' e (by omega)
                have h2 := hbd_e' (e + 1) (by omega)
                linarith
              refine (Finset.sum_le_sum hper_ra).trans ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcardA : ((Aset r_b).card : ℝ) ≤ (R_small : ℝ) := by
                have hsub : Aset r_b ⊆ Finset.Icc 1 (R_small - 1) := fun x hx =>
                  oddSqf_subset_Icc_2g (R_small - 1) (Finset.mem_filter.mp hx).1
                exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
              exact mul_le_mul_of_nonneg_right hcardA (by positivity)
            refine (Finset.sum_le_sum hper_rb).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcardB : (Bset.card : ℝ) ≤ (R_small : ℝ) := by
              have hsub : Bset ⊆ Finset.Icc 1 (R_small - 1) := fun x hx =>
                oddSqf_subset_Icc_2g (R_small - 1) (Finset.mem_filter.mp hx).1
              exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
            calc (Bset.card : ℝ) * ((R_small : ℝ) * (2 * C_bd))
                ≤ (R_small : ℝ) * ((R_small : ℝ) * (2 * C_bd)) := mul_le_mul_of_nonneg_right hcardB (by positivity)
              _ = 2 * (R_small : ℝ) ^ 2 * C_bd := by ring
          refine (Finset.sum_le_sum hper_k).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcardK : ((oddSqf B_sq).card : ℝ) ≤ (B_sq : ℝ) := by
            exact_mod_cast (Finset.card_le_card (oddSqf_subset_Icc_2g B_sq)).trans (by rw [Nat.card_Icc]; omega)
          exact mul_le_mul_of_nonneg_right hcardK (by positivity)
        refine (Finset.sum_le_sum hper_s).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcardS : ((oddIcc B_sq).card : ℝ) ≤ (B_sq : ℝ) := by
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
        calc ((oddIcc B_sq).card : ℝ) * ((B_sq : ℝ) * (2 * (R_small : ℝ) ^ 2 * C_bd))
            ≤ (B_sq : ℝ) * ((B_sq : ℝ) * (2 * (R_small : ℝ) ^ 2 * C_bd)) :=
              mul_le_mul_of_nonneg_right hcardS (by positivity)
          _ = 2 * (B_sq : ℝ) ^ 2 * (R_small : ℝ) ^ 2 * C_bd := by ring
      refine (Finset.sum_le_sum hper_g).trans ?_
      rw [← Finset.sum_mul]
      calc (∑ g ∈ oddSqf G₀, (4 : ℝ) / (Nat.totient g : ℝ)) * (2 * (B_sq : ℝ) ^ 2 * (R_small : ℝ) ^ 2 * C_bd)
          ≤ (4 * (Real.log (G₀ : ℝ) + 1) ^ 2) * (2 * (B_sq : ℝ) ^ 2 * (R_small : ℝ) ^ 2 * C_bd) :=
            mul_le_mul_of_nonneg_right (sum_oddSqf_four_div_totient_le hG₀) (by positivity)
        _ = 8 * (Real.log (G₀ : ℝ) + 1) ^ 2 * (B_sq : ℝ) ^ 2 * (R_small : ℝ) ^ 2 * C_bd := by ring
    refine (Finset.sum_le_sum hper_e).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c => by
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  have hAB : 4 * (B_sq : ℝ) ^ 2 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (12 * Real.sqrt ((6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
          (Real.log (2 * (M : ℝ)) + 1) ^ 2) +
      4 * (B_sq : ℝ) ^ 2 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) =
      4 * (B_sq : ℝ) ^ 2 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (12 * Real.sqrt ((6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
          (Real.log (2 * (M : ℝ)) + 1) ^ 2 +
         18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) := by ring
  exact (htri3 _ _ _).trans (by linarith [hPartA, hPartB, hPartC, hAB])

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
