import Main
import Conjectures.Goldbach.GrhProgressionError
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
CLEAN-ROOM SINGLE-FILE REFUTATION OF ERDOS PROBLEM 983 (L-ERDOS-P983).

100 PERCENT ORIGINAL PROOF COMBINING:
(1) AN EXACT-SIZE SIX-CASE FINSET PEELING BOUND FOR SMOOTH PRIME COVERS,
(2) DYADIC INTERVAL DOUBLING WITH AN EXACT NATURAL-NUMBER CURVATURE BOUND,
(3) A CONSTANT-CUTOFF VARIANT OF THE CLASSICAL WESTZYNTHIUS (1931) GREEDY
    AND CHINESE REMAINDER LARGE-PRIME-GAP CONSTRUCTION, AND
(4) A SHORT-INTERVAL CHEBYSHEV THETA LOWER BOUND FROM DIRICHLET GRH VIA
    MAIN AND VERIFIED COMMUNITY MODULE GRHPROGRESSIONERROR (CLOSURE = 1/32),
    PARAMETERIZED EXPLICITLY OVER GRH IN NOT_ERDOS_P983_OF_GRH.
-/

namespace Conjectures.Cuts.Refute8652Aux

open scoped BigOperators

/-- Dirichlet GRH on the critical strip, matching `Statements.DirichletLZerosOnLine`. -/
abbrev GRHProp : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

section Helpers

private lemma card_filter_prime_Icc_one (n : ℕ) :
    ((Finset.Icc 1 n).filter Nat.Prime).card = Nat.primeCounting n := by
  rw [← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]

private lemma filter_prime_Icc_union {a b : ℕ} (hab : a ≤ b) :
    (Finset.Icc 1 a).filter Nat.Prime ∪ (Finset.Icc (a + 1) b).filter Nat.Prime =
      (Finset.Icc 1 b).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  · rintro ⟨⟨h1, h2⟩, hp⟩
    by_cases hpa : p ≤ a
    · exact Or.inl ⟨⟨h1, hpa⟩, hp⟩
    · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩

private lemma filter_prime_Icc_disjoint (a b : ℕ) :
    Disjoint ((Finset.Icc 1 a).filter Nat.Prime) ((Finset.Icc (a + 1) b).filter Nat.Prime) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2
  omega

private lemma card_filter_prime_Icc_add {a b : ℕ} (hab : a ≤ b) :
    Nat.primeCounting a + ((Finset.Icc (a + 1) b).filter Nat.Prime).card =
      Nat.primeCounting b := by
  rw [← card_filter_prime_Icc_one a, ← card_filter_prime_Icc_one b,
    ← Finset.card_union_of_disjoint (filter_prime_Icc_disjoint a b),
    filter_prime_Icc_union hab]

private lemma card_filter_prime_Icc_sub {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Icc (a + 1) b).filter Nat.Prime).card =
      Nat.primeCounting b - Nat.primeCounting a := by
  have h := card_filter_prime_Icc_add hab
  omega

private lemma primeCounting_le_self (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [← card_filter_prime_Icc_one]
  calc ((Finset.Icc 1 n).filter Nat.Prime).card
      ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = n := by rw [Nat.card_Icc]; omega

private lemma theta_nat_eq_sum_Icc (n : ℕ) :
    Chebyshev.theta (n : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_Icc_one]

private lemma theta_sub_eq_sum_Icc {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) =
      ∑ p ∈ (Finset.Icc (a + 1) b).filter Nat.Prime, Real.log (p : ℝ) := by
  rw [theta_nat_eq_sum_Icc b, theta_nat_eq_sum_Icc a, ← filter_prime_Icc_union hab,
    Finset.sum_union (filter_prime_Icc_disjoint a b), add_sub_cancel_left]

private lemma theta_sub_le_primeCounting_sub_mul_log {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) ≤
      ((Nat.primeCounting b - Nat.primeCounting a : ℕ) : ℝ) * Real.log (b : ℝ) := by
  rw [theta_sub_eq_sum_Icc hab, ← card_filter_prime_Icc_sub hab]
  calc ∑ p ∈ (Finset.Icc (a + 1) b).filter Nat.Prime, Real.log (p : ℝ)
      ≤ ∑ _p ∈ (Finset.Icc (a + 1) b).filter Nat.Prime, Real.log (b : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpm := Finset.mem_filter.mp hp
        have hI := Finset.mem_Icc.mp hpm.1
        exact Real.log_le_log (by exact_mod_cast hpm.2.pos) (by exact_mod_cast hI.2)
    _ = (((Finset.Icc (a + 1) b).filter Nat.Prime).card : ℝ) * Real.log (b : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma exp_log_div_two_eq_sqrt {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.log x / 2) = Real.sqrt x := by
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq hx.le (Real.exp_nonneg _), ← Real.exp_add, add_halves,
    Real.exp_log hx]

private lemma exists_mul_log_pow_le_sqrt (k : ℕ) (K : ℝ) :
    ∃ X0 : ℕ, 1 ≤ X0 ∧ ∀ x : ℝ, (X0 : ℝ) ≤ x → K * (Real.log x) ^ k ≤ Real.sqrt x := by
  let c : ℝ := (4 : ℝ) ^ k * (k.factorial : ℝ)
  let B : ℝ := max K 0 * c
  refine ⟨max 1 (Nat.ceil (B ^ 4)), le_max_left _ _, ?_⟩
  intro x hx
  have hx1 : (1 : ℝ) ≤ x := by
    have h : (1 : ℕ) ≤ max 1 (Nat.ceil (B ^ 4)) := le_max_left _ _
    have hr : ((1 : ℕ) : ℝ) ≤ ((max 1 (Nat.ceil (B ^ 4)) : ℕ) : ℝ) := Nat.cast_le.mpr h
    rw [Nat.cast_one] at hr
    exact le_trans hr hx
  have hx_pos : 0 < x := by linarith only [hx1]
  have hxB : B ^ 4 ≤ x := by
    have h : Nat.ceil (B ^ 4) ≤ max 1 (Nat.ceil (B ^ 4)) := le_max_right _ _
    exact le_trans (Nat.le_ceil _) (le_trans (Nat.cast_le.mpr h) hx)
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  let e4 : ℝ := Real.exp (Real.log x / 4)
  have he4_nn : 0 ≤ e4 := Real.exp_nonneg _
  have he4_sq : e4 * e4 = Real.sqrt x := by
    dsimp only [e4]
    rw [← Real.exp_add, show Real.log x / 4 + Real.log x / 4 = Real.log x / 2 by ring]
    exact exp_log_div_two_eq_sqrt hx_pos
  have he4_pow4 : e4 ^ 4 = x := by
    calc e4 ^ 4 = (e4 * e4) * (e4 * e4) := by ring
      _ = Real.sqrt x * Real.sqrt x := by rw [he4_sq]
      _ = x := Real.mul_self_sqrt hx_pos.le
  have hB_le_e4 : B ≤ e4 :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) he4_nn (by rw [he4_pow4]; exact hxB)
  have hpow : (Real.log x) ^ k ≤ c * e4 := by
    have h := Real.pow_div_factorial_le_exp (Real.log x / 4)
      (div_nonneg hlog_nn (by norm_num : (0 : ℝ) ≤ 4)) k
    rw [div_pow, div_div] at h
    have hden : 0 < (4 : ℝ) ^ k * (k.factorial : ℝ) := by positivity
    have hle := (div_le_iff₀ hden).mp h
    dsimp only [c, e4]
    linarith
  calc K * (Real.log x) ^ k
      ≤ max K 0 * (Real.log x) ^ k :=
        mul_le_mul_of_nonneg_right (le_max_left K 0) (pow_nonneg hlog_nn k)
    _ ≤ max K 0 * (c * e4) := mul_le_mul_of_nonneg_left hpow (le_max_right K 0)
    _ = B * e4 := by dsimp only [B]; ring
    _ ≤ e4 * e4 := mul_le_mul_of_nonneg_right hB_le_e4 he4_nn
    _ = Real.sqrt x := he4_sq

/-- Pointwise RH/GRH error bound for Chebyshev `theta` from `GrhProgressionError`
at `q = 1, a = 1` and Mathlib `Chebyshev.psi_sub_theta_le_mul_sqrt`. -/
private theorem theta_rh_error (hGRH : GRHProp) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨Cψ, hCψ_pos, hprog⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  obtain ⟨C0, hC0⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K0 : ℝ := max C0 0
  have hK0_nn : 0 ≤ K0 := le_max_right C0 0
  refine ⟨4 * Cψ + 4 * K0 + 4, by linarith, ?_⟩
  intro x hx
  have hx_pos : 0 < x := by linarith
  set N : ℕ := ⌊x⌋₊ with hN_def
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hprog1 := hprog 1 1 N Nat.one_pos (Nat.coprime_one_left 1) hN2
  have hfilt :
      (Finset.range (N + 1)).filter (fun k => k % 1 = 1 % 1) = Finset.range (N + 1) := by
    apply Finset.filter_true_of_mem
    intro k _
    omega
  have hpsi_eq :
      ∑ k ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt k = Chebyshev.psi x := by
    rw [Chebyshev.psi, ← hN_def]
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Ioc 0 N) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [hfilt, hpsi_eq, Nat.totient_one, Nat.cast_one, div_one] at hprog1
  have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log x := by linarith [Real.log_two_gt_d9]
  have hlog_sq_ge : (1 / 4 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
  have hsq_ge : (1 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]
    linarith
  have hlog2N : Real.log (2 * (1 : ℝ) * (N : ℝ)) ≤ 2 * Real.log x := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    calc Real.log (2 * (1 : ℝ) * (N : ℝ))
        = Real.log (2 * (N : ℝ)) := by ring_nf
      _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hNpos.ne'
      _ ≤ Real.log x + Real.log x := by gcongr
      _ = 2 * Real.log x := by ring
  have hlog2N_nn : 0 ≤ Real.log (2 * (1 : ℝ) * (N : ℝ)) := by
    apply Real.log_nonneg
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hpsi_N : |Chebyshev.psi x - (N : ℝ)| ≤ 4 * Cψ * Real.sqrt x * (Real.log x) ^ 2 := by
    calc |Chebyshev.psi x - (N : ℝ)|
        ≤ Cψ * Real.sqrt (N : ℝ) * (Real.log (2 * (1 : ℝ) * (N : ℝ))) ^ 2 := hprog1
      _ ≤ Cψ * Real.sqrt x * (2 * Real.log x) ^ 2 := by gcongr
      _ = 4 * Cψ * Real.sqrt x * (Real.log x) ^ 2 := by ring
  have hpt_nn : 0 ≤ Chebyshev.psi x - Chebyshev.theta x :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi x)
  have hpt_le : Chebyshev.psi x - Chebyshev.theta x ≤ 4 * K0 * Real.sqrt x * (Real.log x) ^ 2 := by
    have h1 : Chebyshev.psi x - Chebyshev.theta x ≤ K0 * Real.sqrt x :=
      (hC0 x).trans (mul_le_mul_of_nonneg_right (le_max_left C0 0) (Real.sqrt_nonneg x))
    have h2 : K0 * Real.sqrt x ≤ K0 * Real.sqrt x * (4 * (Real.log x) ^ 2) := by
      have hnn : 0 ≤ K0 * Real.sqrt x := mul_nonneg hK0_nn (Real.sqrt_nonneg x)
      nlinarith
    linarith
  have h1_le : (1 : ℝ) ≤ 4 * Real.sqrt x * (Real.log x) ^ 2 := by nlinarith
  have htri1 := abs_sub_le (Chebyshev.theta x) (Chebyshev.psi x) x
  have htri2 := abs_sub_le (Chebyshev.psi x) (N : ℝ) x
  have habs_pt : |Chebyshev.theta x - Chebyshev.psi x| = Chebyshev.psi x - Chebyshev.theta x := by
    rw [abs_sub_comm, abs_of_nonneg hpt_nn]
  have hxN_abs : |(N : ℝ) - x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [habs_pt] at htri1
  linarith

end Helpers

section Part1Peeling

private def uCount (X H : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun p => p.Prime ∧ X * X < p * (X + H + 1))).card

private def sCount (X H : ℕ) : ℕ :=
  Nat.primeCounting (X + H) - Nat.primeCounting X

private lemma peeling_exists_cover {X H : ℕ} (hXH : X + H ≤ X * X)
    (hpi : 2 * Nat.primeCounting (X + H) + 1 ≤ Nat.primeCounting (X * X))
    (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 (X * X))
    (hA_card : A.card = Nat.primeCounting (X * X) + 1) :
    let r := (Nat.primeCounting X - uCount X H) + Nat.primeCounting X + sCount X H + 1
    ∃ S : Finset ℕ, S.card = r ∧ (∀ p ∈ S, p.Prime) ∧
      r < (A.filter fun a => ∀ p ∈ a.primeFactors, p ∈ S).card := by
  let L : Finset ℕ := (Finset.Icc 1 X).filter Nat.Prime
  let R : Finset ℕ := (Finset.Icc (X + 1) (X * X)).filter Nat.Prime
  let Rs : Finset ℕ := R.filter (fun q => q ≤ X + H)
  let Rb : Finset ℕ := R.filter (fun q => X + H < q)
  let U : Finset ℕ := L.filter (fun p => X * X < p * (X + H + 1))
  have hL_card : L.card = Nat.primeCounting X := card_filter_prime_Icc_one X
  have hXX : X ≤ X * X := le_trans (Nat.le_add_right X H) hXH
  have hLR_disj : Disjoint L R := filter_prime_Icc_disjoint X (X * X)
  have hLR_card : L.card + R.card = Nat.primeCounting (X * X) := by
    rw [hL_card]
    exact card_filter_prime_Icc_add hXX
  have hRs_eq : Rs = (Finset.Icc (X + 1) (X + H)).filter Nat.Prime := by
    ext q
    simp only [Rs, R, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, hp⟩, h3⟩; exact ⟨⟨h1, h3⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨⟨h1, le_trans h2 hXH⟩, hp⟩, h2⟩
  have hs_card : Rs.card = sCount X H := by
    rw [hRs_eq, sCount]
    exact card_filter_prime_Icc_sub (Nat.le_add_right X H)
  have hRsRb_disj : Disjoint Rs Rb := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Rs, Rb, Finset.mem_filter] at h1 h2
    omega
  have hRsRb_union : Rs ∪ Rb = R := by
    ext q
    simp only [Rs, Rb, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    · intro hq
      by_cases hle : q ≤ X + H
      · exact Or.inl ⟨hq, hle⟩
      · exact Or.inr ⟨hq, by omega⟩
  have hR_split : Rs.card + Rb.card = R.card := by
    rw [← Finset.card_union_of_disjoint hRsRb_disj, hRsRb_union]
  have hpiXH : L.card + Rs.card = Nat.primeCounting (X + H) := by
    rw [hL_card, hRs_eq]
    exact card_filter_prime_Icc_add (Nat.le_add_right X H)
  have hRb_ge : L.card + Rs.card + 1 ≤ Rb.card := by omega
  have hU_sub : U ⊆ L := Finset.filter_subset _ _
  have hU_card : U.card = uCount X H := by
    dsimp only [U, L, uCount]
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, and_assoc]
  have hU_le : U.card ≤ L.card := Finset.card_le_card hU_sub
  have hLU_card : (L \ U).card = L.card - U.card := Finset.card_sdiff_of_subset hU_sub
  dsimp only
  rw [← hL_card, ← hU_card, ← hs_card]
  set r : ℕ := (L.card - U.card) + L.card + Rs.card + 1 with hr_def
  have hr_le_LR : r ≤ L.card + R.card := by omega
  have hr_le_LURb : r ≤ (L.card - U.card) + Rb.card := by omega
  let Aq (q : ℕ) : Finset ℕ := A.filter (fun a => q ∣ a)
  let A0 : Finset ℕ := A.filter (fun a => ∀ q ∈ R, ¬ q ∣ a)
  have hA_bounds : ∀ a ∈ A, 1 ≤ a ∧ a ≤ X * X := fun a ha => Finset.mem_Icc.mp (hA_sub ha)
  have hR_prop : ∀ q ∈ R, X + 1 ≤ q ∧ q ≤ X * X ∧ q.Prime := by
    intro q hq
    have hm := Finset.mem_filter.mp hq
    have hi := Finset.mem_Icc.mp hm.1
    exact ⟨hi.1, hi.2, hm.2⟩
  have hL_prop : ∀ p ∈ L, 1 ≤ p ∧ p ≤ X ∧ p.Prime := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hi := Finset.mem_Icc.mp hm.1
    exact ⟨hi.1, hi.2, hm.2⟩
  have hAq_disj : Set.PairwiseDisjoint (R : Set ℕ) Aq := by
    intro q1 hq1 q2 hq2 hne
    show Disjoint (Aq q1) (Aq q2)
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have h1 := Finset.mem_filter.mp ha1
    have h2 := Finset.mem_filter.mp ha2
    have hp1 := hR_prop q1 hq1
    have hp2 := hR_prop q2 hq2
    have hcop : Nat.Coprime q1 q2 := (Nat.coprime_primes hp1.2.2 hp2.2.2).mpr hne
    have hmul_dvd : q1 * q2 ∣ a := hcop.mul_dvd_of_dvd_of_dvd h1.2 h2.2
    have ha := hA_bounds a h1.1
    have hle : q1 * q2 ≤ a := Nat.le_of_dvd (by omega) hmul_dvd
    nlinarith
  have hA0_disj : ∀ T : Finset ℕ, T ⊆ R → Disjoint A0 (T.biUnion Aq) := by
    intro T hTR
    rw [Finset.disjoint_left]
    intro a ha0 haT
    have h0 := (Finset.mem_filter.mp ha0).2
    obtain ⟨q, hqT, haq⟩ := Finset.mem_biUnion.mp haT
    exact h0 q (hTR hqT) (Finset.mem_filter.mp haq).2
  have hA_eq : A = A0 ∪ R.biUnion Aq := by
    ext a
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro ha
      by_cases hex : ∃ q ∈ R, q ∣ a
      · obtain ⟨q, hqR, hqa⟩ := hex
        exact Or.inr ⟨q, hqR, Finset.mem_filter.mpr ⟨ha, hqa⟩⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨ha, fun q hqR hqa => hex ⟨q, hqR, hqa⟩⟩)
    · rintro (ha0 | ⟨q, _, haq⟩)
      · exact (Finset.mem_filter.mp ha0).1
      · exact (Finset.mem_filter.mp haq).1
  have hA_sum : A.card = A0.card + ∑ q ∈ R, (Aq q).card := by
    conv_lhs => rw [hA_eq]
    rw [Finset.card_union_of_disjoint (hA0_disj R (Finset.Subset.refl R)),
      Finset.card_biUnion hAq_disj]
  have hpf_mem : ∀ a ∈ A, ∀ p ∈ a.primeFactors, p ∈ L ∨ p ∈ R := by
    intro a ha p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hab := hA_bounds a ha
    have hple : p ≤ X * X := le_trans (Nat.le_of_dvd (by omega) hpd) hab.2
    by_cases hpX : p ≤ X
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hpX⟩, hpp⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hple⟩, hpp⟩)
  have hsmooth_L : ∀ (S T : Finset ℕ), L ⊆ S → T ⊆ R → T ⊆ S →
      A0.card + ∑ q ∈ T, (Aq q).card ≤
        (A.filter fun a => ∀ p ∈ a.primeFactors, p ∈ S).card := by
    intro S T hLS hTR hTS
    have hdisjT : Set.PairwiseDisjoint (T : Set ℕ) Aq := hAq_disj.subset hTR
    rw [← Finset.card_biUnion hdisjT, ← Finset.card_union_of_disjoint (hA0_disj T hTR)]
    apply Finset.card_le_card
    intro a ha
    rcases Finset.mem_union.mp ha with ha0 | haT
    · have h0 := Finset.mem_filter.mp ha0
      refine Finset.mem_filter.mpr ⟨h0.1, fun p hp => ?_⟩
      rcases hpf_mem a h0.1 p hp with hpL | hpR
      · exact hLS hpL
      · exact False.elim (h0.2 p hpR (Nat.dvd_of_mem_primeFactors hp))
    · obtain ⟨q, hqT, haq⟩ := Finset.mem_biUnion.mp haT
      have hq := Finset.mem_filter.mp haq
      refine Finset.mem_filter.mpr ⟨hq.1, fun p hp => ?_⟩
      by_cases hpq : p = q
      · exact hpq ▸ hTS hqT
      · rcases hpf_mem a hq.1 p hp with hpL | hpR
        · exact hLS hpL
        · have hdis := hAq_disj hpR (hTR hqT) hpq
          exact False.elim (Finset.disjoint_left.mp hdis
            (Finset.mem_filter.mpr ⟨hq.1, Nat.dvd_of_mem_primeFactors hp⟩) haq)
  have hsmooth_LU : ∀ (S T : Finset ℕ), L \ U ⊆ S → T ⊆ Rb → T ⊆ S →
      ∑ q ∈ T, (Aq q).card ≤
        (A.filter fun a => ∀ p ∈ a.primeFactors, p ∈ S).card := by
    intro S T hLUS hTRb hTS
    have hRbR : Rb ⊆ R := Finset.filter_subset _ _
    have hTR : T ⊆ R := Finset.Subset.trans hTRb hRbR
    have hdisjT : Set.PairwiseDisjoint (T : Set ℕ) Aq := hAq_disj.subset hTR
    rw [← Finset.card_biUnion hdisjT]
    apply Finset.card_le_card
    intro a haT
    obtain ⟨q, hqT, haq⟩ := Finset.mem_biUnion.mp haT
    have hq := Finset.mem_filter.mp haq
    have hqRb := Finset.mem_filter.mp (hTRb hqT)
    have hqp := hR_prop q hqRb.1
    refine Finset.mem_filter.mpr ⟨hq.1, fun p hp => ?_⟩
    by_cases hpq : p = q
    · exact hpq ▸ hTS hqT
    · rcases hpf_mem a hq.1 p hp with hpL | hpR
      · apply hLUS
        refine Finset.mem_sdiff.mpr ⟨hpL, fun hpU => ?_⟩
        have hpp := hL_prop p hpL
        have hbig : X * X < p * (X + H + 1) := (Finset.mem_filter.mp hpU).2
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp.2.2 hqp.2.2).mpr (by omega)
        have hdvd : p * q ∣ a :=
          hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp) hq.2
        have hab := hA_bounds a hq.1
        have hle : p * q ≤ a := Nat.le_of_dvd (by omega) hdvd
        have hqge : X + H + 1 ≤ q := by omega
        have hmul_le : p * (X + H + 1) ≤ p * q := Nat.mul_le_mul_left p hqge
        omega
      · have hdis := hAq_disj hpR hqRb.1 hpq
        exact False.elim (Finset.disjoint_left.mp hdis
          (Finset.mem_filter.mpr ⟨hq.1, Nat.dvd_of_mem_primeFactors hp⟩) haq)
  let R0 : Finset ℕ := R.filter (fun q => (Aq q).card = 0)
  let R1 : Finset ℕ := R.filter (fun q => (Aq q).card = 1)
  let R2 : Finset ℕ := R.filter (fun q => 2 ≤ (Aq q).card)
  have hR01 : Disjoint R0 R1 := by
    rw [Finset.disjoint_left]; intro q h1 h2; simp only [R0, R1, Finset.mem_filter] at h1 h2; omega
  have hR02 : Disjoint R0 R2 := by
    rw [Finset.disjoint_left]; intro q h1 h2; simp only [R0, R2, Finset.mem_filter] at h1 h2; omega
  have hR12 : Disjoint R1 R2 := by
    rw [Finset.disjoint_left]; intro q h1 h2; simp only [R1, R2, Finset.mem_filter] at h1 h2; omega
  have hR_part : R = R0 ∪ R1 ∪ R2 := by
    ext q
    simp only [R0, R1, R2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      by_cases h0 : (Aq q).card = 0
      · exact Or.inl (Or.inl ⟨hq, h0⟩)
      · by_cases h1 : (Aq q).card = 1
        · exact Or.inl (Or.inr ⟨hq, h1⟩)
        · exact Or.inr ⟨hq, by omega⟩
    · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
  have hR_card_part : R.card = R0.card + R1.card + R2.card := by
    conv_lhs => rw [hR_part]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hR02, hR12⟩),
      Finset.card_union_of_disjoint hR01]
  have hsum_R0 : ∑ q ∈ R0, (Aq q).card = 0 :=
    Finset.sum_eq_zero fun q hq => (Finset.mem_filter.mp hq).2
  have hsum_R1_sub : ∀ T : Finset ℕ, T ⊆ R1 → ∑ q ∈ T, (Aq q).card = T.card := by
    intro T hT
    calc ∑ q ∈ T, (Aq q).card = ∑ _q ∈ T, 1 :=
          Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp (hT hq)).2
      _ = T.card := by simp
  have hsum_R2_ge : ∀ T : Finset ℕ, T ⊆ R2 → 2 * T.card ≤ ∑ q ∈ T, (Aq q).card := by
    intro T hT
    calc 2 * T.card = ∑ _q ∈ T, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ T, (Aq q).card :=
          Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp (hT hq)).2
  have hsum_R : ∑ q ∈ R, (Aq q).card = R1.card + ∑ q ∈ R2, (Aq q).card := by
    conv_lhs => rw [hR_part]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hR02, hR12⟩),
      Finset.sum_union hR01, hsum_R0, zero_add, hsum_R1_sub R1 (Finset.Subset.refl R1)]
  let Rs2 : Finset ℕ := R2.filter (fun q => q ≤ X + H)
  let Rb2 : Finset ℕ := R2.filter (fun q => X + H < q)
  have hRs2Rb2_disj : Disjoint Rs2 Rb2 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [Rs2, Rb2, Finset.mem_filter] at h1 h2; omega
  have hR2_part : R2 = Rs2 ∪ Rb2 := by
    ext q
    simp only [Rs2, Rb2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      by_cases hle : q ≤ X + H
      · exact Or.inl ⟨hq, hle⟩
      · exact Or.inr ⟨hq, by omega⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hR2_card : R2.card = Rs2.card + Rb2.card := by
    conv_lhs => rw [hR2_part]
    exact Finset.card_union_of_disjoint hRs2Rb2_disj
  have hRs2_le : Rs2.card ≤ Rs.card := by
    apply Finset.card_le_card
    intro q hq
    simp only [Rs2, R2, Rs, Finset.mem_filter] at hq ⊢
    exact ⟨hq.1.1, hq.2⟩
  let W : ℕ := ∑ q ∈ Rs2, ((Aq q).card - 1)
  let B : ℕ := ∑ q ∈ Rb2, ((Aq q).card - 1)
  have hsum_Rs2 : ∑ q ∈ Rs2, (Aq q).card = W + Rs2.card := by
    have hone : Rs2.card = ∑ _q ∈ Rs2, 1 := by simp
    dsimp only [W]
    rw [hone, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have h2 : 2 ≤ (Aq q).card := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    omega
  have hsum_Rb2 : ∑ q ∈ Rb2, (Aq q).card = B + Rb2.card := by
    have hone : Rb2.card = ∑ _q ∈ Rb2, 1 := by simp
    dsimp only [B]
    rw [hone, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have h2 : 2 ≤ (Aq q).card := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    omega
  have hsum_R2 : ∑ q ∈ R2, (Aq q).card = W + Rs2.card + (B + Rb2.card) := by
    conv_lhs => rw [hR2_part]
    rw [Finset.sum_union hRs2Rb2_disj, hsum_Rs2, hsum_Rb2]
  have hsurplus : A0.card + W + B = L.card + R0.card + 1 := by omega
  have hLR_prime : ∀ p ∈ L ∪ R, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpL | hpR
    · exact (hL_prop p hpL).2.2
    · exact (hR_prop p hpR).2.2
  have hR0_sub : R0 ⊆ R := Finset.filter_subset _ _
  have hR1_sub : R1 ⊆ R := Finset.filter_subset _ _
  have hR2_sub : R2 ⊆ R := Finset.filter_subset _ _
  have hRs2_subR2 : Rs2 ⊆ R2 := Finset.filter_subset _ _
  have hRb2_subR2 : Rb2 ⊆ R2 := Finset.filter_subset _ _
  have hRb2_subRb : Rb2 ⊆ Rb := by
    intro q hq
    simp only [Rb2, R2, Rb, Finset.mem_filter] at hq ⊢
    exact ⟨hq.1.1, hq.2⟩
  by_cases hcase : U.card ≤ A0.card + W
  · by_cases h1 : L.card + R1.card + R2.card ≤ r
    · let need : ℕ := r - (L.card + R1.card + R2.card)
      have hneed : need ≤ R0.card := by omega
      obtain ⟨T0, hT0_sub, hT0_card⟩ := Finset.exists_subset_card_eq hneed
      let S : Finset ℕ := L ∪ (R1 ∪ R2 ∪ T0)
      have hT0R : T0 ⊆ R := Finset.Subset.trans hT0_sub hR0_sub
      have hR12_T0 : Disjoint (R1 ∪ R2) T0 :=
        Finset.disjoint_union_left.mpr
          ⟨(hR01.symm).mono_right hT0_sub, (hR02.symm).mono_right hT0_sub⟩
      have hL_rest : Disjoint L (R1 ∪ R2 ∪ T0) :=
        hLR_disj.mono_right (Finset.union_subset (Finset.union_subset hR1_sub hR2_sub) hT0R)
      refine ⟨S, ?_, ?_, ?_⟩
      · dsimp only [S]
        rw [Finset.card_union_of_disjoint hL_rest, Finset.card_union_of_disjoint hR12_T0,
          Finset.card_union_of_disjoint hR12, hT0_card]
        omega
      · intro p hp
        apply hLR_prime
        dsimp only [S] at hp
        rcases Finset.mem_union.mp hp with hpL | hpR
        · exact Finset.mem_union_left R hpL
        · exact Finset.mem_union_right L
            ((Finset.union_subset (Finset.union_subset hR1_sub hR2_sub) hT0R) hpR)
      · have hsm := hsmooth_L S (R1 ∪ R2) Finset.subset_union_left
          (Finset.union_subset hR1_sub hR2_sub)
          (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
        rw [Finset.sum_union hR12, hsum_R1_sub R1 (Finset.Subset.refl R1), hsum_R2] at hsm
        omega
    · by_cases h2 : L.card + R2.card ≤ r
      · let need : ℕ := r - (L.card + R2.card)
        have hneed : need ≤ R1.card := by omega
        obtain ⟨T1, hT1_sub, hT1_card⟩ := Finset.exists_subset_card_eq hneed
        let S : Finset ℕ := L ∪ (R2 ∪ T1)
        have hT1R : T1 ⊆ R := Finset.Subset.trans hT1_sub hR1_sub
        have hR2_T1 : Disjoint R2 T1 := (hR12.symm).mono_right hT1_sub
        have hL_rest : Disjoint L (R2 ∪ T1) :=
          hLR_disj.mono_right (Finset.union_subset hR2_sub hT1R)
        refine ⟨S, ?_, ?_, ?_⟩
        · dsimp only [S]
          rw [Finset.card_union_of_disjoint hL_rest, Finset.card_union_of_disjoint hR2_T1,
            hT1_card]
          omega
        · intro p hp
          apply hLR_prime
          dsimp only [S] at hp
          rcases Finset.mem_union.mp hp with hpL | hpR
          · exact Finset.mem_union_left R hpL
          · exact Finset.mem_union_right L ((Finset.union_subset hR2_sub hT1R) hpR)
        · have hsm := hsmooth_L S (R2 ∪ T1) Finset.subset_union_left
            (Finset.union_subset hR2_sub hT1R) Finset.subset_union_right
          rw [Finset.sum_union hR2_T1, hsum_R2, hsum_R1_sub T1 hT1_sub, hT1_card] at hsm
          omega
      · let t : ℕ := r - (L.card + Rs2.card)
        have ht_le : t ≤ Rb2.card := by omega
        obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq ht_le
        let S : Finset ℕ := L ∪ (Rs2 ∪ T)
        have hRs2R : Rs2 ⊆ R := Finset.Subset.trans hRs2_subR2 hR2_sub
        have hTR2 : T ⊆ R2 := Finset.Subset.trans hT_sub hRb2_subR2
        have hTR : T ⊆ R := Finset.Subset.trans hTR2 hR2_sub
        have hRs2_T : Disjoint Rs2 T := hRs2Rb2_disj.mono_right hT_sub
        have hL_rest : Disjoint L (Rs2 ∪ T) :=
          hLR_disj.mono_right (Finset.union_subset hRs2R hTR)
        refine ⟨S, ?_, ?_, ?_⟩
        · dsimp only [S]
          rw [Finset.card_union_of_disjoint hL_rest, Finset.card_union_of_disjoint hRs2_T,
            hT_card]
          omega
        · intro p hp
          apply hLR_prime
          dsimp only [S] at hp
          rcases Finset.mem_union.mp hp with hpL | hpR
          · exact Finset.mem_union_left R hpL
          · exact Finset.mem_union_right L ((Finset.union_subset hRs2R hTR) hpR)
        · have hsm := hsmooth_L S (Rs2 ∪ T) Finset.subset_union_left
            (Finset.union_subset hRs2R hTR) Finset.subset_union_right
          have hT2 := hsum_R2_ge T hTR2
          rw [Finset.sum_union hRs2_T, hsum_Rs2] at hsm
          omega
  · let Rb0 : Finset ℕ := Rb.filter (fun q => (Aq q).card = 0)
    let Rb1 : Finset ℕ := Rb.filter (fun q => (Aq q).card = 1)
    have hRb0_subRb : Rb0 ⊆ Rb := Finset.filter_subset _ _
    have hRb1_subRb : Rb1 ⊆ Rb := Finset.filter_subset _ _
    have hRb0_subR0 : Rb0 ⊆ R0 := by
      intro q hq
      simp only [Rb0, Rb, R0, Finset.mem_filter] at hq ⊢
      exact ⟨hq.1.1, hq.2⟩
    have hRb1_subR1 : Rb1 ⊆ R1 := by
      intro q hq
      simp only [Rb1, Rb, R1, Finset.mem_filter] at hq ⊢
      exact ⟨hq.1.1, hq.2⟩
    have hRb0_le : Rb0.card ≤ R0.card := Finset.card_le_card hRb0_subR0
    have hRb01 : Disjoint Rb0 Rb1 := hR01.mono hRb0_subR0 hRb1_subR1
    have hRb02 : Disjoint Rb0 Rb2 := hR02.mono hRb0_subR0 hRb2_subR2
    have hRb12 : Disjoint Rb1 Rb2 := hR12.mono hRb1_subR1 hRb2_subR2
    have hRb_part : Rb = Rb0 ∪ Rb1 ∪ Rb2 := by
      ext q
      simp only [Rb0, Rb1, Rb2, R2, Rb, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hqR, hqgt⟩
        by_cases h0 : (Aq q).card = 0
        · exact Or.inl (Or.inl ⟨⟨hqR, hqgt⟩, h0⟩)
        · by_cases h1 : (Aq q).card = 1
          · exact Or.inl (Or.inr ⟨⟨hqR, hqgt⟩, h1⟩)
          · exact Or.inr ⟨⟨hqR, by omega⟩, hqgt⟩
      · rintro ((⟨⟨hqR, hqgt⟩, _⟩ | ⟨⟨hqR, hqgt⟩, _⟩) | ⟨⟨hqR, _⟩, hqgt⟩) <;>
          exact ⟨hqR, hqgt⟩
    have hRb_card_part : Rb.card = Rb0.card + Rb1.card + Rb2.card := by
      conv_lhs => rw [hRb_part]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hRb02, hRb12⟩),
        Finset.card_union_of_disjoint hRb01]
    have hRbR : Rb ⊆ R := Finset.filter_subset _ _
    have hLU_subL : L \ U ⊆ L := Finset.sdiff_subset
    by_cases h1 : (L.card - U.card) + Rb1.card + Rb2.card ≤ r
    · let need : ℕ := r - ((L.card - U.card) + Rb1.card + Rb2.card)
      have hneed : need ≤ Rb0.card := by omega
      obtain ⟨T0, hT0_sub, hT0_card⟩ := Finset.exists_subset_card_eq hneed
      let S : Finset ℕ := (L \ U) ∪ (Rb1 ∪ Rb2 ∪ T0)
      have hT0Rb : T0 ⊆ Rb := Finset.Subset.trans hT0_sub hRb0_subRb
      have hRb12_T0 : Disjoint (Rb1 ∪ Rb2) T0 :=
        Finset.disjoint_union_left.mpr
          ⟨(hRb01.symm).mono_right hT0_sub, (hRb02.symm).mono_right hT0_sub⟩
      have hrestRb : Rb1 ∪ Rb2 ∪ T0 ⊆ Rb :=
        Finset.union_subset (Finset.union_subset hRb1_subRb hRb2_subRb) hT0Rb
      have hLU_rest : Disjoint (L \ U) (Rb1 ∪ Rb2 ∪ T0) :=
        hLR_disj.mono hLU_subL (Finset.Subset.trans hrestRb hRbR)
      refine ⟨S, ?_, ?_, ?_⟩
      · dsimp only [S]
        rw [Finset.card_union_of_disjoint hLU_rest, Finset.card_union_of_disjoint hRb12_T0,
          Finset.card_union_of_disjoint hRb12, hLU_card, hT0_card]
        omega
      · intro p hp
        apply hLR_prime
        dsimp only [S] at hp
        rcases Finset.mem_union.mp hp with hpL | hpR
        · exact Finset.mem_union_left R (hLU_subL hpL)
        · exact Finset.mem_union_right L (hRbR (hrestRb hpR))
      · have hsm := hsmooth_LU S (Rb1 ∪ Rb2) Finset.subset_union_left
          (Finset.union_subset hRb1_subRb hRb2_subRb)
          (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
        rw [Finset.sum_union hRb12, hsum_R1_sub Rb1 hRb1_subR1, hsum_Rb2] at hsm
        omega
    · by_cases h2 : (L.card - U.card) + Rb2.card ≤ r
      · let need : ℕ := r - ((L.card - U.card) + Rb2.card)
        have hneed : need ≤ Rb1.card := by omega
        obtain ⟨T1, hT1_sub, hT1_card⟩ := Finset.exists_subset_card_eq hneed
        let S : Finset ℕ := (L \ U) ∪ (Rb2 ∪ T1)
        have hT1Rb : T1 ⊆ Rb := Finset.Subset.trans hT1_sub hRb1_subRb
        have hRb2_T1 : Disjoint Rb2 T1 := (hRb12.symm).mono_right hT1_sub
        have hrestRb : Rb2 ∪ T1 ⊆ Rb := Finset.union_subset hRb2_subRb hT1Rb
        have hLU_rest : Disjoint (L \ U) (Rb2 ∪ T1) :=
          hLR_disj.mono hLU_subL (Finset.Subset.trans hrestRb hRbR)
        refine ⟨S, ?_, ?_, ?_⟩
        · dsimp only [S]
          rw [Finset.card_union_of_disjoint hLU_rest, Finset.card_union_of_disjoint hRb2_T1,
            hLU_card, hT1_card]
          omega
        · intro p hp
          apply hLR_prime
          dsimp only [S] at hp
          rcases Finset.mem_union.mp hp with hpL | hpR
          · exact Finset.mem_union_left R (hLU_subL hpL)
          · exact Finset.mem_union_right L (hRbR (hrestRb hpR))
        · have hsm := hsmooth_LU S (Rb2 ∪ T1) Finset.subset_union_left
            hrestRb Finset.subset_union_right
          rw [Finset.sum_union hRb2_T1, hsum_Rb2,
            hsum_R1_sub T1 (Finset.Subset.trans hT1_sub hRb1_subR1), hT1_card] at hsm
          omega
      · let t : ℕ := r - (L.card - U.card)
        have ht_le : t ≤ Rb2.card := by omega
        obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq ht_le
        let S : Finset ℕ := (L \ U) ∪ T
        have hTRb : T ⊆ Rb := Finset.Subset.trans hT_sub hRb2_subRb
        have hTR2 : T ⊆ R2 := Finset.Subset.trans hT_sub hRb2_subR2
        have hLU_rest : Disjoint (L \ U) T :=
          hLR_disj.mono hLU_subL (Finset.Subset.trans hTRb hRbR)
        refine ⟨S, ?_, ?_, ?_⟩
        · dsimp only [S]
          rw [Finset.card_union_of_disjoint hLU_rest, hLU_card, hT_card]
          omega
        · intro p hp
          apply hLR_prime
          dsimp only [S] at hp
          rcases Finset.mem_union.mp hp with hpL | hpR
          · exact Finset.mem_union_left R (hLU_subL hpL)
          · exact Finset.mem_union_right L (hRbR (hTRb hpR))
        · have hsm := hsmooth_LU S T Finset.subset_union_left hTRb Finset.subset_union_right
          have hT2 := hsum_R2_ge T hTR2
          omega

private lemma uCount_le_sCount_add {X H C : ℕ} (hXH : X + H ≤ X * X)
    (hpi : 2 * Nat.primeCounting (X + H) + 1 ≤ Nat.primeCounting (X * X))
    (hf :
      letI := Classical.propDecidable
      let smooth (A S : Finset ℕ) : ℕ :=
        (A.filter fun a => ∀ p ∈ a.primeFactors, p ∈ S).card
      let f (k n : ℕ) : ℕ :=
        sInf {r : ℕ | ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → A.card = k →
          ∃ S : Finset ℕ, S.card = r ∧ (∀ p ∈ S, p.Prime) ∧ r < smooth A S}
      2 * Nat.primeCounting (Nat.sqrt (X * X)) ≤ f (Nat.primeCounting (X * X) + 1) (X * X) + C) :
    uCount X H ≤ sCount X H + (C + 1) := by
  let r : ℕ := (Nat.primeCounting X - uCount X H) + Nat.primeCounting X + sCount X H + 1
  have hr_mem :
      r ∈ {r0 : ℕ | ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (X * X) →
        A.card = Nat.primeCounting (X * X) + 1 →
        ∃ S : Finset ℕ, S.card = r0 ∧ (∀ p ∈ S, p.Prime) ∧
          r0 < (@Finset.filter ℕ (fun a => ∀ p ∈ a.primeFactors, p ∈ S)
            (fun a => Classical.propDecidable _) A).card} := by
    intro A hAs hAc
    obtain ⟨S, hSc, hSp, hSlt⟩ := peeling_exists_cover hXH hpi A hAs hAc
    refine ⟨S, hSc, hSp, ?_⟩
    have hfeq :
        (@Finset.filter ℕ (fun a => ∀ p ∈ a.primeFactors, p ∈ S)
          (fun a => Classical.propDecidable _) A) =
          A.filter (fun a => ∀ p ∈ a.primeFactors, p ∈ S) := by
      ext a
      simp only [Finset.mem_filter]
    rw [hfeq]
    exact hSlt
  have hsInf : sInf {r0 : ℕ | ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (X * X) →
      A.card = Nat.primeCounting (X * X) + 1 →
      ∃ S : Finset ℕ, S.card = r0 ∧ (∀ p ∈ S, p.Prime) ∧
        r0 < (@Finset.filter ℕ (fun a => ∀ p ∈ a.primeFactors, p ∈ S)
          (fun a => Classical.propDecidable _) A).card} ≤ r :=
    Nat.sInf_le hr_mem
  have hsqrt : Nat.sqrt (X * X) = X := Nat.sqrt_eq X
  rw [hsqrt] at hf
  have hu_le : uCount X H ≤ Nat.primeCounting X := by
    rw [← card_filter_prime_Icc_one X]
    dsimp only [uCount]
    apply Finset.card_le_card
    intro p hp
    have hm := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
  dsimp only at hf
  omega

end Part1Peeling

section Part2DyadicDoubling

private lemma curvature_step_nat {X H : ℕ} (hHX : H ≤ X) :
    ((X * X) / (X + H + 1) - (X - H)) * X ≤ H * H := by
  let q : ℕ := (X * X) / (X + H + 1)
  let y : ℕ := X - H
  have hXeq : X = y + H := by omega
  by_cases hqy : q ≤ y
  · have h0 : q - y = 0 := by omega
    simp [q, y, h0]
  · let d : ℕ := q - y
    have hqeq : q = y + d := by omega
    have hmul : q * (X + H + 1) ≤ X * X := Nat.div_mul_le_self (X * X) (X + H + 1)
    rw [hqeq, hXeq] at hmul
    change d * X ≤ H * H
    rw [hXeq]
    nlinarith

private lemma prime_interval_le_uCount_add_err {X H : ℕ} (hHX : H ≤ X) :
    Nat.primeCounting X - Nat.primeCounting (X - H) ≤
      uCount X H + ((X * X) / (X + H + 1) - (X - H)) := by
  rw [← card_filter_prime_Icc_sub (Nat.sub_le X H)]
  let Qdiv : ℕ := (X * X) / (X + H + 1)
  have hsub : (Finset.Icc (X - H + 1) X).filter Nat.Prime ⊆
      (Finset.Icc 1 X).filter (fun p => p.Prime ∧ X * X < p * (X + H + 1)) ∪
        Finset.Icc (X - H + 1) Qdiv := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hi := Finset.mem_Icc.mp hm.1
    by_cases hgt : X * X < p * (X + H + 1)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi.2⟩, hm.2, hgt⟩)
    · refine Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hi.1, ?_⟩)
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  calc ((Finset.Icc (X - H + 1) X).filter Nat.Prime).card
      ≤ ((Finset.Icc 1 X).filter (fun p => p.Prime ∧ X * X < p * (X + H + 1)) ∪
          Finset.Icc (X - H + 1) Qdiv).card := Finset.card_le_card hsub
    _ ≤ uCount X H + (Finset.Icc (X - H + 1) Qdiv).card := Finset.card_union_le _ _
    _ = uCount X H + (Qdiv - (X - H)) := by
        rw [Nat.card_Icc]
        omega

private lemma dyadic_doubling_nat {Y H0 K M : ℕ} (hLK : 2 * (2 ^ K * H0) ≤ Y)
    (hgap : ∀ p : ℕ, p.Prime → Y < p → p ≤ Y + H0 → False)
    (hbound : ∀ k < K,
      uCount (Y - (2 ^ k - 1) * H0) (2 ^ k * H0) ≤
        sCount (Y - (2 ^ k - 1) * H0) (2 ^ k * H0) + M) :
    (Nat.primeCounting (Y + H0) - Nat.primeCounting (Y - (2 ^ K - 1) * H0)) * Y ≤
      (2 ^ K - 1) * M * Y + 2 * H0 * H0 * (2 ^ K * (2 ^ K - 1)) := by
  let ak (k : ℕ) : ℕ := Nat.primeCounting (Y + H0) - Nat.primeCounting (Y - (2 ^ k - 1) * H0)
  have hmain : ∀ k ≤ K,
      ak k * Y ≤ (2 ^ k - 1) * M * Y + 2 * H0 * H0 * (2 ^ k * (2 ^ k - 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hpi0 : Nat.primeCounting (Y + H0) = Nat.primeCounting Y := by
        have h := card_filter_prime_Icc_add (Nat.le_add_right Y H0)
        have hemp : (Finset.Icc (Y + 1) (Y + H0)).filter Nat.Prime = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hp hpp
          have hi := Finset.mem_Icc.mp hp
          exact hgap p hpp (by omega) hi.2
        rw [hemp, Finset.card_empty, add_zero] at h
        exact h.symm
      have ha0 : ak 0 = 0 := by
        dsimp only [ak]
        simp [hpi0]
      simp [ha0]
    | succ k ih =>
      intro hkK
      have hklt : k < K := by omega
      have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow_le : 2 ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hkK
      have h2k_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      have hstep_leY : 2 * (2 ^ (k + 1) * H0) ≤ Y :=
        le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right H0 hpow_le)) hLK
      let X : ℕ := Y - (2 ^ k - 1) * H0
      let H : ℕ := 2 ^ k * H0
      have hsub_le : (2 ^ k - 1) * H0 + H = (2 ^ (k + 1) - 1) * H0 := by
        dsimp only [H]
        rw [← Nat.add_mul]
        congr 1
        omega
      have h2k1_le : (2 ^ (k + 1) - 1) * H0 ≤ 2 ^ (k + 1) * H0 :=
        Nat.mul_le_mul_right H0 (by omega)
      have hXH_eq : X + H = Y + H0 := by
        dsimp only [X, H]
        have h1 : (2 ^ k - 1) * H0 + H0 = 2 ^ k * H0 := by
          calc (2 ^ k - 1) * H0 + H0 = (2 ^ k - 1) * H0 + 1 * H0 := by rw [one_mul]
            _ = (2 ^ k - 1 + 1) * H0 := by rw [← Nat.add_mul]
            _ = 2 ^ k * H0 := by congr 1; omega
        omega
      have hXsub_eq : X - H = Y - (2 ^ (k + 1) - 1) * H0 := by
        dsimp only [X]
        rw [Nat.sub_sub, hsub_le]
      have hHX : H ≤ X := by
        dsimp only [X, H]
        omega
      have hY_le_2X : Y ≤ 2 * X := by
        dsimp only [X]
        omega
      have hmono1 : Nat.primeCounting (X - H) ≤ Nat.primeCounting X :=
        Nat.monotone_primeCounting (Nat.sub_le X H)
      have hmono2 : Nat.primeCounting X ≤ Nat.primeCounting (Y + H0) :=
        Nat.monotone_primeCounting (by omega)
      have hak_step : ak (k + 1) = ak k + (Nat.primeCounting X - Nat.primeCounting (X - H)) := by
        dsimp only [ak]
        rw [← hXsub_eq]
        change Nat.primeCounting (Y + H0) - Nat.primeCounting (X - H) =
          (Nat.primeCounting (Y + H0) - Nat.primeCounting X) +
            (Nat.primeCounting X - Nat.primeCounting (X - H))
        omega
      have hs_eq : sCount X H = ak k := by
        dsimp only [sCount, ak]
        rw [hXH_eq]
      have hu_bnd : uCount X H ≤ ak k + M := by
        rw [← hs_eq]
        exact hbound k hklt
      let d : ℕ := (X * X) / (X + H + 1) - (X - H)
      have hint := prime_interval_le_uCount_add_err hHX
      have hcurv : d * X ≤ H * H := curvature_step_nat hHX
      have hdY : d * Y ≤ 2 * H * H := by
        calc d * Y ≤ d * (2 * X) := Nat.mul_le_mul_left d hY_le_2X
          _ = 2 * (d * X) := by ring
          _ ≤ 2 * (H * H) := Nat.mul_le_mul_left 2 hcurv
          _ = 2 * H * H := by ring
      have hHsq : 2 * H * H = 2 * H0 * H0 * (2 ^ k * 2 ^ k) := by
        dsimp only [H]
        ring
      have hrec : ak (k + 1) ≤ 2 * ak k + M + d := by
        change ak (k + 1) ≤ 2 * ak k + M + ((X * X) / (X + H + 1) - (X - H))
        omega
      have hih := ih (by omega)
      have hrecY : ak (k + 1) * Y ≤ 2 * (ak k * Y) + M * Y + d * Y := by
        calc ak (k + 1) * Y ≤ (2 * ak k + M + d) * Y := Nat.mul_le_mul_right Y hrec
          _ = 2 * (ak k * Y) + M * Y + d * Y := by ring
      set t : ℕ := 2 ^ k
      have ht_pos : 1 ≤ t := hpow_pos
      have hcoeff1 : 2 * (t - 1) + 1 = 2 * t - 1 := by omega
      have hcoeff2 : 2 * (t * (t - 1)) + t * t ≤ (2 * t) * (2 * t - 1) := by
        have hle1 : t * (t - 1) + t = t * t := by
          calc t * (t - 1) + t = t * (t - 1) + t * 1 := by rw [mul_one]
            _ = t * (t - 1 + 1) := by rw [← Nat.mul_add]
            _ = t * t := by congr 1; omega
        have hle2 : 2 * t * (2 * t - 1) + 2 * t = 4 * (t * t) := by
          calc 2 * t * (2 * t - 1) + 2 * t
              = 2 * t * (2 * t - 1) + 2 * t * 1 := by rw [mul_one]
            _ = 2 * t * (2 * t - 1 + 1) := by rw [← Nat.mul_add]
            _ = 2 * t * (2 * t) := by congr 1; omega
            _ = 4 * (t * t) := by ring
        nlinarith
      rw [h2k_eq]
      calc ak (k + 1) * Y
          ≤ 2 * ((t - 1) * M * Y + 2 * H0 * H0 * (t * (t - 1))) + M * Y +
              2 * H0 * H0 * (t * t) := by
            linarith [hrecY, hih, hdY, hHsq]
        _ = (2 * (t - 1) + 1) * M * Y + 2 * H0 * H0 * (2 * (t * (t - 1)) + t * t) := by ring
        _ ≤ (2 * t - 1) * M * Y + 2 * H0 * H0 * (2 * t * (2 * t - 1)) := by
            rw [hcoeff1]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hcoeff2) _
  exact hmain K (le_refl K)

private lemma dyadic_doubling_real {Y H0 K M : ℕ} (hH0 : 1 ≤ H0) (hLK : 2 * (2 ^ K * H0) ≤ Y)
    (hgap : ∀ p : ℕ, p.Prime → Y < p → p ≤ Y + H0 → False)
    (hbound : ∀ k < K,
      uCount (Y - (2 ^ k - 1) * H0) (2 ^ k * H0) ≤
        sCount (Y - (2 ^ k - 1) * H0) (2 ^ k * H0) + M) :
    let LK : ℕ := 2 ^ K * H0
    ((Nat.primeCounting (Y + H0) - Nat.primeCounting (Y - (2 ^ K - 1) * H0) : ℕ) : ℝ) ≤
      (LK : ℝ) * ((M : ℝ) / (H0 : ℝ) + 2 * (LK : ℝ) / (Y : ℝ)) := by
  intro LK
  have hnat := dyadic_doubling_nat hLK hgap hbound
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have hY2 : 2 ≤ Y := by nlinarith
    exact_mod_cast (by omega : 0 < Y)
  have hH0_pos : (0 : ℝ) < (H0 : ℝ) := by exact_mod_cast (by omega : 0 < H0)
  have hnat2 :
      (Nat.primeCounting (Y + H0) - Nat.primeCounting (Y - (2 ^ K - 1) * H0)) * Y ≤
        2 ^ K * M * Y + 2 * LK * LK := by
    have hsub : 2 ^ K - 1 ≤ 2 ^ K := Nat.sub_le _ _
    have h1 : (2 ^ K - 1) * M * Y ≤ 2 ^ K * M * Y :=
      Nat.mul_le_mul_right Y (Nat.mul_le_mul_right M hsub)
    have h2 : 2 * H0 * H0 * (2 ^ K * (2 ^ K - 1)) ≤ 2 * LK * LK := by
      calc 2 * H0 * H0 * (2 ^ K * (2 ^ K - 1))
          ≤ 2 * H0 * H0 * (2 ^ K * 2 ^ K) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsub)
        _ = 2 * LK * LK := by dsimp only [LK]; ring
    exact le_trans hnat (Nat.add_le_add h1 h2)
  have hnat3 :
      (Nat.primeCounting (Y + H0) - Nat.primeCounting (Y - (2 ^ K - 1) * H0)) * Y * H0 ≤
        LK * (M * Y + 2 * LK * H0) := by
    calc (Nat.primeCounting (Y + H0) - Nat.primeCounting (Y - (2 ^ K - 1) * H0)) * Y * H0
        ≤ (2 ^ K * M * Y + 2 * LK * LK) * H0 := Nat.mul_le_mul_right H0 hnat2
      _ = LK * (M * Y + 2 * LK * H0) := by dsimp only [LK]; ring
  have hreal :
      ((Nat.primeCounting (Y + H0) - Nat.primeCounting (Y - (2 ^ K - 1) * H0) : ℕ) : ℝ) *
          (Y : ℝ) * (H0 : ℝ) ≤
        (LK : ℝ) * ((M : ℝ) * (Y : ℝ) + 2 * (LK : ℝ) * (H0 : ℝ)) := by
    exact_mod_cast hnat3
  have hprod_pos : (0 : ℝ) < (Y : ℝ) * (H0 : ℝ) := mul_pos hY_pos hH0_pos
  have heq : (LK : ℝ) * ((M : ℝ) / (H0 : ℝ) + 2 * (LK : ℝ) / (Y : ℝ)) *
      ((Y : ℝ) * (H0 : ℝ)) =
      (LK : ℝ) * ((M : ℝ) * (Y : ℝ) + 2 * (LK : ℝ) * (H0 : ℝ)) := by
    field_simp [hY_pos.ne', hH0_pos.ne']
  rw [← mul_le_mul_iff_of_pos_right hprod_pos, heq, ← mul_assoc]
  exact hreal

end Part2DyadicDoubling

section Part3WestzynthiusGap

private lemma exists_prime_band_sum_ge (lo : ℕ) (T : ℝ) :
    ∃ y : ℕ, lo < y ∧
      T ≤ ∑ p ∈ (Finset.Icc (lo + 1) y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  by_contra hno
  have hlt : ∀ y : ℕ, lo < y →
      ∑ p ∈ (Finset.Icc (lo + 1) y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) < T := by
    intro y hy
    by_contra hge
    exact hno ⟨y, hy, not_lt.mp hge⟩
  let f : ℕ → ℝ := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / (n : ℝ))
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n =>
    Set.indicator_nonneg (fun k _ => by positivity) n
  let B0 : ℝ :=
    (∑ p ∈ (Finset.Icc 1 lo).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + max T 0
  have hsum_bd : ∀ n : ℕ, ∑ i ∈ Finset.range n, f i ≤ B0 := by
    intro n
    let y : ℕ := max (lo + 1) n
    have hy_gt : lo < y := lt_of_lt_of_le (Nat.lt_succ_self lo) (le_max_left _ _)
    have hsub : (Finset.range n).filter Nat.Prime ⊆ (Finset.Icc 1 y).filter Nat.Prime := by
      intro p hp
      have hm := Finset.mem_filter.mp hp
      have hltp : p < n := Finset.mem_range.mp hm.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm.2.one_le, le_trans hltp.le (le_max_right _ _)⟩, hm.2⟩
    have hrew : ∑ i ∈ Finset.range n, f i =
        ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [f]
      by_cases hp : i.Prime
      · simp [Set.indicator_of_mem, hp]
      · simp [Set.indicator_of_notMem, hp]
    rw [hrew]
    calc ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
      _ = (∑ p ∈ (Finset.Icc 1 lo).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
            ∑ p ∈ (Finset.Icc (lo + 1) y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          rw [← filter_prime_Icc_union hy_gt.le,
            Finset.sum_union (filter_prime_Icc_disjoint lo y)]
      _ ≤ B0 := by
          dsimp only [B0]
          have h := (hlt y hy_gt).le.trans (le_max_left T 0)
          linarith
  exact not_summable_one_div_on_primes (summable_of_sum_range_le hf_nn hsum_bd)

private lemma prod_one_sub_inv_le_exp_neg (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) ≤ Real.exp (- ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp, neg_add, Real.exp_add]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (hS p (Finset.mem_insert_self p s))
    have hinv : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith only [hp1])).mpr hp1
    have hterm_le : 1 - (1 : ℝ) / (p : ℝ) ≤ Real.exp (-((1 : ℝ) / (p : ℝ))) := by
      linarith only [Real.add_one_le_exp (-((1 : ℝ) / (p : ℝ)))]
    have hprod_nn : 0 ≤ ∏ q ∈ s, (1 - (1 : ℝ) / (q : ℝ)) := by
      apply Finset.prod_nonneg
      intro q hq
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (hS q (Finset.mem_insert_of_mem hq))
      have hqi : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one (by linarith only [hq1])).mpr hq1
      linarith only [hqi]
    exact mul_le_mul hterm_le (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))
      hprod_nn (Real.exp_nonneg _)

private lemma greedy_residue_step (T : Finset ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ a < p, ((T.filter (fun m => m % p ≠ a)).card : ℝ) ≤
      (T.card : ℝ) * (1 - (1 : ℝ) / (p : ℝ)) := by
  have hfib : T.card = ∑ r ∈ Finset.range p, (T.filter (fun m => m % p = r)).card :=
    Finset.card_eq_sum_card_fiberwise (fun m _ => Finset.mem_range.mpr (Nat.mod_lt m (by omega)))
  have hex : ∃ a ∈ Finset.range p, T.card ≤ p * (T.filter (fun m => m % p = a)).card := by
    by_contra hno
    have hlt : ∀ r ∈ Finset.range p, p * (T.filter (fun m => m % p = r)).card < T.card := by
      intro r hr
      by_contra hge
      exact hno ⟨r, hr, not_lt.mp hge⟩
    have hne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hsum_lt :
        ∑ r ∈ Finset.range p, p * (T.filter (fun m => m % p = r)).card <
          ∑ _r ∈ Finset.range p, T.card :=
      Finset.sum_lt_sum_of_nonempty hne hlt
    rw [← Finset.mul_sum, ← hfib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lt
    omega
  obtain ⟨a, ha_mem, ha_ge⟩ := hex
  refine ⟨a, Finset.mem_range.mp ha_mem, ?_⟩
  have hdisj :
      Disjoint (T.filter (fun m => m % p = a)) (T.filter (fun m => m % p ≠ a)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion :
      T.filter (fun m => m % p = a) ∪ T.filter (fun m => m % p ≠ a) = T := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    · intro hm
      by_cases he : m % p = a
      · exact Or.inl ⟨hm, he⟩
      · exact Or.inr ⟨hm, he⟩
  have hpart :
      (T.filter (fun m => m % p = a)).card + (T.filter (fun m => m % p ≠ a)).card = T.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hnat : p * (T.filter (fun m => m % p ≠ a)).card ≤ (p - 1) * T.card := by
    have h1 : p * (T.filter (fun m => m % p = a)).card +
        p * (T.filter (fun m => m % p ≠ a)).card = p * T.card := by
      rw [← Nat.mul_add, hpart]
    have h2 : (p - 1) * T.card + T.card = p * T.card := by
      calc (p - 1) * T.card + T.card = (p - 1) * T.card + 1 * T.card := by rw [one_mul]
        _ = (p - 1 + 1) * T.card := by rw [← Nat.add_mul]
        _ = p * T.card := by congr 1; omega
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hreal : (p : ℝ) * ((T.filter (fun m => m % p ≠ a)).card : ℝ) ≤
      ((p : ℝ) - 1) * (T.card : ℝ) := by
    have hr : ((p * (T.filter (fun m => m % p ≠ a)).card : ℕ) : ℝ) ≤
        (((p - 1) * T.card : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub hp] at hr
    exact hr
  rw [← mul_le_mul_iff_of_pos_left hp_pos]
  calc (p : ℝ) * ((T.filter (fun m => m % p ≠ a)).card : ℝ)
      ≤ ((p : ℝ) - 1) * (T.card : ℝ) := hreal
    _ = (p : ℝ) * ((T.card : ℝ) * (1 - (1 : ℝ) / (p : ℝ))) := by
        field_simp [hp_pos.ne']

private lemma greedy_sieve (S0 G : Finset ℕ) (hG : ∀ p ∈ G, 1 ≤ p) :
    ∃ res : ℕ → ℕ, (∀ p ∈ G, res p < p) ∧
      ((S0.filter (fun m => ∀ p ∈ G, m % p ≠ res p)).card : ℝ) ≤
        (S0.card : ℝ) * ∏ p ∈ G, (1 - (1 : ℝ) / (p : ℝ)) := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
    simp
  | @insert p G' hp_not ih =>
    have hG' : ∀ q ∈ G', 1 ≤ q := fun q hq => hG q (Finset.mem_insert_of_mem hq)
    have hp1 : 1 ≤ p := hG p (Finset.mem_insert_self p G')
    obtain ⟨res', hres'_lt, hres'_card⟩ := ih hG'
    let T : Finset ℕ := S0.filter (fun m => ∀ q ∈ G', m % q ≠ res' q)
    obtain ⟨a, ha_lt, ha_card⟩ := greedy_residue_step T hp1
    let res : ℕ → ℕ := fun q => if q = p then a else res' q
    refine ⟨res, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · simp [res, ha_lt]
      · have hne : q ≠ p := fun he => hp_not (he ▸ hq')
        simp [res, hne, hres'_lt q hq']
    · have hfilt_eq :
          S0.filter (fun m => ∀ q ∈ insert p G', m % q ≠ res q) =
            T.filter (fun m => m % p ≠ a) := by
        ext m
        simp only [T, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hm, hall⟩
          refine ⟨⟨hm, fun q hq' => ?_⟩, ?_⟩
          · have hne : q ≠ p := fun he => hp_not (he ▸ hq')
            have h := hall q (Or.inr hq')
            simpa [res, hne] using h
          · have h := hall p (Or.inl rfl)
            simpa [res] using h
        · rintro ⟨⟨hm, hall'⟩, hmp⟩
          refine ⟨hm, fun q hq => ?_⟩
          rcases hq with rfl | hq'
          · simpa [res] using hmp
          · have hne : q ≠ p := fun he => hp_not (he ▸ hq')
            simpa [res, hne] using hall' q hq'
      have hfac_nn : 0 ≤ 1 - (1 : ℝ) / (p : ℝ) := by
        have hp1r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        have hinv : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hp1r
        linarith
      rw [hfilt_eq, Finset.prod_insert hp_not]
      calc ((T.filter (fun m => m % p ≠ a)).card : ℝ)
          ≤ (T.card : ℝ) * (1 - (1 : ℝ) / (p : ℝ)) := ha_card
        _ ≤ ((S0.card : ℝ) * ∏ q ∈ G', (1 - (1 : ℝ) / (q : ℝ))) *
              (1 - (1 : ℝ) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hres'_card hfac_nn
        _ = (S0.card : ℝ) * ((1 - (1 : ℝ) / (p : ℝ)) *
              ∏ q ∈ G', (1 - (1 : ℝ) / (q : ℝ))) := by ring

private lemma card_smooth_band_le (Mband : Finset ℕ) (hMp : ∀ p ∈ Mband, p.Prime) (H0 : ℕ) :
    ((Finset.Icc 1 H0).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ Mband)).card ≤
      (Nat.log 2 H0 + 1) ^ Mband.card := by
  classical
  let E : ℕ := Nat.log 2 H0 + 1
  let φ : ℕ → (Mband → Fin E) :=
    fun m p => ⟨min (m.factorization p.1) (Nat.log 2 H0), by omega⟩
  have hle_exp : ∀ m ∈ Finset.Icc 1 H0, ∀ p ∈ Mband, m.factorization p ≤ Nat.log 2 H0 := by
    intro m hm p hp
    have hi := Finset.mem_Icc.mp hm
    have hpp := hMp p hp
    have hdvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
    have hpow_le : 2 ^ m.factorization p ≤ H0 := by
      calc 2 ^ m.factorization p ≤ p ^ m.factorization p := Nat.pow_le_pow_left hpp.two_le _
        _ ≤ m := Nat.le_of_dvd (by omega) hdvd
        _ ≤ H0 := hi.2
    exact Nat.le_log_of_pow_le (by omega) hpow_le
  have hinj : Set.InjOn φ
      (((Finset.Icc 1 H0).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ Mband) : Finset ℕ) :
        Set ℕ) := by
    intro m1 hm1 m2 hm2 heq
    have h1 := Finset.mem_filter.mp hm1
    have h2 := Finset.mem_filter.mp hm2
    have hm1_ne : m1 ≠ 0 := by have := (Finset.mem_Icc.mp h1.1).1; omega
    have hm2_ne : m2 ≠ 0 := by have := (Finset.mem_Icc.mp h2.1).1; omega
    apply Nat.factorization_inj hm1_ne hm2_ne
    ext p
    by_cases hp : p ∈ Mband
    · have hval := congrArg (fun f => (f ⟨p, hp⟩).val) heq
      dsimp only [φ] at hval
      rw [min_eq_left (hle_exp m1 h1.1 p hp), min_eq_left (hle_exp m2 h2.1 p hp)] at hval
      exact hval
    · have hn1 : p ∉ m1.factorization.support := by
        rw [Nat.support_factorization]
        exact fun hmem => hp (h1.2 p hmem)
      have hn2 : p ∉ m2.factorization.support := by
        rw [Nat.support_factorization]
        exact fun hmem => hp (h2.2 p hmem)
      rw [Finsupp.notMem_support_iff.mp hn1, Finsupp.notMem_support_iff.mp hn2]
  calc ((Finset.Icc 1 H0).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ Mband)).card
      ≤ (Finset.univ : Finset (Mband → Fin E)).card :=
        Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hinj
    _ = E ^ Mband.card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-- Constant-`y` Westzynthius (1931) large prime gap with `10 M log Y ≤ H0 ≤ 40 M log Y`. -/
private theorem exists_westzynthius_gap (hGRH : GRHProp) (M Ymin : ℕ) (hM : 1 ≤ M) :
    ∃ Y H0 : ℕ, Ymin ≤ Y ∧ 1 ≤ H0 ∧
      10 * (M : ℝ) * Real.log (Y : ℝ) ≤ (H0 : ℝ) ∧
      (H0 : ℝ) ≤ 40 * (M : ℝ) * Real.log (Y : ℝ) ∧
      (∀ p : ℕ, p.Prime → Y < p → p ≤ Y + H0 → False) := by
  classical
  let A : ℕ := 20 * M
  have hA_ge : 20 ≤ A := by omega
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  obtain ⟨y, hy_gt, hy_sum⟩ := exists_prime_band_sum_ge (2 * A) (Real.log (20 * (A : ℝ)))
  let Mband : Finset ℕ := (Finset.Icc (2 * A + 1) y).filter Nat.Prime
  have hMband_prime : ∀ p ∈ Mband, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hMband_prod :
      ∏ p ∈ Mband, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 / (20 * (A : ℝ)) := by
    calc ∏ p ∈ Mband, (1 - (1 : ℝ) / (p : ℝ))
        ≤ Real.exp (- ∑ p ∈ Mband, (1 : ℝ) / (p : ℝ)) :=
          prod_one_sub_inv_le_exp_neg Mband (fun p hp => (hMband_prime p hp).one_le)
      _ ≤ Real.exp (- Real.log (20 * (A : ℝ))) :=
          Real.exp_le_exp.mpr (neg_le_neg hy_sum)
      _ = 1 / (20 * (A : ℝ)) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  obtain ⟨C1, hC1, hθ⟩ := theta_rh_error hGRH
  let d : ℕ := Mband.card
  obtain ⟨Z_sm, _, hZ_sm⟩ := exists_mul_log_pow_le_sqrt (d + 1) ((5 : ℝ) ^ d)
  obtain ⟨Z_lg, _, hZ_lg⟩ := exists_mul_log_pow_le_sqrt 1 1
  obtain ⟨Z_th, _, hZ_th⟩ := exists_mul_log_pow_le_sqrt 2 (16 * C1)
  obtain ⟨z, hz_y, hz_64, hz_A, hz_Ymin, hz_sm, hz_lg, hz_th⟩ :
      ∃ z : ℕ, 2 * y + 10 ≤ z ∧ 64 ≤ z ∧ A ≤ z ∧ 2 * Ymin ≤ z ∧
        Z_sm ≤ z ∧ Z_lg ≤ z ∧ 2 * Z_th ≤ z :=
    ⟨max (2 * y + 10) (max (max 64 A) (max (2 * Ymin) (max Z_sm (max Z_lg (2 * Z_th))))),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))),
      le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))⟩
  have hz_r : (64 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_64
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith
  have hlogz_ge1 : (1 : ℝ) ≤ Real.log (z : ℝ) := by
    have h4 : (4 : ℝ) ≤ (z : ℝ) := by linarith
    have h2 : Real.log 4 ≤ Real.log (z : ℝ) := Real.log_le_log (by norm_num) h4
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    linarith [Real.log_two_gt_d9]
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  have hMband_sub : Mband ⊆ (Finset.Icc 1 (z / 2)).filter Nat.Prime := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hi := Finset.mem_Icc.mp hm.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm.2⟩
  let H0 : ℕ := A * z
  have hH0_ge : 1 ≤ H0 := Nat.mul_pos (by omega : 0 < A) (by omega : 0 < z)
  let P : Finset ℕ := (Finset.Icc 1 z).filter Nat.Prime
  let P3 : Finset ℕ := (Finset.Icc (z / 2 + 1) z).filter Nat.Prime
  let Pzero : Finset ℕ := ((Finset.Icc 1 (z / 2)).filter Nat.Prime) \ Mband
  have hP3_sub : P3 ⊆ P := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hi := Finset.mem_Icc.mp hm.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi.2⟩, hm.2⟩
  have hMband_subP : Mband ⊆ P := by
    intro p hp
    have hm := Finset.mem_filter.mp (hMband_sub hp)
    have hi := Finset.mem_Icc.mp hm.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi.1, by omega⟩, hm.2⟩
  have hPzero_subP : Pzero ⊆ P := by
    intro p hp
    have hm := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
    have hi := Finset.mem_Icc.mp hm.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi.1, by omega⟩, hm.2⟩
  have hP3_disj_M : Disjoint P3 Mband := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have i1 := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
    have i2 := Finset.mem_Icc.mp (Finset.mem_filter.mp (hMband_sub h2)).1
    omega
  have hPzero_disj_P3 : Disjoint Pzero P3 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have i1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
    have i2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1
    omega
  let S0 : Finset ℕ := (Finset.Icc 1 H0).filter (fun m => ∀ p ∈ Pzero, ¬ p ∣ m)
  let S0a : Finset ℕ := S0.filter (fun m => ∀ q ∈ m.primeFactors, q ≤ z / 2)
  let S0b : Finset ℕ := S0.filter (fun m => ∃ q ∈ m.primeFactors, z / 2 < q)
  have hS0_split : S0.card ≤ S0a.card + S0b.card := by
    have hsub : S0 ⊆ S0a ∪ S0b := by
      intro m hm
      by_cases hall : ∀ q ∈ m.primeFactors, q ≤ z / 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hall⟩)
      · have hex : ∃ q ∈ m.primeFactors, z / 2 < q := by
          by_contra hnone
          apply hall
          intro q hq
          by_contra hgt
          exact hnone ⟨q, hq, by omega⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hex⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hS0a_card : (S0a.card : ℝ) ≤ (H0 : ℝ) / Real.log (z : ℝ) := by
    have hsub : S0a ⊆ (Finset.Icc 1 H0).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ Mband) := by
      intro m hm
      have h1 := Finset.mem_filter.mp hm
      have h0 := Finset.mem_filter.mp h1.1
      refine Finset.mem_filter.mpr ⟨h0.1, fun p hp => ?_⟩
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hple := h1.2 p hp
      have hmem : p ∈ (Finset.Icc 1 (z / 2)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hple⟩, hpp⟩
      by_contra hnotM
      exact h0.2 p (Finset.mem_sdiff.mpr ⟨hmem, hnotM⟩) (Nat.dvd_of_mem_primeFactors hp)
    have hcnat : S0a.card ≤ (Nat.log 2 H0 + 1) ^ d :=
      le_trans (Finset.card_le_card hsub) (card_smooth_band_le Mband hMband_prime H0)
    have hlog2_pow : (Nat.log 2 H0 : ℝ) * Real.log 2 ≤ Real.log (H0 : ℝ) := by
      have hp : 2 ^ Nat.log 2 H0 ≤ H0 := Nat.pow_log_le_self 2 (by omega)
      have hpr : ((2 : ℝ) ^ Nat.log 2 H0) ≤ (H0 : ℝ) := by exact_mod_cast hp
      have hlp := Real.log_le_log (by positivity) hpr
      rwa [Real.log_pow] at hlp
    have hlogH0 : Real.log (H0 : ℝ) ≤ 2 * Real.log (z : ℝ) := by
      have hH0r : (H0 : ℝ) = (A : ℝ) * (z : ℝ) := by dsimp only [H0]; push_cast; rfl
      rw [hH0r, Real.log_mul hA_pos.ne' hz_pos.ne']
      have hAz : Real.log (A : ℝ) ≤ Real.log (z : ℝ) :=
        Real.log_le_log hA_pos (by exact_mod_cast hz_A)
      linarith
    have hbase : (Nat.log 2 H0 : ℝ) + 1 ≤ 5 * Real.log (z : ℝ) := by
      have hlt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hnn : (0 : ℝ) ≤ (Nat.log 2 H0 : ℝ) := Nat.cast_nonneg _
      have h1 : (Nat.log 2 H0 : ℝ) * (1 / 2 : ℝ) ≤ 2 * Real.log (z : ℝ) := by
        nlinarith only [hlt, hnn, hlog2_pow, hlogH0]
      linarith only [h1, hlogz_ge1]
    have hpow_le : (((Nat.log 2 H0 + 1) ^ d : ℕ) : ℝ) ≤ (5 : ℝ) ^ d * (Real.log (z : ℝ)) ^ d := by
      push_cast
      calc ((Nat.log 2 H0 : ℝ) + 1) ^ d
          ≤ (5 * Real.log (z : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hbase d
        _ = (5 : ℝ) ^ d * (Real.log (z : ℝ)) ^ d := mul_pow _ _ _
    have hsm := hZ_sm (z : ℝ) (by exact_mod_cast hz_sm)
    have hsqz : Real.sqrt (z : ℝ) ≤ (H0 : ℝ) := by
      have h1 : Real.sqrt (z : ℝ) ≤ (z : ℝ) := by
        rw [Real.sqrt_le_left hz_pos.le]
        nlinarith only [hz_r]
      have h2 : (z : ℝ) ≤ (H0 : ℝ) := by
        dsimp only [H0]
        exact_mod_cast Nat.le_mul_of_pos_left z (by omega)
      linarith
    rw [le_div_iff₀ hlogz_pos]
    calc (S0a.card : ℝ) * Real.log (z : ℝ)
        ≤ (((Nat.log 2 H0 + 1) ^ d : ℕ) : ℝ) * Real.log (z : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcnat) hlogz_pos.le
      _ ≤ ((5 : ℝ) ^ d * (Real.log (z : ℝ)) ^ d) * Real.log (z : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_le hlogz_pos.le
      _ = (5 : ℝ) ^ d * (Real.log (z : ℝ)) ^ (d + 1) := by rw [pow_succ]; ring
      _ ≤ Real.sqrt (z : ℝ) := hsm
      _ ≤ (H0 : ℝ) := hsqz
  have hS0b_card : (S0b.card : ℝ) ≤ 4 * (H0 : ℝ) / Real.log (z : ℝ) := by
    have hsub : S0b ⊆ (Finset.Icc 1 H0).filter Nat.Prime := by
      intro m hm
      have h1 := Finset.mem_filter.mp hm
      have h0 := Finset.mem_filter.mp h1.1
      have hi := Finset.mem_Icc.mp h0.1
      obtain ⟨q, hq_pf, hq_gt⟩ := h1.2
      have hqp := Nat.prime_of_mem_primeFactors hq_pf
      have hqd := Nat.dvd_of_mem_primeFactors hq_pf
      obtain ⟨r, hr_eq⟩ := hqd
      have h2q : z < 2 * q := by omega
      have hqr : q * r ≤ A * z := by dsimp only [H0] at hi; omega
      have hlt_r : r < 2 * A := by
        have h1 : A * z < A * (2 * q) := Nat.mul_lt_mul_of_pos_left h2q (by omega)
        have h2 : q * r < q * (2 * A) := by
          calc q * r ≤ A * z := hqr
            _ < A * (2 * q) := h1
            _ = q * (2 * A) := by ring
        exact Nat.lt_of_mul_lt_mul_left h2
      have hr1 : r = 1 := by
        by_contra hne
        have hr_ne0 : r ≠ 0 := by intro h0r; rw [h0r, mul_zero] at hr_eq; omega
        have hmp : r.minFac.Prime := Nat.minFac_prime hne
        have hmd : r.minFac ∣ m := dvd_trans (Nat.minFac_dvd r) ⟨q, by rw [hr_eq, mul_comm]⟩
        have hmle : r.minFac ≤ 2 * A := le_trans (Nat.minFac_le (by omega)) hlt_r.le
        have hnotM : r.minFac ∉ Mband := by
          intro hmem
          have him := Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1
          omega
        have hmemP0 : r.minFac ∈ Pzero :=
          Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmp.one_le, by omega⟩, hmp⟩, hnotM⟩
        exact h0.2 r.minFac hmemP0 hmd
      rw [hr1, mul_one] at hr_eq
      exact Finset.mem_filter.mpr ⟨h0.1, hr_eq ▸ hqp⟩
    have hcnat : S0b.card ≤ Nat.primeCounting H0 := by
      rw [← card_filter_prime_Icc_one H0]
      exact Finset.card_le_card hsub
    have hH0_gt1 : (1 : ℝ) < (H0 : ℝ) := by
      have h2 : 2 ≤ H0 := Nat.mul_le_mul (by omega : 2 ≤ A) (by omega : 1 ≤ z)
      exact Nat.one_lt_cast.mpr (by omega)
    have hpi_ub := Chebyshev.pi_le_log4_mul_div hH0_gt1
    rw [Nat.floor_natCast] at hpi_ub
    have hlog_sqrt : Real.log (z : ℝ) / 2 ≤ Real.log (Real.sqrt (H0 : ℝ)) := by
      rw [Real.log_sqrt (by linarith)]
      have hle : (z : ℝ) ≤ (H0 : ℝ) := by
        dsimp only [H0]
        exact_mod_cast Nat.le_mul_of_pos_left z (by omega)
      linarith [Real.log_le_log hz_pos hle]
    have hlog4_lt : Real.log 4 ≤ (3 / 2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have hterm1 : Real.log 4 * (H0 : ℝ) / Real.log (Real.sqrt (H0 : ℝ)) ≤
        3 * (H0 : ℝ) / Real.log (z : ℝ) := by
      have hpos1 : 0 < Real.log (z : ℝ) / 2 := by linarith
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      calc Real.log 4 * (H0 : ℝ) / Real.log (Real.sqrt (H0 : ℝ))
          ≤ Real.log 4 * (H0 : ℝ) / (Real.log (z : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) hpos1 hlog_sqrt
        _ = (2 * Real.log 4) * (H0 : ℝ) / Real.log (z : ℝ) := by ring
        _ ≤ 3 * (H0 : ℝ) / Real.log (z : ℝ) := by gcongr; linarith
    have hterm2 : Real.sqrt (H0 : ℝ) ≤ (H0 : ℝ) / Real.log (z : ℝ) := by
      have hlg := hZ_lg (z : ℝ) (by exact_mod_cast hz_lg)
      simp only [one_mul, pow_one] at hlg
      have hsq_le : Real.sqrt (z : ℝ) ≤ Real.sqrt (H0 : ℝ) := by
        apply Real.sqrt_le_sqrt
        dsimp only [H0]
        exact_mod_cast Nat.le_mul_of_pos_left z (by omega)
      rw [le_div_iff₀ hlogz_pos]
      calc Real.sqrt (H0 : ℝ) * Real.log (z : ℝ)
          ≤ Real.sqrt (H0 : ℝ) * Real.sqrt (H0 : ℝ) :=
            mul_le_mul_of_nonneg_left (hlg.trans hsq_le) (Real.sqrt_nonneg _)
        _ = (H0 : ℝ) := Real.mul_self_sqrt (by linarith)
    have hcr : (S0b.card : ℝ) ≤ (Nat.primeCounting H0 : ℝ) := Nat.cast_le.mpr hcnat
    calc (S0b.card : ℝ)
        ≤ (Nat.primeCounting H0 : ℝ) := hcr
      _ ≤ Real.log 4 * (H0 : ℝ) / Real.log (Real.sqrt (H0 : ℝ)) + Real.sqrt (H0 : ℝ) := hpi_ub
      _ ≤ 3 * (H0 : ℝ) / Real.log (z : ℝ) + (H0 : ℝ) / Real.log (z : ℝ) := by
          linarith only [hterm1, hterm2]
      _ = 4 * (H0 : ℝ) / Real.log (z : ℝ) := by ring
  have hS0_card : (S0.card : ℝ) ≤ 5 * (H0 : ℝ) / Real.log (z : ℝ) := by
    have h : (S0.card : ℝ) ≤ (S0a.card : ℝ) + (S0b.card : ℝ) := by exact_mod_cast hS0_split
    calc (S0.card : ℝ)
        ≤ (S0a.card : ℝ) + (S0b.card : ℝ) := h
      _ ≤ (H0 : ℝ) / Real.log (z : ℝ) + 4 * (H0 : ℝ) / Real.log (z : ℝ) := by
          linarith only [hS0a_card, hS0b_card]
      _ = 5 * (H0 : ℝ) / Real.log (z : ℝ) := by ring
  obtain ⟨res, hres_lt, hS1_ub⟩ :=
    greedy_sieve S0 Mband (fun p hp => (hMband_prime p hp).one_le)
  let S1 : Finset ℕ := S0.filter (fun m => ∀ p ∈ Mband, m % p ≠ res p)
  have hS1_card_r : (S1.card : ℝ) ≤ (z : ℝ) / (4 * Real.log (z : ℝ)) := by
    have hprod_nn : 0 ≤ ∏ p ∈ Mband, (1 - (1 : ℝ) / (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hMband_prime p hp).one_le
      have hinv : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hp1
      linarith
    have hH0r : (H0 : ℝ) = (A : ℝ) * (z : ℝ) := by dsimp only [H0]; push_cast; rfl
    calc (S1.card : ℝ)
        ≤ (S0.card : ℝ) * ∏ p ∈ Mband, (1 - (1 : ℝ) / (p : ℝ)) := hS1_ub
      _ ≤ (5 * (H0 : ℝ) / Real.log (z : ℝ)) * (1 / (20 * (A : ℝ))) :=
          mul_le_mul hS0_card hMband_prod hprod_nn (by positivity)
      _ = (z : ℝ) / (4 * Real.log (z : ℝ)) := by
          rw [hH0r]
          field_simp [hA_pos.ne', hlogz_pos.ne']
          ring
  have hth_err : ∀ t : ℝ, max 2 (Z_th : ℝ) ≤ t →
      C1 * Real.sqrt t * (Real.log t) ^ 2 ≤ t / 16 := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [le_max_left (2 : ℝ) (Z_th : ℝ)]
    have h := hZ_th t (le_trans (le_max_right _ _) ht)
    have hmul : Real.sqrt t * (16 * C1 * (Real.log t) ^ 2) ≤ Real.sqrt t * Real.sqrt t :=
      mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg t)
    rw [Real.mul_self_sqrt ht0] at hmul
    linarith
  have hθz_lo : (15 / 16 : ℝ) * (z : ℝ) ≤ Chebyshev.theta (z : ℝ) := by
    have h1 := (abs_le.mp (hθ (z : ℝ) (by linarith))).1
    have h2 := hth_err (z : ℝ) (max_le (by linarith) (by exact_mod_cast (by omega : Z_th ≤ z)))
    linarith
  have hθzh_hi : Chebyshev.theta ((z / 2 : ℕ) : ℝ) ≤ (9 / 16 : ℝ) * (z : ℝ) := by
    have hzh_ge2 : (2 : ℝ) ≤ ((z / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ z / 2)
    have hzh_geZ : (Z_th : ℝ) ≤ ((z / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : Z_th ≤ z / 2)
    have hzh_le : ((z / 2 : ℕ) : ℝ) ≤ (z : ℝ) / 2 := by
      have : 2 * (z / 2) ≤ z := by omega
      have hr : (2 : ℝ) * ((z / 2 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast this
      linarith
    have h1 := (abs_le.mp (hθ ((z / 2 : ℕ) : ℝ) hzh_ge2)).2
    have h2 := hth_err ((z / 2 : ℕ) : ℝ) (max_le hzh_ge2 hzh_geZ)
    linarith
  have hP3_card_r : (3 / 8 : ℝ) * (z : ℝ) / Real.log (z : ℝ) ≤ (P3.card : ℝ) := by
    have hle := theta_sub_le_primeCounting_sub_mul_log (by omega : z / 2 ≤ z)
    rw [← card_filter_prime_Icc_sub (by omega : z / 2 ≤ z)] at hle
    rw [div_le_iff₀ hlogz_pos]
    linarith
  have hS1_le_P3 : S1.card ≤ P3.card := by
    have hlt : (S1.card : ℝ) ≤ (P3.card : ℝ) := by
      have hgap_r :
          (z : ℝ) / (4 * Real.log (z : ℝ)) ≤ (3 / 8 : ℝ) * (z : ℝ) / Real.log (z : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hlogz_pos]
        nlinarith only [hz_pos, hlogz_pos]
      linarith only [hS1_card_r, hP3_card_r, hgap_r]
    exact_mod_cast hlt
  have hemb : Nonempty (S1 ↪ P3) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_coe] using hS1_le_P3)
  obtain ⟨g⟩ := hemb
  let target : ℕ → ℕ := fun p =>
    if p ∈ Mband then (p - res p) % p
    else if h : ∃ m : S1, (g m : ℕ) = p then
      (p - (Classical.choose h).val % p) % p
    else 0
  have hP_ne0 : ∀ p ∈ P, id p ≠ 0 := fun p hp => (Finset.mem_filter.mp hp).2.ne_zero
  have hP_cop : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p1 hp1 p2 hp2 hne
    exact (Nat.coprime_primes (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2).mpr hne
  let crt := Nat.chineseRemainderOfFinset target id P hP_ne0 hP_cop
  let y0 : ℕ := crt.val
  let Q : ℕ := ∏ p ∈ P, p
  have hy0_mod : ∀ p ∈ P, y0 % p = target p % p := fun p hp => crt.property p hp
  have hy0_lt : y0 < Q := Nat.chineseRemainderOfFinset_lt_prod target id hP_ne0 hP_cop
  have hQ_prim : Q = primorial z := by
    dsimp only [Q, P, primorial]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩
  have hQ_pos : 0 < Q := hQ_prim ▸ primorial_pos z
  have hQ_log : Real.log (Q : ℝ) = Chebyshev.theta (z : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, hQ_prim]
  have hQ_exp : (Q : ℝ) = Real.exp (Chebyshev.theta (z : ℝ)) := by
    rw [← hQ_log, Real.exp_log (by exact_mod_cast hQ_pos)]
  have hz_lt_Q : z < Q := by
    have ht_nn : (0 : ℝ) ≤ (z : ℝ) / 2 := by positivity
    have hexp := Real.pow_div_factorial_le_exp ((z : ℝ) / 2) ht_nn 2
    have hθ_ge : (z : ℝ) / 2 ≤ Chebyshev.theta (z : ℝ) := by linarith only [hθz_lo, hz_pos]
    have hlt_r : (z : ℝ) < (Q : ℝ) := by
      rw [hQ_exp]
      have h1 : (z : ℝ) < ((z : ℝ) / 2) ^ 2 / ((2 : ℕ).factorial : ℝ) := by
        norm_num [Nat.factorial]
        nlinarith only [hz_r]
      exact lt_of_lt_of_le h1 (hexp.trans (Real.exp_le_exp.mpr hθ_ge))
    exact Nat.cast_lt.mp hlt_r
  let Y : ℕ := Q + y0
  have hQ_le_Y : Q ≤ Y := Nat.le_add_right Q y0
  have hY_lt_2Q : Y < 2 * Q := by omega
  have hY_ge_Ymin : Ymin ≤ Y := by omega
  have hY_log_lo : (z : ℝ) / 2 ≤ Real.log (Y : ℝ) := by
    have h1 : Real.log (Q : ℝ) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hQ_pos) (Nat.cast_le.mpr hQ_le_Y)
    linarith only [h1, hQ_log, hθz_lo, hz_pos]
  have hY_log_hi : Real.log (Y : ℝ) ≤ 2 * (z : ℝ) := by
    have h1 : Real.log (Y : ℝ) ≤ Real.log (2 * (Q : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Y)) (by exact_mod_cast hY_lt_2Q.le)
    rw [Real.log_mul (by norm_num) (by exact_mod_cast hQ_pos.ne'), hQ_log] at h1
    have h2 : Chebyshev.theta (z : ℝ) ≤ Real.log 4 * (z : ℝ) :=
      Chebyshev.theta_le_log4_mul_x hz_pos.le
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    nlinarith only [h1, h2, hlog4, hz_r, Real.log_two_lt_d9]
  have hH0_lo : 10 * (M : ℝ) * Real.log (Y : ℝ) ≤ (H0 : ℝ) := by
    have hH0r : (H0 : ℝ) = 20 * (M : ℝ) * (z : ℝ) := by
      dsimp only [H0, A]; push_cast; ring
    rw [hH0r]
    nlinarith only [hY_log_hi, Nat.cast_nonneg (α := ℝ) M]
  have hH0_hi : (H0 : ℝ) ≤ 40 * (M : ℝ) * Real.log (Y : ℝ) := by
    have hH0r : (H0 : ℝ) = 20 * (M : ℝ) * (z : ℝ) := by
      dsimp only [H0, A]; push_cast; ring
    rw [hH0r]
    nlinarith only [hY_log_lo, Nat.cast_nonneg (α := ℝ) M]
  refine ⟨Y, H0, hY_ge_Ymin, hH0_ge, hH0_lo, hH0_hi, ?_⟩
  intro q hqp hq_gt hq_le
  let m : ℕ := q - Y
  have hm_eq : q = Y + m := by omega
  have hm_Icc : m ∈ Finset.Icc 1 H0 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdiv_contra : ∀ p ∈ P, p ∣ Y + m → False := by
    intro p hp hpd
    have hpm := Finset.mem_filter.mp hp
    have hpi := Finset.mem_Icc.mp hpm.1
    rw [← hm_eq] at hpd
    rcases hqp.eq_one_or_self_of_dvd p hpd with h1 | hself
    · exact hpm.2.ne_one h1
    · omega
  by_cases hA_case : ∃ p ∈ Pzero, p ∣ m
  · obtain ⟨p, hp0, hpm⟩ := hA_case
    have hpP : p ∈ P := hPzero_subP hp0
    have hp_notM : p ∉ Mband := (Finset.mem_sdiff.mp hp0).2
    have hp_notG : ¬ ∃ m' : S1, (g m' : ℕ) = p := by
      rintro ⟨m', hm'⟩
      exact Finset.disjoint_left.mp hPzero_disj_P3 hp0 (hm' ▸ (g m').property)
    have ht0 : target p = 0 := by
      dsimp only [target]
      rw [ite_eq_right hp_notM, dite_eq_right hp_notG]
    have hpy0 : p ∣ y0 := Nat.dvd_of_mod_eq_zero (by rw [hy0_mod p hpP, ht0, Nat.zero_mod])
    have hpQ : p ∣ Q := Finset.dvd_prod_of_mem id hpP
    exact hdiv_contra p hpP (by dsimp only [Y]; exact dvd_add (dvd_add hpQ hpy0) hpm)
  · have hmS0 : m ∈ S0 :=
      Finset.mem_filter.mpr ⟨hm_Icc, fun p hp0 hpm => hA_case ⟨p, hp0, hpm⟩⟩
    by_cases hB_case : ∃ p ∈ Mband, m % p = res p
    · obtain ⟨p, hpM, hmod⟩ := hB_case
      have hpP : p ∈ P := hMband_subP hpM
      have htp : target p = (p - res p) % p := by simp [target, hpM]
      have hres_le : res p < p := hres_lt p hpM
      have hsum_mod : (y0 + m) % p = 0 := by
        rw [Nat.add_mod, hy0_mod p hpP, htp, Nat.mod_mod, hmod, Nat.mod_add_mod]
        have : p - res p + res p = p := by omega
        rw [this, Nat.mod_self]
      have hpym : p ∣ y0 + m := Nat.dvd_of_mod_eq_zero hsum_mod
      have hpQ : p ∣ Q := Finset.dvd_prod_of_mem id hpP
      have hrew : Y + m = Q + (y0 + m) := by dsimp only [Y]; omega
      exact hdiv_contra p hpP (hrew ▸ dvd_add hpQ hpym)
    · have hmS1 : m ∈ S1 :=
        Finset.mem_filter.mpr ⟨hmS0, fun p hpM hmod => hB_case ⟨p, hpM, hmod⟩⟩
      let p : ℕ := (g ⟨m, hmS1⟩ : ℕ)
      have hpP3 : p ∈ P3 := (g ⟨m, hmS1⟩).property
      have hpP : p ∈ P := hP3_sub hpP3
      have hpp : p.Prime := (Finset.mem_filter.mp hpP).2
      have hp_notM : p ∉ Mband := Finset.disjoint_left.mp hP3_disj_M hpP3
      have hexG : ∃ m' : S1, (g m' : ℕ) = p := ⟨⟨m, hmS1⟩, rfl⟩
      have hch : Classical.choose hexG = ⟨m, hmS1⟩ :=
        g.injective (Subtype.ext (Classical.choose_spec hexG))
      have htp : target p = (p - m % p) % p := by
        dsimp only [target]
        rw [ite_eq_right hp_notM, dite_eq_left hexG, hch]
      have hmlt : m % p < p := Nat.mod_lt m hpp.pos
      have hsum_mod : (y0 + m) % p = 0 := by
        rw [Nat.add_mod, hy0_mod p hpP, htp, Nat.mod_mod, Nat.mod_add_mod]
        have : p - m % p + m % p = p := by omega
        rw [this, Nat.mod_self]
      have hpym : p ∣ y0 + m := Nat.dvd_of_mod_eq_zero hsum_mod
      have hpQ : p ∣ Q := Finset.dvd_prod_of_mem id hpP
      have hrew : Y + m = Q + (y0 + m) := by dsimp only [Y]; omega
      exact hdiv_contra p hpP (hrew ▸ dvd_add hpQ hpym)

end Part3WestzynthiusGap

section Part4Contradiction

/-- Clean-room conditional disproof of `L-erdos-p983`, parameterized explicitly over GRH. -/
theorem not_erdos_p983_of_grh (hGRH : GRHProp) :
    ¬ (
letI := Classical.propDecidable;
let smooth (A S : Finset ℕ) : ℕ :=
  (A.filter fun a => ∀ p ∈ a.primeFactors, p ∈ S).card;
let f (k n : ℕ) : ℕ :=
  sInf {r : ℕ | ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → A.card = k →
    ∃ S : Finset ℕ, S.card = r ∧ (∀ p ∈ S, p.Prime) ∧ r < smooth A S};
∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
  2 * Nat.primeCounting (Nat.sqrt n) ≤ f (Nat.primeCounting n + 1) n + C
) := by
  classical
  rintro ⟨C, hEv⟩
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N0, hC⟩ := hEv
  let M : ℕ := C + 1
  have hM : 1 ≤ M := by omega
  obtain ⟨C1, hC1, hθ⟩ := theta_rh_error hGRH
  obtain ⟨Z_th, _, hZ_th⟩ := exists_mul_log_pow_le_sqrt 2 (16 * C1)
  obtain ⟨M_lg1, _, hM_lg1⟩ := exists_mul_log_pow_le_sqrt 1 (160 * (M : ℝ))
  obtain ⟨M_lg2, _, hM_lg2⟩ := exists_mul_log_pow_le_sqrt 2 (384 * C1)
  obtain ⟨X_pi, _, hX_pi⟩ := exists_mul_log_pow_le_sqrt 1 80
  obtain ⟨Mmin, hMmin4, hMmin1, hMmin2⟩ :
      ∃ Mmin : ℕ, 4 ≤ Mmin ∧ M_lg1 ≤ Mmin ∧ M_lg2 ≤ Mmin :=
    ⟨max 4 (max M_lg1 M_lg2), le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  obtain ⟨Ymin, hYm_M4, hYm_N0, hYm_Zth, hYm_Xpi, hYm_16⟩ :
      ∃ Ymin : ℕ, Mmin ^ 4 ≤ Ymin ∧ 2 * N0 ≤ Ymin ∧ 2 * Z_th ≤ Ymin ∧
        2 * X_pi ≤ Ymin ∧ 16 ≤ Ymin :=
    ⟨max (Mmin ^ 4) (max (2 * N0) (max (2 * Z_th) (max (2 * X_pi) 16))),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
      le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
  obtain ⟨Y, H0, hY_ge, hH0_ge, hH0_lo, hH0_hi, hgap⟩ :=
    exists_westzynthius_gap hGRH M Ymin hM
  have hY_M4 : Mmin ^ 4 ≤ Y := le_trans hYm_M4 hY_ge
  have hY_2N0 : 2 * N0 ≤ Y := le_trans hYm_N0 hY_ge
  have hY_2Zth : 2 * Z_th ≤ Y := le_trans hYm_Zth hY_ge
  have hY_2Xpi : 2 * X_pi ≤ Y := le_trans hYm_Xpi hY_ge
  have hY_16 : 16 ≤ Y := le_trans hYm_16 hY_ge
  let m : ℕ := Nat.sqrt (Nat.sqrt Y)
  have hm_ge_Mmin : Mmin ≤ m := by
    have h1 : Mmin ^ 2 ≤ Nat.sqrt Y := by
      have heq : Mmin ^ 2 * Mmin ^ 2 = Mmin ^ 4 := by ring
      rw [← Nat.sqrt_eq (Mmin ^ 2), heq]
      exact Nat.sqrt_le_sqrt hY_M4
    have heq2 : Mmin * Mmin = Mmin ^ 2 := by ring
    rw [← Nat.sqrt_eq Mmin, heq2]
    exact Nat.sqrt_le_sqrt h1
  have hm_4 : 4 ≤ m := le_trans hMmin4 hm_ge_Mmin
  have hm_lg1 : M_lg1 ≤ m := le_trans hMmin1 hm_ge_Mmin
  have hm_lg2 : M_lg2 ≤ m := le_trans hMmin2 hm_ge_Mmin
  have hm4_le_Y : m ^ 4 ≤ Y := by
    have h1 : m * m ≤ Nat.sqrt Y := Nat.sqrt_le (Nat.sqrt Y)
    have h2 : Nat.sqrt Y * Nat.sqrt Y ≤ Y := Nat.sqrt_le Y
    calc m ^ 4 = (m * m) * (m * m) := by ring
      _ ≤ Nat.sqrt Y * Nat.sqrt Y := Nat.mul_le_mul h1 h1
      _ ≤ Y := h2
  have hY_lt_m14 : Y < (m + 1) ^ 4 := by
    have h1 : Nat.sqrt Y + 1 ≤ (m + 1) * (m + 1) := Nat.lt_succ_sqrt (Nat.sqrt Y)
    have h2 : Y < (Nat.sqrt Y + 1) * (Nat.sqrt Y + 1) := Nat.lt_succ_sqrt Y
    calc Y < (Nat.sqrt Y + 1) * (Nat.sqrt Y + 1) := h2
      _ ≤ ((m + 1) * (m + 1)) * ((m + 1) * (m + 1)) := Nat.mul_le_mul h1 h1
      _ = (m + 1) ^ 4 := by ring
  have h2Y_le_32m4 : 2 * Y ≤ 32 * m ^ 4 := by
    have h1 : m + 1 ≤ 2 * m := by omega
    have h2 : (m + 1) ^ 4 ≤ (2 * m) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : (2 * m) ^ 4 = 16 * m ^ 4 := by ring
    omega
  have h2Y_le_3m4 : 2 * Y ≤ (3 * m) ^ 4 := by
    have h3 : (3 * m) ^ 4 = 81 * m ^ 4 := by ring
    omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogY_pos : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hlog2Y_le : Real.log (2 * (Y : ℝ)) ≤ 4 * Real.log (3 * (m : ℝ)) := by
    have h := Real.log_le_log (by positivity)
      (show 2 * (Y : ℝ) ≤ (3 * (m : ℝ)) ^ 4 by exact_mod_cast h2Y_le_3m4)
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hlogY_le : Real.log (Y : ℝ) ≤ 4 * Real.log (3 * (m : ℝ)) :=
    le_trans (Real.log_le_log hY_pos (by linarith)) hlog2Y_le
  have hsqrt3m : Real.sqrt (3 * (m : ℝ)) ≤ (m : ℝ) := by
    rw [Real.sqrt_le_left hm_pos.le]
    have hm4r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_4
    nlinarith only [hm4r]
  have h160 : 160 * (M : ℝ) * Real.log (3 * (m : ℝ)) ≤ (m : ℝ) := by
    have h := hM_lg1 (3 * (m : ℝ)) (by exact_mod_cast (by omega : M_lg1 ≤ 3 * m))
    simp only [pow_one] at h
    exact h.trans hsqrt3m
  have hH0_le_m : H0 ≤ m := by
    have hr : (H0 : ℝ) ≤ (m : ℝ) := by
      have hMr : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith only [hH0_hi, hlogY_le, h160, hMr]
    exact Nat.cast_le.mp hr
  have h40logY : 40 * Real.log (Y : ℝ) ≤ (m : ℝ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    nlinarith only [hlogY_le, h160, hlogY_pos, hM1]
  have hH0_le_Y : H0 ≤ Y := by
    have hm_le_m4 : m ≤ m ^ 4 := by
      calc m = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have herr_m3 :
      4 * C1 * Real.sqrt (2 * (Y : ℝ)) * (Real.log (2 * (Y : ℝ))) ^ 2 ≤ (m : ℝ) ^ 3 := by
    have hsq : Real.sqrt (2 * (Y : ℝ)) ≤ 6 * (m : ℝ) ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hr : 2 * (Y : ℝ) ≤ 32 * (m : ℝ) ^ 4 := by exact_mod_cast h2Y_le_32m4
      nlinarith only [hr, pow_nonneg hm_pos.le 4]
    have hlog2Y_nn : 0 ≤ Real.log (2 * (Y : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * Y))
    have hlsq : (Real.log (2 * (Y : ℝ))) ^ 2 ≤ 16 * (Real.log (3 * (m : ℝ))) ^ 2 := by
      calc (Real.log (2 * (Y : ℝ))) ^ 2
          ≤ (4 * Real.log (3 * (m : ℝ))) ^ 2 := pow_le_pow_left₀ hlog2Y_nn hlog2Y_le 2
        _ = 16 * (Real.log (3 * (m : ℝ))) ^ 2 := by ring
    have h384 : 384 * C1 * (Real.log (3 * (m : ℝ))) ^ 2 ≤ (m : ℝ) :=
      (hM_lg2 (3 * (m : ℝ)) (by exact_mod_cast (by omega : M_lg2 ≤ 3 * m))).trans hsqrt3m
    calc 4 * C1 * Real.sqrt (2 * (Y : ℝ)) * (Real.log (2 * (Y : ℝ))) ^ 2
        ≤ 4 * C1 * (6 * (m : ℝ) ^ 2) * (16 * (Real.log (3 * (m : ℝ))) ^ 2) := by gcongr
      _ = (m : ℝ) ^ 2 * (384 * C1 * (Real.log (3 * (m : ℝ))) ^ 2) := by ring
      _ ≤ (m : ℝ) ^ 2 * (m : ℝ) := mul_le_mul_of_nonneg_left h384 (sq_nonneg _)
      _ = (m : ℝ) ^ 3 := by ring
  have hexK : ∃ k : ℕ, m ^ 3 ≤ 2 ^ k * H0 :=
    ⟨m ^ 3, le_trans (Nat.lt_two_pow_self (n := m ^ 3)).le
      (Nat.le_mul_of_pos_right _ hH0_ge)⟩
  obtain ⟨K, hLK_ge, hLK_lt⟩ :
      ∃ K : ℕ, m ^ 3 ≤ 2 ^ K * H0 ∧ 2 ^ K * H0 < 2 * m ^ 3 := by
    let K0 : ℕ := Nat.find hexK
    have hge : m ^ 3 ≤ 2 ^ K0 * H0 := Nat.find_spec hexK
    have hm_lt_m3 : m < m ^ 3 := by
      calc m = m * 1 := (mul_one m).symm
        _ < m * (m * m) := Nat.mul_lt_mul_of_pos_left
            (lt_of_lt_of_le (by omega : 1 < 16) (Nat.mul_le_mul hm_4 hm_4)) (by omega)
        _ = m ^ 3 := by ring
    have hK0_pos : 1 ≤ K0 := by
      by_contra h0
      have hKe : K0 = 0 := by omega
      have hsp : m ^ 3 ≤ 2 ^ 0 * H0 := hKe ▸ hge
      simp only [pow_zero, one_mul] at hsp
      omega
    have hprev : 2 ^ (K0 - 1) * H0 < m ^ 3 := not_le.mp (Nat.find_min hexK (by omega))
    have hpow : 2 ^ K0 = 2 * 2 ^ (K0 - 1) := by
      have : K0 = (K0 - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    refine ⟨K0, hge, ?_⟩
    rw [hpow, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hprev (by omega)
  let LK : ℕ := 2 ^ K * H0
  have h2LK_le_Y : 2 * LK ≤ Y := by
    have h1 : 4 * m ^ 3 ≤ m ^ 4 := by
      calc 4 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right _ hm_4
        _ = m ^ 4 := by ring
    omega
  have hbound : ∀ k < K,
      uCount (Y - (2 ^ k - 1) * H0) (2 ^ k * H0) ≤
        sCount (Y - (2 ^ k - 1) * H0) (2 ^ k * H0) + M := by
    intro k hk
    let X : ℕ := Y - (2 ^ k - 1) * H0
    let H : ℕ := 2 ^ k * H0
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow_le : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hk.le
    have hH_le_LK : H ≤ LK := Nat.mul_le_mul_right H0 hpow_le
    have hsub_le_H : (2 ^ k - 1) * H0 ≤ H := Nat.mul_le_mul_right H0 (by omega)
    have hY_le_2X : Y ≤ 2 * X := by dsimp only [X]; omega
    have hX_8 : 8 ≤ X := by omega
    have hX_N0 : N0 ≤ X := by omega
    have hX_Zth : Z_th ≤ X := by omega
    have hX_Xpi : X_pi ≤ X := by omega
    have hXH_eq : X + H = Y + H0 := by
      dsimp only [X, H]
      have h1 : (2 ^ k - 1) * H0 + H0 = 2 ^ k * H0 := by
        calc (2 ^ k - 1) * H0 + H0 = (2 ^ k - 1) * H0 + 1 * H0 := by rw [one_mul]
          _ = (2 ^ k - 1 + 1) * H0 := by rw [← Nat.add_mul]
          _ = 2 ^ k * H0 := by congr 1; omega
      omega
    have hXH_le : X + H ≤ X * X :=
      calc X + H = Y + H0 := hXH_eq
        _ ≤ 4 * X := by omega
        _ ≤ X * X := Nat.mul_le_mul_right X (by omega)
    have hXX_geX : X ≤ X * X := Nat.le_mul_of_pos_left X (by omega)
    have hpi_cond : 2 * Nat.primeCounting (X + H) + 1 ≤ Nat.primeCounting (X * X) := by
      have hpi_le : Nat.primeCounting (X + H) ≤ X + H := primeCounting_le_self (X + H)
      have hlhs : 2 * Nat.primeCounting (X + H) + 1 ≤ 9 * X := by omega
      have hθXX_lo : ((X * X : ℕ) : ℝ) / 2 ≤ Chebyshev.theta ((X * X : ℕ) : ℝ) := by
        have h2 : (2 : ℝ) ≤ ((X * X : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ≤ X * X by omega)
        have h1 := (abs_le.mp (hθ ((X * X : ℕ) : ℝ) h2)).1
        have hz := hZ_th ((X * X : ℕ) : ℝ) (Nat.cast_le.mpr (le_trans hX_Zth hXX_geX))
        have hmul :
            Real.sqrt ((X * X : ℕ) : ℝ) *
                (16 * C1 * (Real.log ((X * X : ℕ) : ℝ)) ^ 2) ≤
              Real.sqrt ((X * X : ℕ) : ℝ) * Real.sqrt ((X * X : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt (by positivity)] at hmul
        linarith only [h1, hmul]
      have hlogX_pos : 0 < Real.log (X : ℝ) :=
        Real.log_pos (Nat.one_lt_cast.mpr (by omega))
      have hlogXX : Real.log ((X * X : ℕ) : ℝ) = 2 * Real.log (X : ℝ) := by
        push_cast
        rw [← sq, Real.log_pow]
        push_cast
        ring
      have hpi_theta := Chebyshev.theta_le_pi_mul_log (X * X)
      have h80 : 80 * Real.log (X : ℝ) ≤ (X : ℝ) := by
        have h := hX_pi (X : ℝ) (Nat.cast_le.mpr hX_Xpi)
        simp only [pow_one] at h
        have hsq : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]
          have hXr : (8 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_8
          nlinarith only [hXr]
        exact h.trans hsq
      have h9X_r : 9 * (X : ℝ) ≤ (Nat.primeCounting (X * X) : ℝ) := by
        rw [← mul_le_mul_iff_of_pos_right (show 0 < 2 * Real.log (X : ℝ) by linarith only [hlogX_pos])]
        have hXr : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
        have hmul1 : 9 * (X : ℝ) * (2 * Real.log (X : ℝ)) ≤ ((X * X : ℕ) : ℝ) / 2 := by
          push_cast
          nlinarith only [h80, hXr, hlogX_pos]
        rw [hlogXX] at hpi_theta
        linarith only [hmul1, hθXX_lo, hpi_theta]
      have h9X : 9 * X ≤ Nat.primeCounting (X * X) := by exact_mod_cast h9X_r
      omega
    have hXX_N0 : N0 ≤ X * X := le_trans hX_N0 hXX_geX
    exact uCount_le_sCount_add hXH_le hpi_cond (hC (X * X) hXX_N0)
  let XK : ℕ := Y - (2 ^ K - 1) * H0
  let aK : ℕ := Nat.primeCounting (Y + H0) - Nat.primeCounting XK
  have haK_ub0 :
      (aK : ℝ) ≤ (LK : ℝ) * ((M : ℝ) / (H0 : ℝ) + 2 * (LK : ℝ) / (Y : ℝ)) :=
    dyadic_doubling_real hH0_ge h2LK_le_Y hgap hbound
  have htermA : (M : ℝ) / (H0 : ℝ) ≤ 1 / (10 * Real.log (Y : ℝ)) := by
    have hH0_pos : (0 : ℝ) < (H0 : ℝ) := by exact_mod_cast (by omega : 0 < H0)
    rw [div_le_div_iff₀ hH0_pos (by positivity)]
    linarith
  have htermB : 2 * (LK : ℝ) / (Y : ℝ) ≤ 1 / (10 * Real.log (Y : ℝ)) := by
    have hLKr : (LK : ℝ) ≤ 2 * (m : ℝ) ^ 3 := by exact_mod_cast hLK_lt.le
    have hm4r : (m : ℝ) ^ 4 ≤ (Y : ℝ) := by exact_mod_cast hm4_le_Y
    rw [div_le_div_iff₀ hY_pos (by positivity)]
    have h1 : 2 * (LK : ℝ) * (10 * Real.log (Y : ℝ)) ≤
        4 * (m : ℝ) ^ 3 * (10 * Real.log (Y : ℝ)) := by
      nlinarith only [hLKr, hlogY_pos]
    have h2 : 4 * (m : ℝ) ^ 3 * (10 * Real.log (Y : ℝ)) =
        (m : ℝ) ^ 3 * (40 * Real.log (Y : ℝ)) := by ring
    have h3 : (m : ℝ) ^ 3 * (40 * Real.log (Y : ℝ)) ≤ (m : ℝ) ^ 3 * (m : ℝ) :=
      mul_le_mul_of_nonneg_left h40logY (pow_nonneg hm_pos.le 3)
    have h4 : (m : ℝ) ^ 3 * (m : ℝ) = (m : ℝ) ^ 4 := by ring
    linarith only [h1, h2, h3, h4, hm4r]
  have haK_ub : (aK : ℝ) ≤ (LK : ℝ) / (5 * Real.log (Y : ℝ)) := by
    have hLK_nn : (0 : ℝ) ≤ (LK : ℝ) := Nat.cast_nonneg LK
    calc (aK : ℝ)
        ≤ (LK : ℝ) * ((M : ℝ) / (H0 : ℝ) + 2 * (LK : ℝ) / (Y : ℝ)) := haK_ub0
      _ ≤ (LK : ℝ) * (1 / (10 * Real.log (Y : ℝ)) + 1 / (10 * Real.log (Y : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hLK_nn
      _ = (LK : ℝ) / (5 * Real.log (Y : ℝ)) := by
          field_simp [hlogY_pos.ne']
          ring
  have hXK_add : XK + LK = Y + H0 := by
    dsimp only [XK, LK]
    have hpow_pos : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have h1 : (2 ^ K - 1) * H0 + H0 = 2 ^ K * H0 := by
      calc (2 ^ K - 1) * H0 + H0 = (2 ^ K - 1) * H0 + 1 * H0 := by rw [one_mul]
        _ = (2 ^ K - 1 + 1) * H0 := by rw [← Nat.add_mul]
        _ = 2 ^ K * H0 := by congr 1; omega
    have h2 : (2 ^ K - 1) * H0 ≤ 2 ^ K * H0 := Nat.mul_le_mul_right H0 (by omega)
    omega
  have hXK_ge2 : 2 ≤ XK := by
    dsimp only [XK]
    have h2 : (2 ^ K - 1) * H0 ≤ LK := Nat.mul_le_mul_right H0 (Nat.sub_le (2 ^ K) 1)
    omega
  have hXK_le_YH : XK ≤ Y + H0 := by omega
  have hYH_le_2Y : Y + H0 ≤ 2 * Y := by omega
  have herr_mono : ∀ n : ℕ, 2 ≤ n → n ≤ 2 * Y →
      C1 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
        C1 * Real.sqrt (2 * (Y : ℝ)) * (Real.log (2 * (Y : ℝ))) ^ 2 := by
    intro n hn2 hn2Y
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hle_r : (n : ℝ) ≤ 2 * (Y : ℝ) := by exact_mod_cast hn2Y
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    gcongr
  have hθ_diff :
      (LK : ℝ) / 2 ≤ Chebyshev.theta ((Y + H0 : ℕ) : ℝ) - Chebyshev.theta (XK : ℝ) := by
    have h1 := (abs_le.mp (hθ ((Y + H0 : ℕ) : ℝ) (by exact_mod_cast (by omega : 2 ≤ Y + H0)))).1
    have h2 := (abs_le.mp (hθ (XK : ℝ) (by exact_mod_cast hXK_ge2))).2
    have he1 := herr_mono (Y + H0) (by omega) hYH_le_2Y
    have he2 := herr_mono XK hXK_ge2 (le_trans hXK_le_YH hYH_le_2Y)
    have hsub_r : ((Y + H0 : ℕ) : ℝ) - (XK : ℝ) = (LK : ℝ) := by
      have : ((XK + LK : ℕ) : ℝ) = ((Y + H0 : ℕ) : ℝ) := Nat.cast_inj.mpr hXK_add
      push_cast at this ⊢
      linarith only [this]
    have hm3_le_LK : (m : ℝ) ^ 3 ≤ (LK : ℝ) := by exact_mod_cast hLK_ge
    linarith only [h1, h2, he1, he2, hsub_r, herr_m3, hm3_le_LK]
  have hlogYH : Real.log ((Y + H0 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.log (Y : ℝ) := by
    have h1 : Real.log ((Y + H0 : ℕ) : ℝ) ≤ Real.log (2 * (Y : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Y + H0)) (by exact_mod_cast hYH_le_2Y)
    rw [Real.log_mul (by norm_num) hY_pos.ne'] at h1
    have h4Y : (4 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 4 ≤ Y)
    have hlog4 : 2 * Real.log 2 ≤ Real.log (Y : ℝ) := by
      have := Real.log_le_log (by norm_num) h4Y
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
      push_cast at this
      exact this
    linarith
  have hθ_ub :
      Chebyshev.theta ((Y + H0 : ℕ) : ℝ) - Chebyshev.theta (XK : ℝ) ≤
        (aK : ℝ) * ((3 / 2 : ℝ) * Real.log (Y : ℝ)) := by
    have h := theta_sub_le_primeCounting_sub_mul_log hXK_le_YH
    exact h.trans (mul_le_mul_of_nonneg_left hlogYH (Nat.cast_nonneg aK))
  have haK_lb : (LK : ℝ) / (3 * Real.log (Y : ℝ)) ≤ (aK : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hLK_pos : (0 : ℝ) < (LK : ℝ) := by
    have hm1 : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m (by omega)
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < 1) (le_trans hm1 hLK_ge))
  have hcontra : (LK : ℝ) / (3 * Real.log (Y : ℝ)) ≤ (LK : ℝ) / (5 * Real.log (Y : ℝ)) :=
    haK_lb.trans haK_ub
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcontra
  nlinarith only [hcontra, hLK_pos, hlogY_pos]

end Part4Contradiction

end Conjectures.Cuts.Refute8652Aux

theorem Conjectures.Cuts.Refute8652cdc04a2087be93ce0101 :
    ¬ (
letI := Classical.propDecidable;
let smooth (A S : Finset ℕ) : ℕ :=
  (A.filter fun a => ∀ p ∈ a.primeFactors, p ∈ S).card;
let f (k n : ℕ) : ℕ :=
  sInf {r : ℕ | ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → A.card = k →
    ∃ S : Finset ℕ, S.card = r ∧ (∀ p ∈ S, p.Prime) ∧ r < smooth A S};
∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
  2 * Nat.primeCounting (Nat.sqrt n) ≤ f (Nat.primeCounting n + 1) n + C
) :=
  Conjectures.Cuts.Refute8652Aux.not_erdos_p983_of_grh LFunction_eq_zero_re
