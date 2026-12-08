import Conjectures.Erdos.P374.Arithmetic

/-!
CLEAN-ROOM PROOF COMPONENT FOR ERDOS PROBLEM 374 (GOOD SET R DENSITY, RANKIN SMOOTHNESS, TRANSFER).

ATTRIBUTION (CC BY 4.0):
MATHEMATICAL FRAMEWORK ADAPTED FROM FEDIR YUDIN,
SQUARE PRODUCTS OF FACTORIALS AND A CONJECTURE OF ERDOS AND GRAHAM,
ARXIV:2610.01899V1 (SUBMITTED 1 OCT 2026),
LICENSED UNDER CREATIVE COMMONS ATTRIBUTION 4.0 INTERNATIONAL (CC BY 4.0),
HTTPS://CREATIVECOMMONS.ORG/LICENSES/BY/4.0/ .
-/

namespace Conjectures.Erdos.P374Aux

open Finset Real
open scoped BigOperators

section GoodSetR

/-- Good squarefree multipliers `R = {a >= 1 : Squarefree a and forall c, s(a * c!) >= a}`. -/
def goodA (a : ℕ) : Prop :=
  1 ≤ a ∧ Squarefree a ∧ ∀ c : ℕ, a ≤ sqfreePart (a * c.factorial)

/-- Elementary congruence-class count lower bound for `a % Q = 1` in `[1, Z]`. -/
lemma card_mod_one_ge {Q Z : ℕ} (hQ : 2 ≤ Q) :
    Z / Q ≤ ((Finset.Icc 1 Z).filter (fun a => a % Q = 1)).card := by
  have h := Finset.card_le_card_of_injOn (f := fun k : ℕ => k * Q + 1)
    (s := Finset.range (Z / Q))
    (t := (Finset.Icc 1 Z).filter (fun a => a % Q = 1))
    (by
      intro k hk
      have hklt : k < Z / Q := Finset.mem_range.mp hk
      have hmul : (k + 1) * Q ≤ Z := (Nat.mul_le_mul_right Q hklt).trans (Nat.div_mul_le_self Z Q)
      dsimp only
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith only [hmul, hQ]⟩, ?_⟩)
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)])
    (by
      intro k₁ _ k₂ _ heq
      dsimp only at heq; have : k₁ * Q = k₂ * Q := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this)
  rwa [Finset.card_range] at h

/-- Elementary CRT upper bound for `a in [1, Z]` with `a % Q = 1` and `d | a` (`gcd(d, Q) = 1`). -/
lemma card_mod_one_and_dvd_le {Q d Z : ℕ} (hQ : 2 ≤ Q) (hd : 1 ≤ d) (hcop : Nat.Coprime d Q) :
    ((Finset.Icc 1 Z).filter (fun a => a % Q = 1 ∧ d ∣ a)).card ≤ Z / (Q * d) + 1 := by
  have hQd : 1 ≤ Q * d := by nlinarith
  have h := Finset.card_le_card_of_injOn (f := fun a : ℕ => a / (Q * d))
    (s := (Finset.Icc 1 Z).filter (fun a => a % Q = 1 ∧ d ∣ a))
    (t := Finset.range (Z / (Q * d) + 1))
    (by
      intro a ha
      have haZ : a ≤ Z := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right haZ))))
    (by
      intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (Finset.mem_filter.mp ha₁).2
      have h2 := (Finset.mem_filter.mp ha₂).2
      have hsub_eq : ∀ {x y : ℕ}, x ≤ y → x % Q = 1 → y % Q = 1 → d ∣ x → d ∣ y →
          x / (Q * d) = y / (Q * d) → x = y := by
        intro x y hxy hxQ hyQ hdx hdy hq
        have hQdvd : Q ∣ (y - x) := by
          have hx := Nat.div_add_mod x Q
          have hy := Nat.div_add_mod y Q
          rw [hxQ] at hx; rw [hyQ] at hy
          refine ⟨y / Q - x / Q, ?_⟩
          rw [Nat.mul_sub]; omega
        have hddvd : d ∣ (y - x) := Nat.dvd_sub hdy hdx
        have hmul_dvd : Q * d ∣ (y - x) := hcop.symm.mul_dvd_of_dvd_of_dvd hQdvd hddvd
        have hlt : y - x < Q * d := by
          have hx := Nat.div_add_mod x (Q * d)
          have hy := Nat.div_add_mod y (Q * d)
          have hm := Nat.mod_lt y (show 0 < Q * d by omega)
          rw [hq] at hx
          omega
        rcases hmul_dvd with ⟨t, ht⟩
        rcases t with _ | t'
        · omega
        · nlinarith
      rcases le_total a₁ a₂ with hle | hle
      · exact hsub_eq hle h1.1 h2.1 h1.2 h2.2 heq
      · exact (hsub_eq hle h2.1 h1.1 h2.2 h1.2 heq.symm).symm)
  rwa [Finset.card_range] at h

/-- Positive lower density of `goodA`, given only dyadic Chebyshev `theta(c) - theta(c/2) >= c/4`. -/
theorem goodA_density
    (hθ : ∃ X₁ : ℕ, ∀ c : ℕ, X₁ ≤ c →
      (c : ℝ) / 4 ≤ Chebyshev.theta (c : ℝ) - Chebyshev.theta ((c : ℝ) / 2)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ Z₀ : ℕ, ∀ Z : ℕ, Z₀ ≤ Z →
      κ * (Z : ℝ) ≤
        letI := Classical.decPred goodA
        (((Finset.Icc 1 Z).filter goodA).card : ℝ) := by
  classical
  obtain ⟨X₁, hX₁⟩ := hθ
  -- Pick B0 large enough for: B0 >= 100, B0 >= X1, log B0 >= 40, 41 * exp(-B0/40) <= 1/4
  let B₀ : ℕ := max (max (max 100 X₁) (Nat.ceil (Real.exp 40))) 250
  have hB100 : 100 ≤ B₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) le_rfl
  have hBX₁ : X₁ ≤ B₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hBexp40 : Real.exp 40 ≤ (B₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
  have hB250 : 250 ≤ B₀ := le_max_right _ _
  have hB_exp_tail : 41 * Real.exp (-(B₀ : ℝ) / 40) ≤ 1 / 4 := by
    have hB_ge : (250 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB250
    have h1 : Real.exp ((B₀ : ℝ) / 40) ≥ 164 := by
      have ht : (6 : ℝ) ≤ (B₀ : ℝ) / 40 := by linarith
      have hexp6 : (164 : ℝ) ≤ Real.exp 6 := by
        have h := Real.pow_div_factorial_le_exp (6 : ℝ) (by norm_num) 5
        norm_num [Nat.factorial] at h
        have h4 := Real.pow_div_factorial_le_exp (6 : ℝ) (by norm_num) 4
        -- e^6 = (e^1)^6 >= (2.718)^6 > 403 > 164
        have he : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp : (2.5 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he 6
        rw [← Real.exp_nat_mul] at hp
        norm_num at hp
        linarith
      exact hexp6.trans (Real.exp_le_exp.mpr ht)
    rw [show -(B₀ : ℝ) / 40 = -((B₀ : ℝ) / 40) by ring, Real.exp_neg]
    have hep : 0 < Real.exp ((B₀ : ℝ) / 40) := Real.exp_pos _
    rw [mul_inv_le_iff₀ hep]
    linarith
  let Q₀ : ℕ := ((Finset.Icc 1 B₀).filter Nat.Prime).prod id
  have h2_mem : 2 ∈ (Finset.Icc 1 B₀).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
  have hQ₀_pos : 0 < Q₀ := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hQ₀_ge2 : 2 ≤ Q₀ := Nat.le_of_dvd hQ₀_pos (Finset.dvd_prod_of_mem id h2_mem)
  have hQ₀_rpos : (0 : ℝ) < (Q₀ : ℝ) := by positivity
  -- Bounds for each c > B₀: s(c!) >= exp(c/4) and tau(s(c!)) <= exp(c/10)
  have hsc_lb : ∀ c : ℕ, B₀ < c → Real.exp ((c : ℝ) / 4) ≤ (sqfreePart c.factorial : ℝ) := by
    intro c hc
    have h1 := hX₁ c (by omega)
    have h2 := theta_sub_half_le_log_sqfreePart_factorial c
    have h3 : (c : ℝ) / 4 ≤ Real.log (sqfreePart c.factorial : ℝ) := h1.trans h2
    exact (Real.exp_le_exp.mpr h3).trans_eq
      (Real.exp_log (by exact_mod_cast sqfreePart_pos c.factorial))
  have htau_ub : ∀ c : ℕ, B₀ < c →
      ((sqfreePart c.factorial).divisors.card : ℝ) ≤ Real.exp ((c : ℝ) / 10) := by
    intro c hc
    have hc16 : 16 ≤ c := by omega
    have hdiv_le := card_divisors_le_two_pow_primeFactors_of_squarefree
      (sqfreePart_pos c.factorial) (sqfreePart_squarefree c.factorial)
    have hpf_sub : (sqfreePart c.factorial).primeFactors ⊆ (Finset.Icc 1 c).filter Nat.Prime := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ c.factorial := (Nat.dvd_of_mem_primeFactors hp).trans (sqfreePart_dvd _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.pos, hpp.dvd_factorial.mp hdvd⟩, hpp⟩
    have hpf_card : (sqfreePart c.factorial).primeFactors.card ≤
        ((Finset.Icc 1 c).filter Nat.Prime).card := Finset.card_le_card hpf_sub
    have hpi := prime_count_upper_uncond hc16
    have hlogc : (40 : ℝ) ≤ Real.log (c : ℝ) := by
      have h1 : Real.exp 40 ≤ (c : ℝ) := hBexp40.trans (by exact_mod_cast hc.le)
      have h2 := Real.log_le_log (Real.exp_pos 40) h1
      rwa [Real.log_exp] at h2
    have hpi_mul : (((Finset.Icc 1 c).filter Nat.Prime).card : ℝ) * Real.log 2 ≤ (c : ℝ) / 10 := by
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hpi2 : (((Finset.Icc 1 c).filter Nat.Prime).card : ℝ) ≤ (c : ℝ) / 10 := by
        calc _ ≤ 4 * (c : ℝ) / Real.log (c : ℝ) := hpi
          _ ≤ 4 * (c : ℝ) / 40 := by gcongr
          _ = (c : ℝ) / 10 := by ring
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    calc ((sqfreePart c.factorial).divisors.card : ℝ)
        ≤ ((2 ^ ((Finset.Icc 1 c).filter Nat.Prime).card : ℕ) : ℝ) := by
            exact_mod_cast hdiv_le.trans (Nat.pow_le_pow_right (by omega) hpf_card)
      _ = Real.exp ((((Finset.Icc 1 c).filter Nat.Prime).card : ℝ) * Real.log 2) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm, Real.exp_mul, Real.exp_log (by norm_num),
              Real.rpow_natCast]
      _ ≤ Real.exp ((c : ℝ) / 10) := Real.exp_le_exp.mpr hpi_mul
  have htail_sum : ∀ M : ℕ,
      ∑ c ∈ Finset.Ioc B₀ M,
        ((sqfreePart c.factorial).divisors.card : ℝ) /
          Real.sqrt (sqfreePart c.factorial : ℝ) ≤ 1 / 4 := by
    intro M
    let r : ℝ := Real.exp (-(1 : ℝ) / 40)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h1_sub_r : (1 : ℝ) / 41 ≤ 1 - r := by
      have h := Real.add_one_le_exp ((1 : ℝ) / 40)
      have hinv : r = (Real.exp ((1 : ℝ) / 40))⁻¹ := by
        dsimp only [r]; rw [show -(1 : ℝ) / 40 = -((1 : ℝ) / 40) by ring, Real.exp_neg]
      rw [hinv]
      have he_le : (Real.exp ((1 : ℝ) / 40))⁻¹ ≤ 40 / 41 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
        linarith
      linarith
    have hterm : ∀ c ∈ Finset.Ioc B₀ M,
        ((sqfreePart c.factorial).divisors.card : ℝ) /
          Real.sqrt (sqfreePart c.factorial : ℝ) ≤ r ^ c := by
      intro c hc
      have hBc := (Finset.mem_Ioc.mp hc).1
      have hsqrt_lb : Real.exp ((c : ℝ) / 8) ≤ Real.sqrt (sqfreePart c.factorial : ℝ) := by
        rw [show (c : ℝ) / 8 = ((c : ℝ) / 4) / 2 by ring, Real.exp_half]
        exact Real.sqrt_le_sqrt (hsc_lb c hBc)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast sqfreePart_pos _))]
      have hrc : r ^ c = Real.exp (-(c : ℝ) / 40) := by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hrc]
      calc ((sqfreePart c.factorial).divisors.card : ℝ)
          ≤ Real.exp ((c : ℝ) / 10) := htau_ub c hBc
        _ = Real.exp (-(c : ℝ) / 40) * Real.exp ((c : ℝ) / 8) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(c : ℝ) / 40) * Real.sqrt (sqfreePart c.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_lb (Real.exp_pos _).le
    have hgeom : ∑ c ∈ Finset.Ioc B₀ M, r ^ c ≤ r ^ B₀ / (1 - r) := by
      by_cases hBM : B₀ < M
      · have hsum_shift : ∑ c ∈ Finset.Ioc B₀ M, r ^ c =
            r ^ (B₀ + 1) * ∑ k ∈ Finset.range (M - B₀), r ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun c => c - (B₀ + 1)) ?_ ?_ ?_ ?_
          · intro c hc; simp only [Finset.mem_Ioc] at hc
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
          · intro c₁ hc₁ c₂ hc₂ heq
            simp only [Finset.mem_coe, Finset.mem_Ioc] at hc₁ hc₂; dsimp only at heq; omega
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_range] at hk
            exact ⟨k + (B₀ + 1), Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
          · intro c hc
            simp only [Finset.mem_Ioc] at hc
            rw [← pow_add]; congr 1; omega
        rw [hsum_shift, geom_sum_eq hr_lt1.ne]
        have h1 : (r ^ (M - B₀) - 1) / (r - 1) ≤ 1 / (1 - r) := by
          rw [show (r ^ (M - B₀) - 1) / (r - 1) = (1 - r ^ (M - B₀)) / (1 - r) by
            field_simp [sub_ne_zero.mpr hr_lt1.ne, sub_ne_zero.mpr hr_lt1.ne']; ring]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (M - B₀)])
            (by linarith)
        calc r ^ (B₀ + 1) * ((r ^ (M - B₀) - 1) / (r - 1))
            ≤ r ^ B₀ * (1 / (1 - r)) := by
              have hrb : r ^ (B₀ + 1) ≤ r ^ B₀ := by
                rw [pow_succ]; nlinarith [pow_nonneg hr_pos.le B₀]
              have hq_nn : 0 ≤ (r ^ (M - B₀) - 1) / (r - 1) := by
                have hle1 : r ^ (M - B₀) ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
                exact div_nonneg_of_nonpos (by linarith) (by linarith)
              exact mul_le_mul hrb h1 hq_nn
                (pow_nonneg hr_pos.le B₀)
          _ = r ^ B₀ / (1 - r) := by ring
      · rw [Finset.Ioc_eq_empty hBM, Finset.sum_empty]
        exact div_nonneg (pow_nonneg hr_pos.le B₀) (by linarith)
    have hrB : r ^ B₀ = Real.exp (-(B₀ : ℝ) / 40) := by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    calc ∑ c ∈ Finset.Ioc B₀ M,
            ((sqfreePart c.factorial).divisors.card : ℝ) /
              Real.sqrt (sqfreePart c.factorial : ℝ)
        ≤ ∑ c ∈ Finset.Ioc B₀ M, r ^ c := Finset.sum_le_sum hterm
      _ ≤ r ^ B₀ / (1 - r) := hgeom
      _ ≤ 41 * r ^ B₀ := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [pow_nonneg hr_pos.le B₀]
      _ ≤ 1 / 4 := by rw [hrB]; exact hB_exp_tail
  -- Choose Z₀ large enough so lower-order error terms <= Z / (2 * Q₀)
  refine ⟨1 / (8 * (Q₀ : ℝ)), by positivity, ?_⟩
  let Z₀ : ℕ := max 100 (Nat.ceil ((2000 * (Q₀ : ℝ)) ^ 10))
  refine ⟨Z₀, ?_⟩
  intro Z hZ
  have hZ100 : 100 ≤ Z := le_trans (le_max_left _ _) hZ
  have hZpos : (0 : ℝ) < (Z : ℝ) := by positivity
  let Base := (Finset.Icc 1 Z).filter (fun a => a % Q₀ = 1)
  let BadSq := Base.filter (fun a => ¬ Squarefree a)
  let BadC := Base.filter (fun a => Squarefree a ∧ ∃ c : ℕ, sqfreePart (a * c.factorial) < a)
  have hgood_sub : Base \ (BadSq ∪ BadC) ⊆ (Finset.Icc 1 Z).filter goodA := by
    intro a ha
    rw [Finset.mem_sdiff, Finset.mem_union] at ha
    have haIcc := (Finset.mem_filter.mp ha.1).1
    have ha1 := (Finset.mem_Icc.mp haIcc).1
    have hsq : Squarefree a := by
      by_contra hnsq
      exact ha.2 (Or.inl (Finset.mem_filter.mpr ⟨ha.1, hnsq⟩))
    have hallc : ∀ c : ℕ, a ≤ sqfreePart (a * c.factorial) := by
      intro c
      by_contra hlt
      exact ha.2 (Or.inr (Finset.mem_filter.mpr ⟨ha.1, hsq, c, lt_of_not_ge hlt⟩))
    exact Finset.mem_filter.mpr ⟨haIcc, ha1, hsq, hallc⟩
  -- Bound |BadSq|
  have hBadSq : (BadSq.card : ℝ) ≤ (Z : ℝ) / ((Q₀ : ℝ) * 100) + Real.sqrt (Z : ℝ) := by
    let Pr := (Finset.Ioc B₀ ⌊Real.sqrt (Z : ℝ)⌋₊).filter Nat.Prime
    have hcov : BadSq ⊆ Pr.biUnion (fun p =>
        (Finset.Icc 1 Z).filter (fun a => a % Q₀ = 1 ∧ p ^ 2 ∣ a)) := by
      intro a ha
      have hm := Finset.mem_filter.mp ha
      have haB := Finset.mem_filter.mp hm.1
      have haI := Finset.mem_Icc.mp haB.1
      have hnsq := hm.2
      rw [Nat.squarefree_iff_prime_squarefree] at hnsq
      push Not at hnsq
      rcases hnsq with ⟨p, hp, hpp_dvd⟩
      have hprime : p.Prime := hp
      have hcop_a : Nat.Coprime a Q₀ := by
        rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, haB.2]
        exact Nat.gcd_one_left Q₀
      have hp_gt : B₀ < p := by
        by_contra hle
        have hpmem : p ∈ (Finset.Icc 1 B₀).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.pos, by omega⟩, hprime⟩
        have hpQ : p ∣ Q₀ := Finset.dvd_prod_of_mem id hpmem
        have hpa : p ∣ a := (dvd_mul_right p p).trans hpp_dvd
        have hd1 : p ∣ Nat.gcd a Q₀ := Nat.dvd_gcd hpa hpQ
        rw [hcop_a.gcd_eq_one] at hd1
        exact absurd (Nat.le_of_dvd one_pos hd1) (by linarith [hprime.two_le])
      have hp_le : p ≤ ⌊Real.sqrt (Z : ℝ)⌋₊ := by
        apply Nat.le_floor
        rw [Real.le_sqrt (Nat.cast_nonneg p) hZpos.le]
        have : p * p ≤ Z := (Nat.le_of_dvd haI.1 hpp_dvd).trans haI.2
        have : (p : ℝ) * (p : ℝ) ≤ (Z : ℝ) := by exact_mod_cast this
        linarith [sq (p : ℝ)]
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, hp_le⟩,
        hprime⟩, Finset.mem_filter.mpr ⟨haB.1, haB.2, by rwa [sq]⟩⟩
    have hcard_u := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hsum_r : (BadSq.card : ℝ) ≤
        ∑ p ∈ Pr, ((Z : ℝ) / ((Q₀ : ℝ) * (p : ℝ) ^ 2) + 1) := by
      calc (BadSq.card : ℝ)
          ≤ ∑ p ∈ Pr, (((Finset.Icc 1 Z).filter (fun a => a % Q₀ = 1 ∧ p ^ 2 ∣ a)).card : ℝ) := by
              exact_mod_cast hcard_u
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro p hp
            have hprime := (Finset.mem_filter.mp hp).2
            have hp_gt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have hcop_p : Nat.Coprime p Q₀ := by
              apply hprime.coprime_iff_not_dvd.mpr
              intro hdvd
              rcases prime_dvd_finset_prod' hprime hdvd with ⟨q, hq, hpq⟩
              have hq_mem := Finset.mem_filter.mp hq
              have hq_le := (Finset.mem_Icc.mp hq_mem.1).2
              have heq := (Nat.prime_dvd_prime_iff_eq hprime hq_mem.2).mp hpq
              omega
            have hc := card_mod_one_and_dvd_le (Z := Z) hQ₀_ge2 (pow_pos hprime.pos 2)
              (hcop_p.pow_left 2)
            have hdiv_le : ((Z / (Q₀ * p ^ 2) : ℕ) : ℝ) ≤ (Z : ℝ) / ((Q₀ : ℝ) * (p : ℝ) ^ 2) := by
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self Z (Q₀ * p ^ 2)
            have hcr : (((Finset.Icc 1 Z).filter (fun a => a % Q₀ = 1 ∧ p ^ 2 ∣ a)).card : ℝ) ≤
                ((Z / (Q₀ * p ^ 2) : ℕ) : ℝ) + 1 := by exact_mod_cast hc
            linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_r
    have hPr_card : (Pr.card : ℝ) ≤ Real.sqrt (Z : ℝ) := by
      have h1 : Pr.card ≤ ⌊Real.sqrt (Z : ℝ)⌋₊ := by
        calc Pr.card ≤ (Finset.Ioc B₀ ⌊Real.sqrt (Z : ℝ)⌋₊).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
          _ = ⌊Real.sqrt (Z : ℝ)⌋₊ - B₀ := Nat.card_Ioc _ _
          _ ≤ ⌊Real.sqrt (Z : ℝ)⌋₊ := Nat.sub_le _ _
      exact (show (Pr.card : ℝ) ≤ _ by exact_mod_cast h1).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hinv_sum : ∑ p ∈ Pr, (Z : ℝ) / ((Q₀ : ℝ) * (p : ℝ) ^ 2) ≤
        (Z : ℝ) / ((Q₀ : ℝ) * 100) := by
      calc ∑ p ∈ Pr, (Z : ℝ) / ((Q₀ : ℝ) * (p : ℝ) ^ 2)
          = ((Z : ℝ) / (Q₀ : ℝ)) * ∑ p ∈ Pr, (1 : ℝ) / (p : ℝ) ^ 2 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ ((Z : ℝ) / (Q₀ : ℝ)) * ∑ k ∈ Finset.Ioc B₀ ⌊Real.sqrt (Z : ℝ)⌋₊,
              (1 : ℝ) / (k : ℝ) ^ 2 := by
              gcongr
              exact Finset.filter_subset _ _
        _ ≤ ((Z : ℝ) / (Q₀ : ℝ)) * (1 / (B₀ : ℝ)) := by
              gcongr; exact sum_inv_sq_Ioc_le (by omega)
        _ ≤ ((Z : ℝ) / (Q₀ : ℝ)) * (1 / 100) := by
              gcongr; exact_mod_cast hB100
        _ = (Z : ℝ) / ((Q₀ : ℝ) * 100) := by ring
    linarith
  -- Bound |BadC|
  let M : ℕ := ⌊8 * Real.log (Z : ℝ)⌋₊
  have hBadC : (BadC.card : ℝ) ≤
      (Z : ℝ) / (4 * (Q₀ : ℝ)) + (8 * Real.log (Z : ℝ) + 1) * (Z : ℝ) ^ (4 / 5 : ℝ) := by
    let Ds (c : ℕ) := (sqfreePart c.factorial).divisors.filter
      (fun d => sqfreePart c.factorial < d ^ 2 ∧ Nat.Coprime d Q₀)
    have hcov : BadC ⊆ (Finset.Ioc B₀ M).biUnion (fun c => (Ds c).biUnion (fun d =>
        (Finset.Icc 1 Z).filter (fun a => a % Q₀ = 1 ∧ d ∣ a))) := by
      intro a ha
      have hm := Finset.mem_filter.mp ha
      have haB := Finset.mem_filter.mp hm.1
      have haI := Finset.mem_Icc.mp haB.1
      rcases hm.2 with ⟨hsq, c, hc_lt⟩
      have hcop_a : Nat.Coprime a Q₀ := by
        rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, haB.2]
        exact Nat.gcd_one_left Q₀
      have hid := sqfreePart_mul_gcd_sq haI.1 (Nat.factorial_pos c)
      rw [sqfreePart_eq_self_of_squarefree haI.1 hsq] at hid
      set g := Nat.gcd a (sqfreePart c.factorial) with hg_def
      have hg_sq : sqfreePart c.factorial < g ^ 2 := by
        have hpos_a : 0 < a := haI.1
        have hid' : sqfreePart (a * c.factorial) * g ^ 2 = a * sqfreePart c.factorial := hid
        have hg_pos : 0 < g ^ 2 := pow_pos (Nat.gcd_pos_of_pos_left _ hpos_a) 2
        nlinarith only [hid', hc_lt, hpos_a, hg_pos]
      have hg_cop : Nat.Coprime g Q₀ := hcop_a.coprime_dvd_left (Nat.gcd_dvd_left _ _)
      have hc_gt : B₀ < c := by
        by_contra hle
        have hcop_sc : Nat.Coprime a (sqfreePart c.factorial) := by
          apply Nat.coprime_of_dvd'
          intro p hp hpa hpsc
          have hdvd_f : p ∣ c.factorial := hpsc.trans (sqfreePart_dvd _)
          have hpc : p ≤ c := hp.dvd_factorial.mp hdvd_f
          have hpQ : p ∣ Q₀ := Finset.dvd_prod_of_mem id
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, by omega⟩, hp⟩)
          have hd1 := Nat.dvd_gcd hpa hpQ
          rw [hcop_a.gcd_eq_one] at hd1
          exact absurd (Nat.le_of_dvd one_pos hd1) (by linarith [hp.two_le])
        have hg1 : g = 1 := hcop_sc.gcd_eq_one
        have hpos := sqfreePart_pos c.factorial
        rw [hg1, one_pow] at hg_sq
        omega
      have hc_le : c ≤ M := by
        apply Nat.le_floor
        have hga : g ≤ Z := (Nat.le_of_dvd haI.1 (Nat.gcd_dvd_left _ _)).trans haI.2
        have h1 : Real.exp ((c : ℝ) / 4) < ((Z : ℝ)) ^ 2 := by
          calc Real.exp ((c : ℝ) / 4)
              ≤ (sqfreePart c.factorial : ℝ) := hsc_lb c hc_gt
            _ < (g ^ 2 : ℝ) := by exact_mod_cast hg_sq
            _ ≤ (Z : ℝ) ^ 2 := by
                have : (g : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hga
                nlinarith [Nat.cast_nonneg (α := ℝ) g]
        have h2 := Real.log_lt_log (Real.exp_pos _) h1
        rw [Real.log_exp, Real.log_pow] at h2
        push_cast at h2
        linarith
      refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_Ioc.mpr ⟨hc_gt, hc_le⟩,
        Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, sqfreePart_ne_zero _⟩, hg_sq, hg_cop⟩,
          Finset.mem_filter.mpr ⟨haB.1, haB.2, Nat.gcd_dvd_left _ _⟩⟩⟩
    have hcard_u : BadC.card ≤ ∑ c ∈ Finset.Ioc B₀ M, ∑ d ∈ Ds c,
        ((Finset.Icc 1 Z).filter (fun a => a % Q₀ = 1 ∧ d ∣ a)).card :=
      (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    have hsum1 : (BadC.card : ℝ) ≤
        ∑ c ∈ Finset.Ioc B₀ M,
          ((Z : ℝ) / (Q₀ : ℝ) * (((sqfreePart c.factorial).divisors.card : ℝ) /
            Real.sqrt (sqfreePart c.factorial : ℝ)) +
            ((sqfreePart c.factorial).divisors.card : ℝ)) := by
      calc (BadC.card : ℝ)
          ≤ ∑ c ∈ Finset.Ioc B₀ M, ∑ d ∈ Ds c,
              (((Finset.Icc 1 Z).filter (fun a => a % Q₀ = 1 ∧ d ∣ a)).card : ℝ) := by
              exact_mod_cast hcard_u
        _ ≤ ∑ c ∈ Finset.Ioc B₀ M, ∑ d ∈ Ds c,
              ((Z : ℝ) / ((Q₀ : ℝ) * Real.sqrt (sqfreePart c.factorial : ℝ)) + 1) := by
              apply Finset.sum_le_sum; intro c _
              apply Finset.sum_le_sum; intro d hd
              have hdm := Finset.mem_filter.mp hd
              have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hdm.1
              have hcb := card_mod_one_and_dvd_le (Z := Z) hQ₀_ge2 hd_pos hdm.2.2
              have hsqrt_le : Real.sqrt (sqfreePart c.factorial : ℝ) ≤ (d : ℝ) := by
                rw [Real.sqrt_le_iff]
                exact ⟨Nat.cast_nonneg d, by exact_mod_cast hdm.2.1.le⟩
              have hdiv_le : ((Z / (Q₀ * d) : ℕ) : ℝ) ≤
                  (Z : ℝ) / ((Q₀ : ℝ) * Real.sqrt (sqfreePart c.factorial : ℝ)) := by
                calc ((Z / (Q₀ * d) : ℕ) : ℝ)
                    ≤ (Z : ℝ) / ((Q₀ : ℝ) * (d : ℝ)) := by
                        rw [le_div_iff₀ (by positivity)]
                        exact_mod_cast Nat.div_mul_le_self Z (Q₀ * d)
                  _ ≤ _ :=
                        div_le_div_of_nonneg_left hZpos.le
                          (mul_pos hQ₀_rpos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (sqfreePart_pos c.factorial))))
                          (mul_le_mul_of_nonneg_left hsqrt_le hQ₀_rpos.le)
              have hcr : (((Finset.Icc 1 Z).filter (fun a => a % Q₀ = 1 ∧ d ∣ a)).card : ℝ) ≤
                  ((Z / (Q₀ * d) : ℕ) : ℝ) + 1 := by exact_mod_cast hcb
              linarith
        _ ≤ _ := by
              apply Finset.sum_le_sum; intro c _
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard_le : ((Ds c).card : ℝ) ≤
                  ((sqfreePart c.factorial).divisors.card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
              have hnn : 0 ≤ (Z : ℝ) / ((Q₀ : ℝ) * Real.sqrt (sqfreePart c.factorial : ℝ)) + 1 := by
                positivity
              calc ((Ds c).card : ℝ) *
                    ((Z : ℝ) / ((Q₀ : ℝ) * Real.sqrt (sqfreePart c.factorial : ℝ)) + 1)
                  ≤ ((sqfreePart c.factorial).divisors.card : ℝ) *
                      ((Z : ℝ) / ((Q₀ : ℝ) * Real.sqrt (sqfreePart c.factorial : ℝ)) + 1) :=
                    mul_le_mul_of_nonneg_right hcard_le hnn
                _ = _ := by ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    have hmain : (Z : ℝ) / (Q₀ : ℝ) * ∑ c ∈ Finset.Ioc B₀ M,
        ((sqfreePart c.factorial).divisors.card : ℝ) /
          Real.sqrt (sqfreePart c.factorial : ℝ) ≤ (Z : ℝ) / (4 * (Q₀ : ℝ)) := by
      calc _ ≤ (Z : ℝ) / (Q₀ : ℝ) * (1 / 4) := by gcongr; exact htail_sum M
        _ = (Z : ℝ) / (4 * (Q₀ : ℝ)) := by ring
    have herr : ∑ c ∈ Finset.Ioc B₀ M, ((sqfreePart c.factorial).divisors.card : ℝ) ≤
        (8 * Real.log (Z : ℝ) + 1) * (Z : ℝ) ^ (4 / 5 : ℝ) := by
      have hMle : (M : ℝ) ≤ 8 * Real.log (Z : ℝ) :=
        Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z))))
      calc ∑ c ∈ Finset.Ioc B₀ M, ((sqfreePart c.factorial).divisors.card : ℝ)
          ≤ ∑ _c ∈ Finset.Ioc B₀ M, (Z : ℝ) ^ (4 / 5 : ℝ) := by
              apply Finset.sum_le_sum; intro c hc
              have hcm := Finset.mem_Ioc.mp hc
              calc ((sqfreePart c.factorial).divisors.card : ℝ)
                  ≤ Real.exp ((c : ℝ) / 10) := htau_ub c hcm.1
                _ ≤ Real.exp ((8 * Real.log (Z : ℝ)) / 10) := by
                    apply Real.exp_le_exp.mpr
                    have : (c : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcm.2
                    linarith
                _ = (Z : ℝ) ^ (4 / 5 : ℝ) := by
                    rw [Real.rpow_def_of_pos hZpos]; congr 1; ring
        _ = ((Finset.Ioc B₀ M).card : ℝ) * (Z : ℝ) ^ (4 / 5 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (8 * Real.log (Z : ℝ) + 1) * (Z : ℝ) ^ (4 / 5 : ℝ) := by
              gcongr
              rw [Nat.card_Ioc]
              have : ((M - B₀ : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M B₀
              linarith
    linarith
  -- Combine lower and upper bounds
  have hBase : (Z : ℝ) / (Q₀ : ℝ) - 1 ≤ (Base.card : ℝ) := by
    have h1 := card_mod_one_ge (Z := Z) hQ₀_ge2
    have h2 : (Z : ℝ) / (Q₀ : ℝ) - 1 ≤ ((Z / Q₀ : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := Z) (b := Q₀) (by omega)
      have : (Z : ℝ) < ((Z / Q₀ : ℕ) : ℝ) * (Q₀ : ℝ) + (Q₀ : ℝ) := by exact_mod_cast this
      rw [sub_le_iff_le_add, div_le_iff₀ hQ₀_rpos]
      linarith
    linarith [show ((Z / Q₀ : ℕ) : ℝ) ≤ (Base.card : ℝ) by exact_mod_cast h1]
  have hcard_good : (Base.card : ℝ) - (BadSq.card : ℝ) - (BadC.card : ℝ) ≤
      (((Finset.Icc 1 Z).filter goodA).card : ℝ) := by
    have h1 : Base.card ≤ (Base \ (BadSq ∪ BadC)).card + (BadSq ∪ BadC).card := by
      have := Finset.card_sdiff_add_card_inter Base (BadSq ∪ BadC)
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := Base) (s₂ := BadSq ∪ BadC))
      omega
    have h3 : (BadSq ∪ BadC).card ≤ BadSq.card + BadC.card := Finset.card_union_le _ _
    have h4 : (Base \ (BadSq ∪ BadC)).card ≤ ((Finset.Icc 1 Z).filter goodA).card :=
      Finset.card_le_card hgood_sub
    have hnat : Base.card ≤ ((Finset.Icc 1 Z).filter goodA).card + BadSq.card + BadC.card := by
      omega
    have hr : (Base.card : ℝ) ≤ (((Finset.Icc 1 Z).filter goodA).card : ℝ) +
        (BadSq.card : ℝ) + (BadC.card : ℝ) := by exact_mod_cast hnat
    linarith
  -- Show lower-order terms 1 + sqrt Z + (8 log Z + 1) Z^(4/5) <= Z / (2 * Q₀)
  have hZbig : (2000 * (Q₀ : ℝ)) ≤ (Z : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 : (2000 * (Q₀ : ℝ)) ^ 10 ≤ (Z : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hZ)
    have h2 : ((2000 * (Q₀ : ℝ)) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) ≤ (Z : ℝ) ^ (1 / 10 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h1
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hlog_Z : Real.log (Z : ℝ) ≤ 10 * (Z : ℝ) ^ (1 / 10 : ℝ) := by
    have := log_le_rpow_div hZpos (show (0 : ℝ) < 1 / 10 by norm_num)
    linarith
  have hZ10_ge1 : (1 : ℝ) ≤ (Z : ℝ) ^ (1 / 10 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Z)) (by norm_num)
  have hlow_err : 1 + Real.sqrt (Z : ℝ) + (8 * Real.log (Z : ℝ) + 1) * (Z : ℝ) ^ (4 / 5 : ℝ) ≤
      100 * (Z : ℝ) ^ (9 / 10 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Z : ℝ) ^ (9 / 10 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Z)) (by norm_num)
    have h2 : Real.sqrt (Z : ℝ) ≤ (Z : ℝ) ^ (9 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Z)) (by norm_num)
    have h3 : (8 * Real.log (Z : ℝ) + 1) * (Z : ℝ) ^ (4 / 5 : ℝ) ≤
        81 * (Z : ℝ) ^ (9 / 10 : ℝ) := by
      calc (8 * Real.log (Z : ℝ) + 1) * (Z : ℝ) ^ (4 / 5 : ℝ)
          ≤ (81 * (Z : ℝ) ^ (1 / 10 : ℝ)) * (Z : ℝ) ^ (4 / 5 : ℝ) := by
              gcongr; linarith
        _ = 81 * ((Z : ℝ) ^ (1 / 10 : ℝ) * (Z : ℝ) ^ (4 / 5 : ℝ)) := by ring
        _ = 81 * (Z : ℝ) ^ (9 / 10 : ℝ) := by
              rw [← Real.rpow_add hZpos]; norm_num
    linarith
  have h910 : 100 * (Z : ℝ) ^ (9 / 10 : ℝ) ≤ (Z : ℝ) / (2 * (Q₀ : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hsplit : (Z : ℝ) = (Z : ℝ) ^ (1 / 10 : ℝ) * (Z : ℝ) ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_add hZpos]; norm_num
    have hnn : 0 ≤ (Z : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_nonneg hZpos.le _
    calc 100 * (Z : ℝ) ^ (9 / 10 : ℝ) * (2 * (Q₀ : ℝ))
        = (200 * (Q₀ : ℝ)) * (Z : ℝ) ^ (9 / 10 : ℝ) := by ring
      _ ≤ (Z : ℝ) ^ (1 / 10 : ℝ) * (Z : ℝ) ^ (9 / 10 : ℝ) := by
          apply mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = (Z : ℝ) := hsplit.symm
  have hQ_eq1 : (Z : ℝ) / (Q₀ : ℝ) - (Z : ℝ) / ((Q₀ : ℝ) * 100) - (Z : ℝ) / (4 * (Q₀ : ℝ)) -
      (Z : ℝ) / (2 * (Q₀ : ℝ)) = 24 / 100 * ((Z : ℝ) / (Q₀ : ℝ)) := by
    field_simp [hQ₀_rpos.ne']; ring
  have hQ_eq2 : 1 / (8 * (Q₀ : ℝ)) * (Z : ℝ) ≤ 24 / 100 * ((Z : ℝ) / (Q₀ : ℝ)) := by
    have : 0 ≤ (Z : ℝ) / (Q₀ : ℝ) := by positivity
    linarith [show 1 / (8 * (Q₀ : ℝ)) * (Z : ℝ) = (1 / 8) * ((Z : ℝ) / (Q₀ : ℝ)) by ring]
  linarith

end GoodSetR

section RankinSmooth

/-- Unconditional Rankin smoothness bound for `sqfreePart (n - 1)` on `(X/10, X]`. -/
theorem rankin_smooth_bound {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 200)
    {X : ℕ} (hX : 20 ≤ X) (hy3 : (3 : ℝ) ≤ (X : ℝ) ^ (5 * α))
    [instS : DecidablePred (fun n : ℕ => (X : ℝ) / 10 < (n : ℝ) ∧
      ∀ p ∈ (sqfreePart (n - 1)).primeFactors, (p : ℝ) ≤ (X : ℝ) ^ (5 * α))] :
    let y : ℝ := (X : ℝ) ^ (5 * α)
    (((Finset.Icc 1 X).filter (fun n : ℕ => (X : ℝ) / 10 < (n : ℝ) ∧
      ∀ p ∈ (sqfreePart (n - 1)).primeFactors, (p : ℝ) ≤ y)).card : ℝ) ≤
      (20 * Real.exp 10) * Real.exp (-1 / (10 * α)) * (X : ℝ) +
        2 * (X : ℝ) ^ (3 / 4 : ℝ) := by
  classical
  intro y
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hlogy_ge1 : (1 : ℝ) ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ y)
    rwa [Real.log_exp] at this
  have hlogy_pos : 0 < Real.log y := by linarith
  have hlogy_eq : Real.log y = 5 * α * Real.log (X : ℝ) := Real.log_rpow hXpos (5 * α)
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  set σ : ℝ := 1 / Real.log y with hσ_def
  have hσ_pos : 0 < σ := one_div_pos.mpr hlogy_pos
  have hσ_le1 : σ ≤ 1 := by rw [hσ_def, div_le_one hlogy_pos]; exact hlogy_ge1
  let S : Finset ℕ := @Finset.filter ℕ (fun n : ℕ => (X : ℝ) / 10 < (n : ℝ) ∧
    ∀ p ∈ (sqfreePart (n - 1)).primeFactors, (p : ℝ) ≤ y) instS (Finset.Icc 1 X)
  let S1 : Finset ℕ := S.filter (fun n : ℕ => ∃ u : ℕ, (X : ℝ) ^ (1 / 4 : ℝ) < (u : ℝ) ∧ u ^ 2 ∣ (n - 1))
  let S2 := S \ S1
  have hsplit : S.card ≤ S1.card + S2.card := by
    have h1 : S2.card + (S ∩ S1).card = S.card := Finset.card_sdiff_add_card_inter S S1
    have h2 : (S ∩ S1).card ≤ S1.card := Finset.card_le_card Finset.inter_subset_right
    omega
  -- Bound S1: integers v = n - 1 in [1, X] divisible by u^2 with u > X^(1/4)
  have hS1 : (S1.card : ℝ) ≤ 2 * (X : ℝ) ^ (3 / 4 : ℝ) := by
    let U : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
    have hX14_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (X : ℝ) := by
        norm_num; exact_mod_cast (by omega : 16 ≤ X)
      have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h2
      norm_num at h2
      exact h2
    have hU_ge2 : 2 ≤ U := Nat.le_floor hX14_ge2
    have hU_half : (X : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (U : ℝ) := by
      have := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 4 : ℝ))
      have : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU_ge2
      linarith
    have hV_inj : S1.card ≤ ((Finset.Ioc U X).biUnion (fun u =>
        (Finset.Icc 1 X).filter (fun v => u ^ 2 ∣ v))).card := by
      apply Finset.card_le_card_of_injOn (fun n => n - 1)
      · intro n hn
        have hm := Finset.mem_filter.mp hn
        have hnS := (@Finset.mem_filter _ _ instS _ _).mp hm.1
        have hnI := Finset.mem_Icc.mp hnS.1
        have hn2 : 2 ≤ n := by
          have : (2 : ℝ) < (n : ℝ) := by
            have : (20 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
            linarith [hnS.2.1]
          exact_mod_cast this.le
        rcases hm.2 with ⟨u, hu_gt, hudvd⟩
        have hu_gt_U : U < u := by
          have : (U : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hXpos.le _)
          exact_mod_cast (this.trans_lt hu_gt)
        have hu_le_X : u ≤ X := by
          have h1 : u ^ 2 ≤ n - 1 := Nat.le_of_dvd (by omega) hudvd
          have h2 : u ≤ u ^ 2 := by nlinarith
          omega
        dsimp only
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨u, Finset.mem_Ioc.mpr ⟨hu_gt_U, hu_le_X⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hudvd⟩⟩)
      · intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq
        have h1 : 1 ≤ n₁ := (Finset.mem_Icc.mp
          ((@Finset.mem_filter _ _ instS _ _).mp (Finset.mem_filter.mp hn₁).1).1).1
        have h2 : 1 ≤ n₂ := (Finset.mem_Icc.mp
          ((@Finset.mem_filter _ _ instS _ _).mp (Finset.mem_filter.mp hn₂).1).1).1
        omega
    have hcnt_dvd : ∀ d : ℕ, 1 ≤ d →
        ((Finset.Icc 1 X).filter (fun v => d ∣ v)).card ≤ X / d := by
      intro d hd
      have h := Finset.card_le_card_of_injOn (f := fun v => v / d - 1)
        (s := (Finset.Icc 1 X).filter (fun v => d ∣ v))
        (t := Finset.range (X / d))
        (by
          intro v hv
          have hvm := Finset.mem_filter.mp hv
          have hvI := Finset.mem_Icc.mp hvm.1
          have hq1 : 1 ≤ v / d := Nat.div_pos (Nat.le_of_dvd hvI.1 hvm.2) hd
          have hqX : v / d ≤ X / d := Nat.div_le_div_right hvI.2
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega)))
        (by
          intro v₁ hv₁ v₂ hv₂ heq
          have h1 := Finset.mem_filter.mp hv₁
          have h2 := Finset.mem_filter.mp hv₂
          have hq1 : 1 ≤ v₁ / d :=
            Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp h1.1).1 h1.2) hd
          have hq2 : 1 ≤ v₂ / d :=
            Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp h2.1).1 h2.2) hd
          dsimp only at heq; have hqe : v₁ / d = v₂ / d := by omega
          have := Nat.div_mul_cancel h1.2
          have := Nat.div_mul_cancel h2.2
          nlinarith)
      rwa [Finset.card_range] at h
    calc (S1.card : ℝ)
        ≤ ∑ u ∈ Finset.Ioc U X, (((Finset.Icc 1 X).filter (fun v => u ^ 2 ∣ v)).card : ℝ) := by
            exact_mod_cast hV_inj.trans Finset.card_biUnion_le
      _ ≤ ∑ u ∈ Finset.Ioc U X, (X : ℝ) / (u : ℝ) ^ 2 := by
            apply Finset.sum_le_sum; intro u hu
            have hu1 : 1 ≤ u := by have := (Finset.mem_Ioc.mp hu).1; omega
            have hc := hcnt_dvd (u ^ 2) (by nlinarith)
            calc (((Finset.Icc 1 X).filter (fun v => u ^ 2 ∣ v)).card : ℝ)
                ≤ ((X / u ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
              _ ≤ (X : ℝ) / (u : ℝ) ^ 2 := by
                    rw [le_div_iff₀ (by positivity)]
                    exact_mod_cast Nat.div_mul_le_self X (u ^ 2)
      _ = (X : ℝ) * ∑ u ∈ Finset.Ioc U X, (1 : ℝ) / (u : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
      _ ≤ (X : ℝ) * (1 / (U : ℝ)) := by gcongr; exact sum_inv_sq_Ioc_le (by omega)
      _ ≤ (X : ℝ) / ((X : ℝ) ^ (1 / 4 : ℝ) / 2) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_left hXpos.le
              (div_pos (Real.rpow_pos_of_pos hXpos _) (by norm_num)) hU_half
      _ = 2 * (X : ℝ) ^ (3 / 4 : ℝ) := by
            have hmul : (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) := by
              rw [← Real.rpow_add hXpos]; norm_num
            have hp : (X : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
            field_simp [hp]
            linarith
  -- Bound S2 by Rankin's trick via expansion over squarefree y-smooth divisors
  let Py := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime
  let w (v : ℕ) : ℝ := Py.prod (fun p => 1 + if p ∣ v then (p : ℝ) ^ σ - 1 else 0)
  have hw_nonneg : ∀ v : ℕ, 0 ≤ w v := fun v =>
    Finset.prod_nonneg fun p hp => by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
      split_ifs
      · linarith [Real.one_le_rpow hp1 hσ_pos.le]
      · norm_num
  have hsum_w : ∑ v ∈ Finset.Icc 1 X, w v ≤ Real.exp 10 * (X : ℝ) := by
    have hexp : ∀ v : ℕ, w v = ∑ T ∈ Py.powerset,
        if T.prod id ∣ v then T.prod (fun p => (p : ℝ) ^ σ - 1) else 0 := by
      intro v
      dsimp only [w]
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro T hT
      have hTsub := Finset.mem_powerset.mp hT
      by_cases hall : ∀ p ∈ T, p ∣ v
      · have hdvd : T.prod id ∣ v :=
          nat_prod_primes_dvd' (fun p hp => (Finset.mem_filter.mp (hTsub hp)).2) hall
        simp only [hdvd, ↓reduceIte]
        exact Finset.prod_congr rfl fun p hp => by simp [hall p hp]
      · push Not at hall
        rcases hall with ⟨p, hpT, hndvd⟩
        have hnd : ¬ T.prod id ∣ v := fun h => hndvd ((Finset.dvd_prod_of_mem id hpT).trans h)
        simp only [hnd, ↓reduceIte]
        exact Finset.prod_eq_zero hpT (by simp [hndvd])
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hcnt_le : ∀ d : ℕ, 1 ≤ d →
        (((Finset.Icc 1 X).filter (fun v => d ∣ v)).card : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
      intro d hd
      have h := Finset.card_le_card_of_injOn (f := fun v => v / d - 1)
        (s := (Finset.Icc 1 X).filter (fun v => d ∣ v))
        (t := Finset.range (X / d))
        (by
          intro v hv
          have hvm := Finset.mem_filter.mp hv
          have hvI := Finset.mem_Icc.mp hvm.1
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by
            have := Nat.div_pos (Nat.le_of_dvd hvI.1 hvm.2) hd
            have := Nat.div_le_div_right (c := d) hvI.2
            dsimp only; omega)))
        (by
          intro v₁ hv₁ v₂ hv₂ heq
          have h1 := Finset.mem_filter.mp hv₁
          have h2 := Finset.mem_filter.mp hv₂
          have hq1 := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp h1.1).1 h1.2) hd
          have hq2 := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp h2.1).1 h2.2) hd
          dsimp only at heq; have hqe : v₁ / d = v₂ / d := by omega
          have := Nat.div_mul_cancel h1.2
          have := Nat.div_mul_cancel h2.2
          nlinarith)
      rw [Finset.card_range] at h
      calc (((Finset.Icc 1 X).filter (fun v => d ∣ v)).card : ℝ)
          ≤ ((X / d : ℕ) : ℝ) := by exact_mod_cast h
        _ ≤ (X : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self X d
    have hstep1 : ∑ T ∈ Py.powerset, ∑ v ∈ Finset.Icc 1 X,
        (if T.prod id ∣ v then T.prod (fun p => (p : ℝ) ^ σ - 1) else 0) ≤
        (X : ℝ) * ∑ T ∈ Py.powerset, T.prod (fun p => ((p : ℝ) ^ σ - 1) / (p : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro T hT
      have hTsub := Finset.mem_powerset.mp hT
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hd_pos : 1 ≤ T.prod id :=
        Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hTsub hp)).2.pos
      have hprod_nn : 0 ≤ T.prod (fun p => (p : ℝ) ^ σ - 1) :=
        Finset.prod_nonneg fun p hp => by
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp (hTsub hp)).2.one_lt.le
          linarith [Real.one_le_rpow hp1 hσ_pos.le]
      calc (((Finset.Icc 1 X).filter (fun v => T.prod id ∣ v)).card : ℝ) *
            T.prod (fun p => (p : ℝ) ^ σ - 1)
          ≤ ((X : ℝ) / ((T.prod id : ℕ) : ℝ)) * T.prod (fun p => (p : ℝ) ^ σ - 1) :=
            mul_le_mul_of_nonneg_right (hcnt_le (T.prod id) hd_pos) hprod_nn
        _ = (X : ℝ) * T.prod (fun p => ((p : ℝ) ^ σ - 1) / (p : ℝ)) := by
            rw [Finset.prod_div_distrib, Nat.cast_prod]
            simp only [id_eq]; ring
    have hstep2 : ∑ T ∈ Py.powerset, T.prod (fun p => ((p : ℝ) ^ σ - 1) / (p : ℝ)) ≤
        Real.exp 10 := by
      rw [← Finset.prod_one_add]
      calc Py.prod (fun p => 1 + ((p : ℝ) ^ σ - 1) / (p : ℝ))
          ≤ Py.prod (fun p => Real.exp (((p : ℝ) ^ σ - 1) / (p : ℝ))) := by
            have haux : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ 1 + ((p : ℝ) ^ σ - 1) / (p : ℝ)) →
                s.prod (fun p => 1 + ((p : ℝ) ^ σ - 1) / (p : ℝ)) ≤
                  s.prod (fun p => Real.exp (((p : ℝ) ^ σ - 1) / (p : ℝ))) := by
              intro s
              induction s using Finset.induction_on with
              | empty => intro _; simp
              | insert a s has ih =>
                intro hnn
                rw [Finset.prod_insert has, Finset.prod_insert has]
                exact mul_le_mul
                  (by linarith [Real.add_one_le_exp (((a : ℝ) ^ σ - 1) / (a : ℝ))])
                  (ih fun p hp => hnn p (Finset.mem_insert_of_mem hp))
                  (Finset.prod_nonneg fun p hp => hnn p (Finset.mem_insert_of_mem hp))
                  (Real.exp_pos _).le
            apply haux
            intro p hp
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
            have h1 := Real.one_le_rpow hp1 hσ_pos.le
            exact add_nonneg zero_le_one (div_nonneg (by linarith) (Nat.cast_nonneg p))
        _ = Real.exp (∑ p ∈ Py, ((p : ℝ) ^ σ - 1) / (p : ℝ)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp 10 := by
            apply Real.exp_le_exp.mpr
            have hterm : ∀ p ∈ Py,
                ((p : ℝ) ^ σ - 1) / (p : ℝ) ≤ 2 * σ * (Real.log (p : ℝ) / (p : ℝ)) := by
              intro p hp
              have hpm := Finset.mem_filter.mp hp
              have hpp := hpm.2
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
              have hp_le_y : (p : ℝ) ≤ y :=
                (show (p : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hpm.1).2).trans
                  (Nat.floor_le (by linarith))
              have ht0 : 0 ≤ σ * Real.log (p : ℝ) :=
                mul_nonneg hσ_pos.le (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
              have ht1 : σ * Real.log (p : ℝ) ≤ 1 := by
                rw [hσ_def, one_div_mul_eq_div, div_le_one hlogy_pos]
                exact Real.log_le_log hp_pos hp_le_y
              have hex : (p : ℝ) ^ σ - 1 ≤ 2 * (σ * Real.log (p : ℝ)) := by
                rw [Real.rpow_def_of_pos hp_pos, mul_comm (Real.log _)]
                exact exp_sub_one_le_two_mul ht0 ht1
              calc ((p : ℝ) ^ σ - 1) / (p : ℝ)
                  ≤ (2 * (σ * Real.log (p : ℝ))) / (p : ℝ) :=
                    div_le_div_of_nonneg_right hex hp_pos.le
                _ = 2 * σ * (Real.log (p : ℝ) / (p : ℝ)) := by ring
            calc ∑ p ∈ Py, ((p : ℝ) ^ σ - 1) / (p : ℝ)
                ≤ ∑ p ∈ Py, 2 * σ * (Real.log (p : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm
              _ = 2 * σ * ∑ p ∈ Py, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum ..).symm
              _ ≤ 2 * σ * (5 * Real.log y) :=
                  mul_le_mul_of_nonneg_left (mertens_upper_uncond hy2) (by positivity)
              _ = 10 := by rw [hσ_def]; field_simp [hlogy_pos.ne']; ring
    calc _ ≤ (X : ℝ) * ∑ T ∈ Py.powerset, T.prod (fun p => ((p : ℝ) ^ σ - 1) / (p : ℝ)) := hstep1
      _ ≤ (X : ℝ) * Real.exp 10 := mul_le_mul_of_nonneg_left hstep2 hXpos.le
      _ = Real.exp 10 * (X : ℝ) := mul_comm _ _
  have hS2 : (S2.card : ℝ) ≤ (20 * Real.exp 10) * Real.exp (-1 / (10 * α)) * (X : ℝ) := by
    have hlb : ∀ n ∈ S2, Real.exp (1 / (10 * α)) / 20 ≤ w (n - 1) := by
      intro n hn
      have hsd := Finset.mem_sdiff.mp hn
      have hnS := (@Finset.mem_filter _ _ instS _ _).mp hsd.1
      have hnI := Finset.mem_Icc.mp hnS.1
      have hn2 : 2 ≤ n := by
        have : (2 : ℝ) < (n : ℝ) := by
          have : (20 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
          linarith [hnS.2.1]
        exact_mod_cast this.le
      have hv1 : 1 ≤ n - 1 := by omega
      obtain ⟨u, hu1, huv⟩ := exists_mul_sq_eq_self hv1
      have hu_le : (u : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        by_contra hgt
        exact hsd.2 (Finset.mem_filter.mpr ⟨hsd.1, u, lt_of_not_ge hgt, ⟨sqfreePart (n - 1), by rw [mul_comm]; exact huv⟩⟩)
      have hsv_lb : (X : ℝ) ^ (1 / 2 : ℝ) / 20 ≤ (sqfreePart (n - 1) : ℝ) := by
        have hv_ge : (X : ℝ) / 20 ≤ ((n - 1 : ℕ) : ℝ) := by
          have h1 : (20 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
          have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith [hnS.2.1]
        have hu2_le : (u : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
          calc (u : ℝ) ^ 2 ≤ ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg u) hu_le 2
            _ = (X : ℝ) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
        have hmul_eq : ((n - 1 : ℕ) : ℝ) = (sqfreePart (n - 1) : ℝ) * (u : ℝ) ^ 2 := by
          exact_mod_cast huv
        have hX12 : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        have hX12_pos : 0 < (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hXpos _
        have hprod : (X : ℝ) / 20 ≤ (sqfreePart (n - 1) : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
          calc (X : ℝ) / 20 ≤ (sqfreePart (n - 1) : ℝ) * (u : ℝ) ^ 2 := by linarith
            _ ≤ (sqfreePart (n - 1) : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left hu2_le (Nat.cast_nonneg _)
        rw [div_le_iff₀ (by norm_num)]
        nlinarith
      have hpf_sub : (sqfreePart (n - 1)).primeFactors ⊆ Py := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpy := hnS.2.2 p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.pos, Nat.le_floor hpy⟩, hpp⟩
      have hsv_eq_prod : sqfreePart (n - 1) = (sqfreePart (n - 1)).primeFactors.prod id := by
        have h1 := sqfreePart_eq_self_of_squarefree (sqfreePart_pos (n - 1))
          (sqfreePart_squarefree (n - 1))
        have hfilt : (sqfreePart (n - 1)).primeFactors.filter
            (fun p => Odd ((sqfreePart (n - 1)).factorization p)) =
            (sqfreePart (n - 1)).primeFactors := by
          ext p
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hvf : (sqfreePart (n - 1)).factorization p = 1 := by
            rw [sqfreePart_factorization]
            by_cases h : p ∈ (n - 1).primeFactors ∧ Odd ((n - 1).factorization p)
            · simp [h]
            · exfalso
              have hd := Nat.dvd_of_mem_primeFactors hp
              have hge := (hpp.dvd_iff_one_le_factorization (sqfreePart_ne_zero _)).mp hd
              rw [sqfreePart_factorization] at hge
              simp only [h, ↓reduceIte] at hge
              omega
          rw [hvf]; exact odd_one
        have h2 : sqfreePart (sqfreePart (n - 1)) = (sqfreePart (n - 1)).primeFactors.prod id := by
          change ((sqfreePart (n - 1)).primeFactors.filter _).prod id = _
          rw [hfilt]
        exact h1.symm.trans h2
      have hsv_rpow_le : (sqfreePart (n - 1) : ℝ) ^ σ ≤ w (n - 1) := by
        have hpr_rpow : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ p ∈ s, 0 ≤ f p) →
            (s.prod f) ^ σ = s.prod (fun p => (f p) ^ σ) := by
          intro s f
          induction s using Finset.induction_on with
          | empty => intro _; simp [Real.one_rpow]
          | insert a s has ih =>
            intro hnn
            rw [Finset.prod_insert has, Finset.prod_insert has,
              Real.mul_rpow (hnn a (Finset.mem_insert_self a s))
                (Finset.prod_nonneg fun p hp => hnn p (Finset.mem_insert_of_mem hp)),
              ih (fun p hp => hnn p (Finset.mem_insert_of_mem hp))]
        conv_lhs => rw [hsv_eq_prod, Nat.cast_prod]
        rw [hpr_rpow _ _ (fun p _ => Nat.cast_nonneg _)]
        have hterm_eq : ∀ p ∈ (sqfreePart (n - 1)).primeFactors,
            (p : ℝ) ^ σ = 1 + if p ∣ (n - 1) then (p : ℝ) ^ σ - 1 else 0 := by
          intro p hp
          have hd : p ∣ n - 1 := (Nat.dvd_of_mem_primeFactors hp).trans (sqfreePart_dvd _)
          simp [hd]
        calc (sqfreePart (n - 1)).primeFactors.prod (fun p => (id p : ℝ) ^ σ)
            = (sqfreePart (n - 1)).primeFactors.prod
                (fun p => 1 + if p ∣ (n - 1) then (p : ℝ) ^ σ - 1 else 0) :=
              Finset.prod_congr rfl fun p hp => hterm_eq p hp
          _ ≤ w (n - 1) := by
              let f (p : ℕ) : ℝ := 1 + if p ∣ (n - 1) then (p : ℝ) ^ σ - 1 else 0
              have hf1 : ∀ p ∈ Py, 1 ≤ f p := fun p hp => by
                dsimp only [f]
                have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
                  exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
                split_ifs
                · linarith [Real.one_le_rpow hp1 hσ_pos.le]
                · linarith
              have hsp : w (n - 1) = (sqfreePart (n - 1)).primeFactors.prod f *
                  (Py \ (sqfreePart (n - 1)).primeFactors).prod f := by
                dsimp only [w, f]
                rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hpf_sub]
              rw [hsp]
              have hge1 : 1 ≤ (Py \ (sqfreePart (n - 1)).primeFactors).prod f := by
                have hind : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ f p) → 1 ≤ s.prod f := by
                  intro s
                  induction s using Finset.induction_on with
                  | empty => intro _; simp
                  | insert a t hat ih =>
                    intro h1
                    rw [Finset.prod_insert hat]
                    have ha := h1 a (Finset.mem_insert_self a t)
                    have ht := ih fun p hp => h1 p (Finset.mem_insert_of_mem hp)
                    nlinarith
                exact hind _ fun p hp => hf1 p (Finset.sdiff_subset hp)
              have hnn : 0 ≤ (sqfreePart (n - 1)).primeFactors.prod f :=
                Finset.prod_nonneg fun p hp => by linarith [hf1 p (hpf_sub hp)]
              nlinarith
      have h20 : (20 : ℝ) ^ σ ≤ 20 := by
        calc (20 : ℝ) ^ σ ≤ (20 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ_le1
          _ = 20 := Real.rpow_one 20
      have hX_pow : ((X : ℝ) ^ (1 / 2 : ℝ)) ^ σ = Real.exp (1 / (10 * α)) := by
        rw [← Real.rpow_mul hXpos.le, Real.rpow_def_of_pos hXpos, hσ_def, hlogy_eq]
        congr 1
        field_simp [hα_pos.ne', hlogX_pos.ne']
        ring
      calc Real.exp (1 / (10 * α)) / 20
          ≤ Real.exp (1 / (10 * α)) / (20 : ℝ) ^ σ :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.rpow_pos_of_pos (by norm_num) _) h20
        _ = ((X : ℝ) ^ (1 / 2 : ℝ) / 20) ^ σ := by
            rw [Real.div_rpow (Real.rpow_nonneg hXpos.le _) (by norm_num), hX_pow]
        _ ≤ (sqfreePart (n - 1) : ℝ) ^ σ :=
            Real.rpow_le_rpow (by positivity) hsv_lb hσ_pos.le
        _ ≤ w (n - 1) := hsv_rpow_le
    have hmarkov : (S2.card : ℝ) * (Real.exp (1 / (10 * α)) / 20) ≤
        ∑ v ∈ Finset.Icc 1 X, w v := by
      let S2img := S2.image (fun n => n - 1)
      have hinj : Set.InjOn (fun n => n - 1) (S2 : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq
        have h1 : 1 ≤ n₁ := (Finset.mem_Icc.mp
          ((@Finset.mem_filter _ _ instS _ _).mp (Finset.mem_sdiff.mp hn₁).1).1).1
        have h2 : 1 ≤ n₂ := (Finset.mem_Icc.mp
          ((@Finset.mem_filter _ _ instS _ _).mp (Finset.mem_sdiff.mp hn₂).1).1).1
        omega
      have hsub : S2img ⊆ Finset.Icc 1 X := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨n, hn, rfl⟩
        have hnS := (@Finset.mem_filter _ _ instS _ _).mp (Finset.mem_sdiff.mp hn).1
        have hnI := Finset.mem_Icc.mp hnS.1
        have hn2 : 2 ≤ n := by
          have : (2 : ℝ) < (n : ℝ) := by
            have : (20 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
            linarith [hnS.2.1]
          exact_mod_cast this.le
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc (S2.card : ℝ) * (Real.exp (1 / (10 * α)) / 20)
          = ∑ _n ∈ S2, Real.exp (1 / (10 * α)) / 20 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ S2, w (n - 1) := Finset.sum_le_sum hlb
        _ = ∑ v ∈ S2img, w v := (Finset.sum_image hinj).symm
        _ ≤ ∑ v ∈ Finset.Icc 1 X, w v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hw_nonneg v
    have hcomb := hmarkov.trans hsum_w
    have hexp_pos : 0 < Real.exp (1 / (10 * α)) := Real.exp_pos _
    rw [show -1 / (10 * α) = -(1 / (10 * α)) by ring, Real.exp_neg]
    have hmul : (S2.card : ℝ) * Real.exp (1 / (10 * α)) ≤ 20 * Real.exp 10 * (X : ℝ) := by
      linarith
    calc (S2.card : ℝ)
        = (S2.card : ℝ) * Real.exp (1 / (10 * α)) * (Real.exp (1 / (10 * α)))⁻¹ := by
            field_simp [hexp_pos.ne']
      _ ≤ (20 * Real.exp 10 * (X : ℝ)) * (Real.exp (1 / (10 * α)))⁻¹ :=
            mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hexp_pos.le)
      _ = 20 * Real.exp 10 * (Real.exp (1 / (10 * α)))⁻¹ * (X : ℝ) := by ring
  have hsr : (S.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast hsplit
  change (S.card : ℝ) ≤ _
  linarith

end RankinSmooth

section TransferAndOneOne

/-- Yudin transfer lemma (Step 7c): a large prime factor of `s(n - 1)` forces `ℓ₁ = 1`. -/
theorem yudin_transfer_ell1_eq_one {n a p m ℓ₁ ℓ₂ c t j q : ℕ}
    (hn : n = a * p) (hmj : m - j = t * p)
    (ht1 : 1 ≤ t) (hta : t < a)
    (hℓ₁ : 1 ≤ ℓ₁) (hℓ₁n : ℓ₁ < n)
    (_hℓ₂ : 1 ≤ ℓ₂) (hℓ₂m : ℓ₂ < m) (hj : j < ℓ₂)
    (hq : q.Prime) (hq_odd : Odd ((n - 1).factorization q))
    (hℓ₁q : ℓ₁ < q) (hcq : c < q) (haℓq : a * ℓ₂ ≤ q)
    (hsq : IsSquare (n.descFactorial ℓ₁ * m.descFactorial ℓ₂ * c.factorial)) :
    ℓ₁ = 1 := by
  by_contra hne1
  have hℓ₁2 : 2 ≤ ℓ₁ := by omega
  have hqn1 : q ∣ (n - 1) := by
    apply (hq.dvd_iff_one_le_factorization (by omega)).mpr
    rcases hq_odd with ⟨k, hk⟩; omega
  have hv_B1 : (n.descFactorial ℓ₁).factorization q = (n - 1).factorization q := by
    rw [Nat.descFactorial_eq_prod_range]
    have hne : ∀ i ∈ Finset.range ℓ₁, n - i ≠ 0 := fun i hi => by
      have := Finset.mem_range.mp hi; omega
    rw [Nat.factorization_prod hne, finsupp_sum_apply']
    apply Finset.sum_eq_single 1
    · intro i hi hi1
      have hilt := Finset.mem_range.mp hi
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hqi
      rcases i with _ | i'
      · have hd1 : q ∣ 1 := by
          have := Nat.dvd_sub hqi hqn1
          rwa [Nat.sub_zero, show n - (n - 1) = 1 by omega] at this
        exact absurd (Nat.le_of_dvd one_pos hd1) (by linarith [hq.two_le])
      · have hi' : 1 ≤ i' := by omega
        have hdi : q ∣ i' := by
          have := Nat.dvd_sub hqn1 hqi
          rwa [show (n - 1) - (n - (i' + 1)) = i' by omega] at this
        have hle := Nat.le_of_dvd hi' hdi
        omega
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hv_c : c.factorial.factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_factorial_of_lt hq hcq)
  have hv_B2 : (m.descFactorial ℓ₂).factorization q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.descFactorial_eq_prod_range]
    intro hdvd
    rcases prime_dvd_finset_prod' hq hdvd with ⟨i, hi, hqi⟩
    have hilt := Finset.mem_range.mp hi
    have hz1 : (q : ℤ) ∣ ((n : ℤ) - 1) := by
      have := Int.natCast_dvd_natCast.mpr hqn1
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    have hz2 : (q : ℤ) ∣ ((m : ℤ) - (i : ℤ)) := by
      have := Int.natCast_dvd_natCast.mpr hqi
      rwa [Nat.cast_sub (by omega)] at this
    have hzlin : (q : ℤ) ∣ (a : ℤ) * ((m : ℤ) - (i : ℤ)) - (t : ℤ) * ((n : ℤ) - 1) :=
      dvd_sub (dvd_mul_of_dvd_right hz2 _) (dvd_mul_of_dvd_right hz1 _)
    have hm_eq : (m : ℤ) = (t : ℤ) * (p : ℤ) + (j : ℤ) := by
      have : m = t * p + j := by omega
      exact_mod_cast this
    have hn_eq : (n : ℤ) = (a : ℤ) * (p : ℤ) := by exact_mod_cast hn
    have hval : (a : ℤ) * ((m : ℤ) - (i : ℤ)) - (t : ℤ) * ((n : ℤ) - 1) =
        (a : ℤ) * ((j : ℤ) - (i : ℤ)) + (t : ℤ) := by
      rw [hm_eq, hn_eq]; ring
    rw [hval] at hzlin
    have hne0 : (a : ℤ) * ((j : ℤ) - (i : ℤ)) + (t : ℤ) ≠ 0 := by
      intro hz
      have hda : (a : ℤ) ∣ (t : ℤ) := ⟨-((j : ℤ) - (i : ℤ)), by linarith⟩
      have hdn : a ∣ t := Int.natCast_dvd_natCast.mp hda
      have hle := Nat.le_of_dvd ht1 hdn
      omega
    have hq_nat : q ∣ Int.natAbs ((a : ℤ) * ((j : ℤ) - (i : ℤ)) + (t : ℤ)) :=
      Int.natCast_dvd.mp hzlin
    have hpos_abs : 0 < Int.natAbs ((a : ℤ) * ((j : ℤ) - (i : ℤ)) + (t : ℤ)) :=
      Int.natAbs_pos.mpr hne0
    have hle_q : (q : ℤ) ≤ |((a : ℤ) * ((j : ℤ) - (i : ℤ)) + (t : ℤ))| := by
      have h1 : (q : ℤ) ≤ ((Int.natAbs ((a : ℤ) * ((j : ℤ) - (i : ℤ)) + (t : ℤ)) : ℕ) : ℤ) := by
        exact_mod_cast Nat.le_of_dvd hpos_abs hq_nat
      rwa [Int.natCast_natAbs] at h1
    have habs_lt : |((a : ℤ) * ((j : ℤ) - (i : ℤ)) + (t : ℤ))| < (a : ℤ) * (ℓ₂ : ℤ) := by
      rw [abs_lt]
      constructor <;> nlinarith
    have haℓz : (a : ℤ) * (ℓ₂ : ℤ) ≤ (q : ℤ) := by exact_mod_cast haℓq
    linarith
  have htot_ne : n.descFactorial ℓ₁ * m.descFactorial ℓ₂ * c.factorial ≠ 0 :=
    mul_ne_zero (mul_ne_zero (descFactorial_pos hℓ₁n.le).ne' (descFactorial_pos hℓ₂m.le).ne')
      (Nat.factorial_ne_zero c)
  have hv_tot : (n.descFactorial ℓ₁ * m.descFactorial ℓ₂ * c.factorial).factorization q =
      (n - 1).factorization q := by
    rw [Nat.factorization_mul (mul_ne_zero (descFactorial_pos hℓ₁n.le).ne'
      (descFactorial_pos hℓ₂m.le).ne') (Nat.factorial_ne_zero c),
      Nat.factorization_mul (descFactorial_pos hℓ₁n.le).ne' (descFactorial_pos hℓ₂m.le).ne',
      Finsupp.add_apply, Finsupp.add_apply, hv_B1, hv_B2, hv_c, add_zero, add_zero]
  rcases hsq with ⟨w, hw⟩
  have hw_ne : w ≠ 0 := fun h => by rw [h, mul_zero] at hw; exact htot_ne hw
  have hev : Even ((n - 1).factorization q) := by
    rw [← hv_tot, hw, Nat.factorization_mul hw_ne hw_ne, Finsupp.add_apply]
    exact ⟨w.factorization q, rfl⟩
  exact (Nat.not_odd_iff_even.mpr hev) hq_odd

/-- Unified exclusion of `ℓ₁ = ℓ₂ = 1` for both `k = 4` (`c = 0`) and `k = 5` (`c >= 1`). -/
theorem exclude_ell1_ell2_eq_one {n a p m c t : ℕ}
    (ha_good : goodA a) (hp : 1 ≤ p) (ht1 : 1 ≤ t) (hta : t < a)
    (hn : n = a * p) (hm : m = t * p)
    (hsq : IsSquare (n.descFactorial 1 * m.descFactorial 1 * c.factorial)) : False := by
  simp only [Nat.descFactorial_one] at hsq
  have hre : n * m * c.factorial = (a * c.factorial * t) * p ^ 2 := by
    rw [hn, hm]; ring
  rw [hre] at hsq
  have hsq' : IsSquare (a * c.factorial * t) := isSquare_cancel_sq hp hsq
  have heq : sqfreePart (a * c.factorial) = sqfreePart t :=
    isSquare_mul_implies_sqfreePart_eq (Nat.mul_pos ha_good.1 (Nat.factorial_pos c)) ht1 hsq'
  have hge : a ≤ sqfreePart (a * c.factorial) := ha_good.2.2 c
  have hle : sqfreePart t ≤ t := sqfreePart_le ht1
  omega

end TransferAndOneOne

end Conjectures.Erdos.P374Aux
