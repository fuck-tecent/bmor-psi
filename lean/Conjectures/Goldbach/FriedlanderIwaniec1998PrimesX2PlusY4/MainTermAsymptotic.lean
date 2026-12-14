import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.BasicSetup
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.CongruenceDensity

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-!
# Main Term Asymptotic and Local Density for Friedlander-Iwaniec (1998)

Defines the multiplicative local density `fiLocalDensity d = prod_{p | d} rho(p) / (p + 1)`
for odd squarefree `d`, the main scale `fiMainScale x = (4 / pi^2) * fiIntegral * x^(3/4)`,
proves the scaled lattice area Riemann sum bound, the odd Mobius reciprocal square sum
`sum_{k odd} mu(k) / k^2 = 8 / pi^2`, and the lattice point asymptotic for `fiOddRep`.
-/

/-- Local sieve density `g(d) = prod_{p | d} rho(p) / (p + 1)` for odd `d >= 1`, `0` otherwise. -/
noncomputable def fiLocalDensity (d : ℕ) : ℝ :=
  if d = 0 ∨ d % 2 = 0 then 0
  else ∏ p ∈ d.primeFactors, (rho p : ℝ) / ((p : ℝ) + 1)

/-- Main lattice-point scale `A(x) = (4 / pi^2) * fiIntegral * x^(3/4)`. -/
noncomputable def fiMainScale (x : ℝ) : ℝ :=
  (4 / Real.pi ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)

lemma cFI_mul_rpow_eq_pi_mul_fiMainScale (x : ℝ) :
    cFI * x ^ ((3 : ℝ) / 4) = Real.pi * fiMainScale x := by
  unfold cFI fiMainScale
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

lemma fiLocalDensity_one : fiLocalDensity 1 = 1 := by
  simp [fiLocalDensity]

lemma fiLocalDensity_nonneg (d : ℕ) : 0 ≤ fiLocalDensity d := by
  unfold fiLocalDensity
  split_ifs
  · exact le_rfl
  · refine Finset.prod_nonneg ?_
    intro p _
    positivity

lemma fiLocalDensity_le_one (d : ℕ) : fiLocalDensity d ≤ 1 := by
  unfold fiLocalDensity
  split_ifs
  · norm_num
  · have hstep : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
        ∏ p ∈ s, (rho p : ℝ) / ((p : ℝ) + 1) ≤ 1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat]
        have ha_prime : Nat.Prime a := hs a (Finset.mem_insert_self a t)
        have ha_le : (rho a : ℝ) / ((a : ℝ) + 1) ≤ 1 := by
          have hrho : (rho a : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two ha_prime
          have hp2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_prime.two_le
          rw [div_le_one (by linarith)]
          linarith
        have ha_nonneg : 0 ≤ (rho a : ℝ) / ((a : ℝ) + 1) := by positivity
        have ht_le : ∏ p ∈ t, (rho p : ℝ) / ((p : ℝ) + 1) ≤ 1 :=
          ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
        have ht_nonneg : 0 ≤ ∏ p ∈ t, (rho p : ℝ) / ((p : ℝ) + 1) :=
          Finset.prod_nonneg (fun _ _ => by positivity)
        nlinarith
    exact hstep d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

lemma fiLocalDensity_prime_odd {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) :
    fiLocalDensity p = (rho p : ℝ) / ((p : ℝ) + 1) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp2 : p % 2 ≠ 0 := by
    have := Nat.odd_iff.mp hodd
    omega
  unfold fiLocalDensity
  have hcond : ¬ (p = 0 ∨ p % 2 = 0) := by tauto
  simp only [hcond, ↓reduceIte, hp.primeFactors, Finset.prod_singleton]

lemma fiLocalDensity_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n)
    (hm : Odd m) (hn : Odd n) :
    fiLocalDensity (m * n) = fiLocalDensity m * fiLocalDensity n := by
  have hm0 : m ≠ 0 := by rcases hm with ⟨k, rfl⟩; omega
  have hn0 : n ≠ 0 := by rcases hn with ⟨k, rfl⟩; omega
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  have hm2 : m % 2 ≠ 0 := by have := Nat.odd_iff.mp hm; omega
  have hn2 : n % 2 ≠ 0 := by have := Nat.odd_iff.mp hn; omega
  have hmn_odd : Odd (m * n) := hm.mul hn
  have hmn2 : (m * n) % 2 ≠ 0 := by have := Nat.odd_iff.mp hmn_odd; omega
  unfold fiLocalDensity
  have hc1 : ¬ (m * n = 0 ∨ (m * n) % 2 = 0) := by tauto
  have hc2 : ¬ (m = 0 ∨ m % 2 = 0) := by tauto
  have hc3 : ¬ (n = 0 ∨ n % 2 = 0) := by tauto
  simp only [hc1, hc2, hc3, ↓reduceIte]
  rw [hcop.primeFactors_mul]
  exact Finset.prod_union hcop.disjoint_primeFactors

lemma fiLocalDensity_eq_rho_mul_phi_inv {d : ℕ} (hd : Squarefree d) (hodd : Odd d) :
    fiLocalDensity d =
      ((rho d : ℝ) / (d : ℝ)) * ((Nat.totient d : ℝ) / (d : ℝ)) *
        (∏ p ∈ d.primeFactors, (1 - 1 / ((p : ℝ) ^ 2))⁻¹) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hd2 : d % 2 ≠ 0 := by have := Nat.odd_iff.mp hodd; omega
  have hprod_d : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    have hnat : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd).symm
    conv_lhs => rw [hnat]
    rw [Nat.cast_prod]
  have hrho_d : (rho d : ℝ) = ∏ p ∈ d.primeFactors, (rho p : ℝ) := by
    exact_mod_cast rho_squarefree_eq_prod hd
  have hphi_d : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have hnat : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) := by
      rw [Nat.totient_eq_div_primeFactors_mul]
      have hsq : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd).symm
      rw [← hsq, Nat.div_self (Nat.pos_of_ne_zero hd0), one_mul]
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    exact Nat.cast_sub hp1
  unfold fiLocalDensity
  have hcond : ¬ (d = 0 ∨ d % 2 = 0) := by tauto
  simp only [hcond, ↓reduceIte]
  rw [hrho_d, hphi_d, hprod_d]
  rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hp_ne0 : (p : ℝ) ≠ 0 := by linarith
  have hp_sub : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp_add : (p : ℝ) + 1 ≠ 0 := by linarith
  have h1sub : (1 : ℝ) - 1 / (p : ℝ) ^ 2 = ((p : ℝ) - 1) * ((p : ℝ) + 1) / (p : ℝ) ^ 2 := by
    field_simp [hp_ne0]
    ring
  rw [h1sub]
  field_simp [hp_ne0, hp_sub, hp_add]

/-! ### Scaled lattice area Riemann sum bound -/

/-- Scaled area sum `sum_{b = 1}^{floor(x^(1/4) / k)} sqrt(x - (k * b)^4) / k`. -/
noncomputable def fiScaledAreaSum (x : ℝ) (k : ℕ) : ℝ :=
  ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / (k : ℝ)⌋₊,
    Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)

lemma sqrt_sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt (Real.sqrt x)) ^ 4 = x := by
  have h1 : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  calc
    (Real.sqrt (Real.sqrt x)) ^ 4 = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt x) ^ 2 := by rw [h1]
    _ = x := Real.sq_sqrt hx

lemma sqrt_mul_sqrt_sqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x * Real.sqrt (Real.sqrt x) = x ^ ((3 : ℝ) / 4) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hx, ← Real.rpow_add' hx (by norm_num)]
  norm_num

/-- Monotone Riemann sum sandwich for `fiScaledAreaSum x k` against
`(1 / k^2) * fiIntegral * x^(3/4)`. -/
theorem abs_fiScaledAreaSum_sub_le {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    |fiScaledAreaSum x k - (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)| ≤
      Real.sqrt x / (k : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  set R : ℝ := Real.sqrt (Real.sqrt x) with hR_def
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
  set M : ℝ := R / (k : ℝ) with hM_def
  have hM_pos : 0 < M := div_pos hR_pos hk_pos
  set B : ℕ := ⌊M⌋₊ with hB_def
  have hB_le : (B : ℝ) ≤ M := Nat.floor_le (le_of_lt hM_pos)
  have hM_lt : M < (B : ℝ) + 1 := Nat.lt_floor_add_one M
  -- Rewrite fiScaledAreaSum in terms of fiKernel (b / M)
  have hsum_eq :
      fiScaledAreaSum x k =
        (Real.sqrt x / (k : ℝ)) * ∑ b ∈ Finset.Icc 1 B, fiKernel ((b : ℝ) / M) := by
    unfold fiScaledAreaSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro b _
    unfold fiKernel
    have hR4 : R ^ 4 = x := sqrt_sqrt_pow_four hx0
    have hinside : x - ((k * b : ℕ) : ℝ) ^ 4 = x * (1 - ((b : ℝ) / M) ^ 4) := by
      have hkne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hRne : R ≠ 0 := ne_of_gt hR_pos
      push_cast
      rw [hM_def, ← hR4]
      field_simp [hkne, hRne]
    rw [hinside, Real.sqrt_mul hx0]
    ring
  -- Express main term via integral of fiKernel (t / M) on [0, M]
  have hint_scale :
      ∫ t in (0 : ℝ)..M, fiKernel (t / M) = M * fiIntegral := by
    have h1 := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := M) (f := fiKernel) (ne_of_gt hM_pos)
    simp only [zero_div, div_self (ne_of_gt hM_pos), smul_eq_mul] at h1
    exact h1
  have hmain_eq :
      (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4) =
        (Real.sqrt x / (k : ℝ)) * (∫ t in (0 : ℝ)..M, fiKernel (t / M)) := by
    rw [hint_scale, hM_def, ← sqrt_mul_sqrt_sqrt_eq_rpow hx0, ← hR_def]
    have hkne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    field_simp [hkne]
  have hf_int : ∀ a b : ℝ, IntervalIntegrable (fun t => fiKernel (t / M)) MeasureTheory.volume a b := by
    intro a b
    exact (fiKernel_continuous.comp (continuous_id.div_const M)).intervalIntegrable a b
  have hf_anti : AntitoneOn (fun t => fiKernel (t / M)) (Set.Icc 0 M) := by
    intro u hu v hv huv
    refine fiKernel_antitoneOn ?_ ?_ (div_le_div_of_nonneg_right huv (le_of_lt hM_pos))
    · exact ⟨div_nonneg hu.1 (le_of_lt hM_pos), (div_le_one hM_pos).mpr hu.2⟩
    · exact ⟨div_nonneg hv.1 (le_of_lt hM_pos), (div_le_one hM_pos).mpr hv.2⟩
  -- Upper bound: sum_{b=1}^B f(b) <= int_0^M f(t) dt
  have hupper : ∑ b ∈ Finset.Icc 1 B, fiKernel ((b : ℝ) / M) ≤ ∫ t in (0 : ℝ)..M, fiKernel (t / M) := by
    have hstep :
        ∑ b ∈ Finset.Icc 1 B, fiKernel ((b : ℝ) / M) ≤
          ∑ b ∈ Finset.Icc 1 B, ∫ t in ((b : ℝ) - 1)..(b : ℝ), fiKernel (t / M) := by
      refine Finset.sum_le_sum ?_
      intro b hb
      rw [Finset.mem_Icc] at hb
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.1
      have hbM : (b : ℝ) ≤ M := le_trans (by exact_mod_cast hb.2) hB_le
      have hmono : ∀ t ∈ Set.Icc ((b : ℝ) - 1) (b : ℝ),
          fiKernel ((b : ℝ) / M) ≤ fiKernel (t / M) := by
        intro t ht
        exact hf_anti ⟨by linarith [ht.1], le_trans ht.2 hbM⟩ ⟨by linarith, hbM⟩ ht.2
      have hi := intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const (hf_int _ _) hmono
      rw [intervalIntegral.integral_const, smul_eq_mul] at hi
      linarith
    have hsum_adj :
        ∑ b ∈ Finset.Icc 1 B, ∫ t in ((b : ℝ) - 1)..(b : ℝ), fiKernel (t / M) =
          ∫ t in (0 : ℝ)..(B : ℝ), fiKernel (t / M) := by
      have hbij :
          ∑ b ∈ Finset.Icc 1 B, ∫ t in ((b : ℝ) - 1)..(b : ℝ), fiKernel (t / M) =
            ∑ j ∈ Finset.range B, ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), fiKernel (t / M) := by
        refine Finset.sum_bij (fun b _ => b - 1) ?_ ?_ ?_ ?_
        · intro b hb; rw [Finset.mem_Icc] at hb; rw [Finset.mem_range]; omega
        · intro b₁ h1 b₂ h2 h; rw [Finset.mem_Icc] at h1 h2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro b hb
          rw [Finset.mem_Icc] at hb
          have h1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
            rw [Nat.cast_sub hb.1]; simp
          have h2 : ((b - 1 + 1 : ℕ) : ℝ) = (b : ℝ) := by
            rw [Nat.sub_add_cancel hb.1]
          rw [h1, h2]
      rw [hbij]
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun t => fiKernel (t / M)) (a := fun j : ℕ => (j : ℝ)) (n := B)
        (fun j _ => hf_int _ _)
      simpa using hadj
    have htail : 0 ≤ ∫ t in (B : ℝ)..M, fiKernel (t / M) :=
      intervalIntegral.integral_nonneg hB_le (fun t _ => fiKernel_nonneg _)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf_int 0 (B : ℝ)) (hf_int (B : ℝ) M)
    linarith
  -- Lower bound: int_0^M f(t) dt <= 1 + sum_{b=1}^B f(b)
  have hlower : ∫ t in (0 : ℝ)..M, fiKernel (t / M) ≤ 1 + ∑ b ∈ Finset.Icc 1 B, fiKernel ((b : ℝ) / M) := by
    by_cases hB0 : B = 0
    · have hM1 : M ≤ 1 := by
        have hlt : M < 1 := by simpa [hB0] using hM_lt
        linarith
      have hbd : ∫ t in (0 : ℝ)..M, fiKernel (t / M) ≤ ∫ _t in (0 : ℝ)..M, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (le_of_lt hM_pos) (hf_int 0 M)
          intervalIntegrable_const ?_
        intro t ht
        have h0 := hf_anti ⟨le_rfl, le_of_lt hM_pos⟩ ht ht.1
        have hf0 : fiKernel ((0 : ℝ) / M) = 1 := by simp [fiKernel]
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
      have hsum0 : ∑ b ∈ Finset.Icc 1 B, fiKernel ((b : ℝ) / M) = 0 := by simp [hB0]
      have hmul1 : (M - 0) * (1 : ℝ) = M := by ring
      linarith
    · have hBpos : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr hB0
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hf_int 0 (B : ℝ)) (hf_int (B : ℝ) M)
      have htail : ∫ t in (B : ℝ)..M, fiKernel (t / M) ≤ fiKernel ((B : ℝ) / M) := by
        have h1 : ∫ t in (B : ℝ)..M, fiKernel (t / M) ≤
            ∫ _t in (B : ℝ)..M, fiKernel ((B : ℝ) / M) := by
          refine intervalIntegral.integral_mono_on hB_le (hf_int _ _)
            intervalIntegrable_const ?_
          intro t ht
          exact hf_anti ⟨Nat.cast_nonneg B, hB_le⟩ ⟨le_trans (Nat.cast_nonneg B) ht.1, ht.2⟩ ht.1
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        have hlen : M - (B : ℝ) ≤ 1 := by linarith
        nlinarith [fiKernel_nonneg ((B : ℝ) / M)]
      have hmain_int :
          ∫ t in (0 : ℝ)..(B : ℝ), fiKernel (t / M) =
            ∑ j ∈ Finset.range B, ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), fiKernel (t / M) := by
        have hadj := intervalIntegral.sum_integral_adjacent_intervals
          (f := fun t => fiKernel (t / M)) (a := fun j : ℕ => (j : ℝ)) (n := B)
          (fun j _ => hf_int _ _)
        simpa using hadj.symm
      have hmain_le :
          ∑ j ∈ Finset.range B, ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), fiKernel (t / M) ≤
            ∑ j ∈ Finset.range B, fiKernel ((j : ℝ) / M) := by
        refine Finset.sum_le_sum ?_
        intro j hj
        rw [Finset.mem_range] at hj
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ M := le_trans (by exact_mod_cast Nat.succ_le_of_lt hj) hB_le
        have h1 : ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), fiKernel (t / M) ≤
            ∫ _t in (j : ℝ)..((j + 1 : ℕ) : ℝ), fiKernel ((j : ℝ) / M) := by
          refine intervalIntegral.integral_mono_on (by push_cast; linarith)
            (hf_int _ _) intervalIntegrable_const ?_
          intro t ht
          exact hf_anti ⟨Nat.cast_nonneg j, by push_cast at hj1; linarith⟩
            ⟨le_trans (Nat.cast_nonneg j) ht.1, le_trans ht.2 hj1⟩ ht.1
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        have hdiff : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
        rw [hdiff, one_mul] at h1
        exact h1
      have hshift :
          ∑ j ∈ Finset.range B, fiKernel ((j : ℝ) / M) + fiKernel ((B : ℝ) / M) =
            1 + ∑ b ∈ Finset.Icc 1 B, fiKernel ((b : ℝ) / M) := by
        have hr : Finset.range (B + 1) = insert 0 ((Finset.Icc 1 B)) := by
          ext n
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        have h0not : (0 : ℕ) ∉ Finset.Icc 1 B := by simp
        calc
          ∑ j ∈ Finset.range B, fiKernel ((j : ℝ) / M) + fiKernel ((B : ℝ) / M)
              = ∑ j ∈ Finset.range (B + 1), fiKernel ((j : ℝ) / M) := by
                rw [Finset.sum_range_succ]
          _ = fiKernel (((0 : ℕ) : ℝ) / M) + ∑ b ∈ Finset.Icc 1 B, fiKernel ((b : ℝ) / M) := by
                rw [hr, Finset.sum_insert h0not]
          _ = 1 + ∑ b ∈ Finset.Icc 1 B, fiKernel ((b : ℝ) / M) := by
                simp [fiKernel]
      linarith
  rw [hsum_eq, hmain_eq, ← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg x) (le_of_lt hk_pos))]
  have habs : |∑ b ∈ Finset.Icc 1 B, fiKernel ((b : ℝ) / M) - ∫ t in (0 : ℝ)..M, fiKernel (t / M)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  nlinarith [div_nonneg (Real.sqrt_nonneg x) (le_of_lt hk_pos)]

/-! ### Odd Mobius reciprocal square sum `sum_{k odd} mu(k) / k^2 = 8 / pi^2` -/

lemma summable_one_div_sq : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
  hasSum_zeta_two.summable

lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

lemma sum_moebius_divisors_real (n : ℕ) :
    (∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℝ)) = if n = 1 then 1 else 0 := by
  have h1 : (∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℤ)) = if n = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  rw [← Int.cast_sum, h1]
  split_ifs <;> norm_num

lemma hasSum_odd_one_div_sq :
    HasSum (fun m : ℕ => if Odd m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) (Real.pi ^ 2 / 8) := by
  have hzeta := hasSum_zeta_two
  have heven : HasSum (fun n : ℕ => (1 : ℝ) / ((2 * n : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    have h1 := hzeta.mul_left ((1 : ℝ) / 4)
    have heq : (fun n : ℕ => (1 : ℝ) / 4 * (1 / (n : ℝ) ^ 2)) =
        (fun n : ℕ => (1 : ℝ) / ((2 * n : ℕ) : ℝ) ^ 2) := by
      ext n
      push_cast
      ring
    rw [heq] at h1
    have hval : (1 : ℝ) / 4 * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 := by ring
    rwa [hval] at h1
  have heven_ind :
      HasSum (fun m : ℕ => if Even m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) (Real.pi ^ 2 / 24) := by
    have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by dsimp only at h; omega
    rw [← hinj.hasSum_iff (f := fun m : ℕ => if Even m then (1 : ℝ) / (m : ℝ) ^ 2 else 0)
      (by
        intro m hm
        have hne : ¬ Even m := by
          intro ⟨k, hk⟩
          exact hm ⟨k, by dsimp only; omega⟩
        simp [hne])]
    convert heven using 1
    ext n
    simp
  have hsub := hzeta.sub heven_ind
  have hval : Real.pi ^ 2 / 6 - Real.pi ^ 2 / 24 = Real.pi ^ 2 / 8 := by ring
  rw [hval] at hsub
  convert hsub using 1
  ext m
  by_cases hm : Even m
  · have hno : ¬ Odd m := Nat.not_odd_iff_even.mpr hm
    simp [hm, hno]
  · have ho : Odd m := Nat.not_even_iff_odd.mp hm
    simp [hm, ho]

lemma summable_odd_moebius_div_sq :
    Summable (fun k : ℕ => if Odd k then (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 else 0) := by
  refine Summable.of_norm_bounded summable_one_div_sq ?_
  intro k
  split_ifs
  · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
    exact div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _)
  · simp

/-- Tail bound `sum_{k > K} 1 / k^2 <= 2 / K` for `K >= 1`. -/
lemma tsum_tail_one_div_sq_le (K : ℕ) (hK : 1 ≤ K) :
    (∑' k : ℕ, if K < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) ≤ 2 / (K : ℝ) := by
  have hsum : Summable (fun k : ℕ => if K < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) :=
    summable_one_div_sq.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_rfl; positivity])
  have htele : ∀ N : ℕ, K ≤ N →
      (∑ k ∈ Finset.range (N + 1), if K < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) ≤ 2 / (K : ℝ) := by
    intro N hKN
    have hfilter :
        (∑ k ∈ Finset.range (N + 1), if K < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) =
          ∑ k ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hfilter]
    have hbound :
        ∑ k ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 ≤
          ∑ k ∈ Finset.Icc (K + 1) N, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
      have hksub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      rw [div_sub_div _ _ (ne_of_gt hksub) (ne_of_gt hk0)]
      rw [div_le_div_iff₀ (sq_pos_of_pos hk0) (mul_pos hksub hk0)]
      nlinarith
    have htele_sum :
        ∑ k ∈ Finset.Icc (K + 1) N, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 / (K : ℝ) := by
      induction N with
      | zero => omega
      | succ n ih =>
        by_cases hn : K ≤ n
        · have hIcc : Finset.Icc (K + 1) (n + 1) = insert (n + 1) (Finset.Icc (K + 1) n) := by
            ext m
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnot : n + 1 ∉ Finset.Icc (K + 1) n := by simp
          -- Direct telescoping by induction on length
          clear ih
          have hshift :
              ∑ k ∈ Finset.Icc (K + 1) (n + 1), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
                ∑ j ∈ Finset.range (n + 1 - K),
                  ((1 : ℝ) / ((K + j : ℕ) : ℝ) - 1 / ((K + j + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_bij (fun k _ => k - (K + 1)) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
            · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨K + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk
              rw [Finset.mem_Icc] at hk
              have h1 : ((K + (k - (K + 1)) : ℕ) : ℝ) = (k : ℝ) - 1 := by
                have : K + (k - (K + 1)) = k - 1 := by omega
                rw [this, Nat.cast_sub (by omega : 1 ≤ k)]; simp
              have h2 : ((K + (k - (K + 1)) + 1 : ℕ) : ℝ) = (k : ℝ) := by
                have : K + (k - (K + 1)) + 1 = k := by omega
                exact_mod_cast this
              rw [h1, h2]
          rw [hshift]
          have hts := Finset.sum_range_sub' (f := fun j : ℕ => (1 : ℝ) / ((K + j : ℕ) : ℝ)) (n + 1 - K)
          have hts' :
              ∑ j ∈ Finset.range (n + 1 - K),
                ((1 : ℝ) / ((K + j : ℕ) : ℝ) - 1 / ((K + j + 1 : ℕ) : ℝ)) =
                (1 : ℝ) / (K : ℝ) - 1 / ((K + (n + 1 - K) : ℕ) : ℝ) := by
            simpa [Nat.add_assoc] using hts
          rw [hts']
          have hpos : (0 : ℝ) ≤ 1 / ((K + (n + 1 - K) : ℕ) : ℝ) := by positivity
          linarith
        · have hEq : K = n + 1 := by omega
          have hempty : Finset.Icc (K + 1) (n + 1) = ∅ := by
            ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
          rw [hempty, Finset.sum_empty]
          positivity
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
    have h12 : (1 : ℝ) / (K : ℝ) ≤ 2 / (K : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hKpos)
    linarith
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat ?_
  filter_upwards [Filter.eventually_ge_atTop (K + 1)] with N hN
  have hN1 : K ≤ N - 1 := by omega
  have hEq : N = (N - 1) + 1 := by omega
  rw [hEq]
  exact htele (N - 1) hN1

/-- Exact identity `sum_{k odd} mu(k) / k^2 = 8 / pi^2`. -/
theorem hasSum_odd_moebius_div_sq :
    HasSum (fun k : ℕ => if Odd k then (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 else 0)
      (8 / Real.pi ^ 2) := by
  let f : ℕ → ℝ := fun k => if Odd k then (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 else 0
  let g : ℕ → ℝ := fun m => if Odd m then (1 : ℝ) / (m : ℝ) ^ 2 else 0
  have hf_sum : Summable f := summable_odd_moebius_div_sq
  have hg_has : HasSum g (Real.pi ^ 2 / 8) := hasSum_odd_one_div_sq
  have hprod_tendsto :
      Filter.Tendsto
        (fun N : ℕ => (∑ k ∈ Finset.range (N + 1), f k) * (∑ m ∈ Finset.range (N + 1), g m))
        Filter.atTop (nhds ((∑' k, f k) * (Real.pi ^ 2 / 8))) := by
    have h1 := (hf_sum.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := (hg_has.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    exact h1.mul h2
  have hprod_one :
      Filter.Tendsto
        (fun N : ℕ => (∑ k ∈ Finset.range (N + 1), f k) * (∑ m ∈ Finset.range (N + 1), g m))
        Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (8 * (Real.pi ^ 2 / 6) / ε + 1)
    have hM1 : 1 ≤ M := by
      have : (1 : ℝ) < (M : ℝ) := by
        have hpos : (0 : ℝ) < 8 * (Real.pi ^ 2 / 6) / ε := by positivity
        linarith
      exact_mod_cast le_of_lt this
    refine ⟨M ^ 2 + 1, fun N hN => ?_⟩
    rw [Real.dist_eq]
    have hN1 : 1 ≤ N := by nlinarith
    have hM_le_N : M ≤ N := by nlinarith
    -- Replace range (N + 1) with Icc 1 N since f 0 = 0 and g 0 = 0
    have hf0 : f 0 = 0 := by simp [f]
    have hg0 : g 0 = 0 := by simp [g]
    have hsum_f : ∑ k ∈ Finset.range (N + 1), f k = ∑ k ∈ Finset.Icc 1 N, f k := by
      have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp), hf0, zero_add]
    have hsum_g : ∑ m ∈ Finset.range (N + 1), g m = ∑ m ∈ Finset.Icc 1 N, g m := by
      have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp), hg0, zero_add]
    rw [hsum_f, hsum_g]
    have hexpand :
        (∑ k ∈ Finset.Icc 1 N, f k) * (∑ m ∈ Finset.Icc 1 N, g m) =
          ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N), f p.1 * g p.2 := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [Finset.mul_sum]
    rw [hexpand]
    set S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.1 * p.2 ≤ N)]
    have hmain : (∑ p ∈ S.filter (fun p => p.1 * p.2 ≤ N), f p.1 * g p.2) = 1 := by
      have hgroup :
          ∑ p ∈ S.filter (fun p => p.1 * p.2 ≤ N), f p.1 * g p.2 =
            ∑ n ∈ Finset.Icc 1 N,
              ∑ p ∈ (S.filter (fun p => p.1 * p.2 ≤ N)).filter (fun p => p.1 * p.2 = n),
                f p.1 * g p.2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)
          (t := Finset.Icc 1 N)]
        intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
      rw [hgroup]
      have hterm : ∀ n ∈ Finset.Icc 1 N,
          (∑ p ∈ (S.filter (fun p => p.1 * p.2 ≤ N)).filter (fun p => p.1 * p.2 = n),
            f p.1 * g p.2) = if n = 1 then 1 else 0 := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        by_cases hodd_n : Odd n
        · have hbij :
              ∑ p ∈ (S.filter (fun p => p.1 * p.2 ≤ N)).filter (fun p => p.1 * p.2 = n),
                f p.1 * g p.2 =
                ∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℝ) / (n : ℝ) ^ 2 := by
            refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
            · intro p hp
              simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
              exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, by omega⟩
            · intro p₁ h1 p₂ h2 heq
              simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
              have h2eq : p₁.2 = p₂.2 := by
                have hm : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by rw [h1.2, ← h2.2, heq]
                exact Nat.eq_of_mul_eq_mul_left h1.1.1.1.1 hm
              exact Prod.ext heq h2eq
            · intro k hk
              have hkn : k ∣ n := (Nat.mem_divisors.mp hk).1
              rcases hkn with ⟨m, hm⟩
              have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos ⟨m, hm⟩ hn.1
              have hm1 : 1 ≤ m := by
                by_contra h
                have : m = 0 := by omega
                rw [this, mul_zero] at hm
                omega
              have hkN : k ≤ N := le_trans (Nat.le_of_dvd hn.1 ⟨m, hm⟩) hn.2
              have hmN : m ≤ N := le_trans (Nat.le_of_dvd hn.1 ⟨k, by rw [mul_comm]; exact hm⟩) hn.2
              refine ⟨(k, m), ?_, rfl⟩
              simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
              exact ⟨⟨⟨⟨hk1, hkN⟩, ⟨hm1, hmN⟩⟩, by rw [← hm]; exact hn.2⟩, hm.symm⟩
            · intro p hp
              simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
              have hodd_p : Odd p.1 ∧ Odd p.2 := by
                have hm : Odd (p.1 * p.2) := by rwa [hp.2]
                exact Nat.odd_mul.mp hm
              simp only [f, g, hodd_p.1, hodd_p.2, ↓reduceIte]
              have hcast : ((p.1 : ℝ) * (p.2 : ℝ)) = (n : ℝ) := by exact_mod_cast hp.2
              rw [div_mul_div_comm, mul_one, ← mul_pow, hcast]
          rw [hbij, ← Finset.sum_div, sum_moebius_divisors_real n]
          split_ifs with h1
          · subst h1; norm_num
          · simp
        · have hne1 : n ≠ 1 := fun h1 => hodd_n (by rw [h1]; exact odd_one)
          simp only [hne1, ↓reduceIte]
          refine Finset.sum_eq_zero ?_
          intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          have hnot : ¬ (Odd p.1 ∧ Odd p.2) := by
            intro ⟨h1, h2⟩
            exact hodd_n (by rw [← hp.2]; exact h1.mul h2)
          by_cases h1 : Odd p.1
          · have h2 : ¬ Odd p.2 := fun h => hnot ⟨h1, h⟩
            simp [f, g, h2]
          · simp [f, g, h1]
      rw [Finset.sum_congr rfl hterm]
      simp [hN1]
    rw [hmain, add_sub_cancel_left]
    -- Bound the tail sum over p.1 * p.2 > N: either p.1 > M or p.2 > M
    have htail_le :
        |∑ p ∈ S.filter (fun p => ¬ p.1 * p.2 ≤ N), f p.1 * g p.2| ≤
          4 * (Real.pi ^ 2 / 6) / (M : ℝ) := by
      calc
        |∑ p ∈ S.filter (fun p => ¬ p.1 * p.2 ≤ N), f p.1 * g p.2|
            ≤ ∑ p ∈ S.filter (fun p => ¬ p.1 * p.2 ≤ N), |f p.1 * g p.2| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ S.filter (fun p => ¬ p.1 * p.2 ≤ N),
              ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
              refine Finset.sum_le_sum ?_
              intro p _
              rw [abs_mul]
              have hf_le : |f p.1| ≤ (1 : ℝ) / (p.1 : ℝ) ^ 2 := by
                dsimp only [f]
                split_ifs
                · rw [abs_div, abs_of_nonneg (sq_nonneg (p.1 : ℝ))]
                  exact div_le_div_of_nonneg_right (abs_moebius_le_one p.1) (sq_nonneg _)
                · simp
              have hg_le : |g p.2| ≤ (1 : ℝ) / (p.2 : ℝ) ^ 2 := by
                dsimp only [g]
                split_ifs
                · rw [abs_of_nonneg (by positivity)]
                · simp
              exact mul_le_mul hf_le hg_le (abs_nonneg _) (by positivity)
        _ ≤ ∑ p ∈ (S.filter (fun p => M < p.1) ∪ S.filter (fun p => M < p.2)),
              ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro p hp
              simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
              by_contra h
              push Not at h
              have h1 : p.1 ≤ M := h.1 hp.1
              have h2 : p.2 ≤ M := h.2 hp.1
              have hmul : p.1 * p.2 ≤ M * M := Nat.mul_le_mul h1 h2
              have hleN : p.1 * p.2 ≤ N := le_trans hmul (by nlinarith)
              exact hp.2 hleN
        _ ≤ (∑ p ∈ S.filter (fun p => M < p.1), ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) +
            (∑ p ∈ S.filter (fun p => M < p.2), ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) := by
              have hu := Finset.sum_union_inter
                (s₁ := S.filter (fun p => M < p.1)) (s₂ := S.filter (fun p => M < p.2))
                (f := fun p : ℕ × ℕ => ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2))
              have hinter : 0 ≤ ∑ p ∈ (S.filter (fun p => M < p.1) ∩ S.filter (fun p => M < p.2)),
                  ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) :=
                Finset.sum_nonneg (fun _ _ => by positivity)
              linarith
        _ ≤ (2 / (M : ℝ)) * (Real.pi ^ 2 / 6) + (Real.pi ^ 2 / 6) * (2 / (M : ℝ)) := by
              have hfull : (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) ≤ Real.pi ^ 2 / 6 := by
                rw [← hasSum_zeta_two.tsum_eq]
                exact summable_one_div_sq.sum_le_tsum (Finset.Icc 1 N) (fun _ _ => by positivity)
              have htail_one : (∑ k ∈ (Finset.Icc 1 N).filter (fun k => M < k), (1 : ℝ) / (k : ℝ) ^ 2) ≤
                  2 / (M : ℝ) := by
                have hsum_t : Summable (fun k : ℕ => if M < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) :=
                  summable_one_div_sq.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
                    (fun k => by split_ifs <;> [exact le_rfl; positivity])
                calc
                  ∑ k ∈ (Finset.Icc 1 N).filter (fun k => M < k), (1 : ℝ) / (k : ℝ) ^ 2
                      = ∑ k ∈ Finset.Icc 1 N, if M < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0 := by
                        rw [Finset.sum_filter]
                  _ ≤ ∑' k : ℕ, if M < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0 :=
                        hsum_t.sum_le_tsum (Finset.Icc 1 N) (fun _ _ => by split_ifs <;> positivity)
                  _ ≤ 2 / (M : ℝ) := tsum_tail_one_div_sq_le M hM1
              have hpart1 :
                  ∑ p ∈ S.filter (fun p => M < p.1), ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) =
                    (∑ k ∈ (Finset.Icc 1 N).filter (fun k => M < k), (1 : ℝ) / (k : ℝ) ^ 2) *
                    (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2) := by
                have hset : S.filter (fun p => M < p.1) =
                    ((Finset.Icc 1 N).filter (fun k => M < k)) ×ˢ (Finset.Icc 1 N) := by
                  ext p; simp only [S, Finset.mem_filter, Finset.mem_product]; tauto
                rw [hset, Finset.sum_product, Finset.sum_mul]
                refine Finset.sum_congr rfl ?_
                intro k _
                rw [Finset.mul_sum]
              have hpart2 :
                  ∑ p ∈ S.filter (fun p => M < p.2), ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) =
                    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) *
                    (∑ m ∈ (Finset.Icc 1 N).filter (fun m => M < m), (1 : ℝ) / (m : ℝ) ^ 2) := by
                have hset : S.filter (fun p => M < p.2) =
                    (Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N).filter (fun m => M < m)) := by
                  ext p; simp only [S, Finset.mem_filter, Finset.mem_product]; tauto
                rw [hset, Finset.sum_product, Finset.sum_mul]
                refine Finset.sum_congr rfl ?_
                intro k _
                rw [Finset.mul_sum]
              rw [hpart1, hpart2]
              have h1 := mul_le_mul htail_one hfull (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
              have h2 := mul_le_mul hfull htail_one (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
              linarith
        _ = 4 * (Real.pi ^ 2 / 6) / (M : ℝ) := by ring
    have hlt_eps : 4 * (Real.pi ^ 2 / 6) / (M : ℝ) < ε := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM1)
      rw [div_lt_iff₀ hMpos]
      have h1 : 4 * (Real.pi ^ 2 / 6) / ε < (M : ℝ) := by
        have hpos : (0 : ℝ) < 4 * (Real.pi ^ 2 / 6) / ε := by positivity
        have h8 : 8 * (Real.pi ^ 2 / 6) / ε = 2 * (4 * (Real.pi ^ 2 / 6) / ε) := by ring
        linarith [hM, hpos, h8]
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    exact lt_of_le_of_lt htail_le hlt_eps
  have heq : (∑' k, f k) * (Real.pi ^ 2 / 8) = 1 := tendsto_nhds_unique hprod_tendsto hprod_one
  have hval : (∑' k, f k) = 8 / Real.pi ^ 2 := by
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp [hpi] at heq ⊢
    linarith
  rw [← hval]
  exact hf_sum.hasSum

/-- Partial sum approximation for `sum_{k <= K, k odd} mu(k) / k^2` against `8 / pi^2`. -/
theorem abs_sum_odd_moebius_div_sq_sub_le (K : ℕ) (hK : 1 ≤ K) :
    |(∑ k ∈ (Finset.Icc 1 K).filter Odd, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) -
      8 / Real.pi ^ 2| ≤ 2 / (K : ℝ) := by
  let f : ℕ → ℝ := fun k => if Odd k then (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 else 0
  have hf_has : HasSum f (8 / Real.pi ^ 2) := hasSum_odd_moebius_div_sq
  have hsum_eq :
      (∑ k ∈ (Finset.Icc 1 K).filter Odd, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) =
        ∑ k ∈ Finset.range (K + 1), f k := by
    have hr : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp)]
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, zero_add, ← Finset.sum_filter]
  rw [hsum_eq, ← hf_has.tsum_eq]
  have hsplit :
      (∑' k : ℕ, f k) =
        (∑ k ∈ Finset.range (K + 1), f k) + (∑' k : ℕ, if K < k then f k else 0) := by
    have h1 := hf_has.summable.sum_add_tsum_compl (s := Finset.range (K + 1))
    have hcompl :
        (∑' x : ↥((Finset.range (K + 1) : Set ℕ)ᶜ), f x) =
          ∑' k : ℕ, if K < k then f k else 0 := by
      rw [tsum_subtype (s := (Finset.range (K + 1) : Set ℕ)ᶜ) (f := f)]
      refine tsum_congr ?_
      intro k
      simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt]
      by_cases hk : K < k
      · have hle : K + 1 ≤ k := by omega
        simp only [hle, hk, ↓reduceIte]
      · have hnot : ¬ K + 1 ≤ k := by omega
        simp only [hnot, hk, ↓reduceIte]
    rw [← hcompl]
    exact h1.symm
  have hdiff : (∑ k ∈ Finset.range (K + 1), f k) - (∑' k : ℕ, f k) =
      -(∑' k : ℕ, if K < k then f k else 0) := by linarith
  rw [hdiff, abs_neg]
  have htail_sum : Summable (fun k : ℕ => if K < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) :=
    summable_one_div_sq.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_rfl; positivity])
  have hftail_sum : Summable (fun k : ℕ => if K < k then f k else 0) := by
    refine Summable.of_norm_bounded htail_sum ?_
    intro k
    split_ifs with hk
    · dsimp only [f]
      split_ifs
      · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
        exact div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _)
      · simp
    · simp
  have habs_le : |∑' k : ℕ, if K < k then f k else 0| ≤
      ∑' k : ℕ, |if K < k then f k else 0| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hftail_sum.norm
  have hle_tail : (∑' k : ℕ, |if K < k then f k else 0|) ≤
      ∑' k : ℕ, if K < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0 := by
    refine hftail_sum.abs.tsum_le_tsum ?_ htail_sum
    intro k
    split_ifs with hk
    · dsimp only [f]
      split_ifs
      · rw [abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
        exact div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _)
      · simp
    · simp
  exact le_trans habs_le (le_trans hle_tail (tsum_tail_one_div_sq_le K hK))

/-! ### Main lattice-point count `fiOddCount` and its asymptotic -/

/-- Total odd coprime representation count `A(x) = sum_{1 <= n <= x} fiOddRep n`. -/
noncomputable def fiOddCount (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ)

/-- Harmonic sum bound `sum_{k=1}^K 1/k <= log K + 1` for `K >= 1`. -/
lemma sum_Icc_one_div_le_log_add_one (K : ℕ) (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) ≤ Real.log (K : ℝ) + 1 := by
  induction K with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hih := ih hn1
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div (ne_of_gt hn1_pos) (ne_of_gt hn_pos)]
        have h1 : (1 : ℝ) - ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
            Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
          have hinv := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
          rwa [inv_div] at hinv
        have h2 : (1 : ℝ) - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp [ne_of_gt hn1_pos]
          ring
        linarith
      linarith

/-- Scaled odd-parity lattice count for divisor `k >= 1`:
counts `(a', b') >= 1` with `Odd (a'^2 + b'^4)` and `(k a')^2 + (k b')^4 <= x`. -/
noncomputable def fiScaledOddCount (x : ℝ) (k : ℕ) : ℕ :=
  ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / (k : ℝ)⌋₊,
    ((Finset.Icc 1 ⌊Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊).filter
      (fun a => a % 2 = (1 - b % 2))).card

lemma abs_fiScaledOddCount_sub_half_area_le {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    |(fiScaledOddCount x k : ℝ) - (1 / 2) * fiScaledAreaSum x k| ≤
      2 * (Real.sqrt (Real.sqrt x) / (k : ℝ)) := by
  have hx0 : 0 ≤ x := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  set B : ℕ := ⌊Real.sqrt (Real.sqrt x) / (k : ℝ)⌋₊
  unfold fiScaledOddCount fiScaledAreaSum
  rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ b ∈ Finset.Icc 1 B,
        ((((Finset.Icc 1 ⌊Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊).filter
          (fun a => a % 2 = (1 - b % 2))).card : ℝ) -
          (1 / 2) * (Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)))|
        ≤ ∑ b ∈ Finset.Icc 1 B,
            |((((Finset.Icc 1 ⌊Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊).filter
              (fun a => a % 2 = (1 - b % 2))).card : ℝ) -
              (1 / 2) * (Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ Finset.Icc 1 B, (2 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro b _
          set y : ℝ := Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)
          have hy0 : 0 ≤ y := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hk_pos)
          set M : ℕ := ⌊y⌋₊
          have hM_le : (M : ℝ) ≤ y := Nat.floor_le hy0
          have hy_lt : y < (M : ℝ) + 1 := Nat.lt_floor_add_one y
          have hr_lt : 1 - b % 2 < 2 := by omega
          have hbd := card_Icc_mod_eq_bounds (m := 2) (r := 1 - b % 2) (M := M) (by decide) hr_lt
          have hdiv_lo : (M : ℝ) / 2 - 1 ≤ ((M / 2 : ℕ) : ℝ) := by
            have h1 : M < 2 * (M / 2) + 2 := by omega
            have h1r : (M : ℝ) < 2 * ((M / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast h1
            linarith
          have hdiv_hi : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
            have h1 : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
            have h1r : 2 * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
            linarith
          have hclo : ((M / 2 : ℕ) : ℝ) ≤
              (((Finset.Icc 1 M).filter (fun a => a % 2 = 1 - b % 2)).card : ℝ) := by
            exact_mod_cast hbd.1
          have hchi : (((Finset.Icc 1 M).filter (fun a => a % 2 = 1 - b % 2)).card : ℝ) ≤
              ((M / 2 : ℕ) : ℝ) + 1 := by
            exact_mod_cast hbd.2
          rw [abs_le]
          constructor <;> linarith
    _ = (B : ℝ) * 2 := by simp
    _ ≤ 2 * (Real.sqrt (Real.sqrt x) / (k : ℝ)) := by
          have hB_le : (B : ℝ) ≤ Real.sqrt (Real.sqrt x) / (k : ℝ) :=
            Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hk_pos))
          linarith

/-- Mobius inversion identity expressing `fiOddCount x` as a sum over odd `k <= x^(1/4)`
of `mu(k) * fiScaledOddCount x k`. -/
lemma fiOddCount_eq_sum_moebius {x : ℝ} (hx : 1 ≤ x) :
    fiOddCount x =
      ∑ k ∈ (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter Odd,
        (ArithmeticFunction.moebius k : ℝ) * (fiScaledOddCount x k : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  set A : ℕ := ⌊Real.sqrt x⌋₊
  set B : ℕ := ⌊Real.sqrt (Real.sqrt x)⌋₊
  -- Express fiOddCount x as card of coprime odd pairs
  set P_all : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 A) ×ˢ (Finset.Icc 1 B)).filter
      (fun p => Odd (p.1 ^ 2 + p.2 ^ 4) ∧ ((p.1 ^ 2 + p.2 ^ 4 : ℕ) : ℝ) ≤ x)
  have hcount_eq : fiOddCount x =
      ∑ p ∈ P_all, if Nat.Coprime p.1 p.2 then (1 : ℝ) else 0 := by
    unfold fiOddCount
    have hfib :
        ∑ p ∈ P_all.filter (fun p => Nat.Coprime p.1 p.2), (1 : ℝ) =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ∑ p ∈ (P_all.filter (fun p => Nat.Coprime p.1 p.2)).filter (fun p => p.1 ^ 2 + p.2 ^ 4 = n),
              (1 : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 4)
        (t := Finset.Icc 1 ⌊x⌋₊)]
      intro p hp
      simp only [P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      have hpos : 1 ≤ p.1 ^ 2 + p.2 ^ 4 := by
        have h1 : 1 ≤ p.1 ^ 2 := by nlinarith [hp.1.1.1.1]
        omega
      have hle : p.1 ^ 2 + p.2 ^ 4 ≤ ⌊x⌋₊ := Nat.le_floor hp.1.2.2
      exact ⟨hpos, hle⟩
    rw [← Finset.sum_filter, hfib]
    refine Finset.sum_congr rfl ?_
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    unfold fiOddRep fiOddRepSet
    congr 1
    ext p
    simp only [P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_fiRepSet_iff]
    constructor
    · rintro ⟨⟨ha1, hb1, heq⟩, hcop, hodd⟩
      have hnx : (n : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hn.2) (Nat.floor_le hx0)
      have hle : ((p.1 ^ 2 + p.2 ^ 4 : ℕ) : ℝ) ≤ x := by rw [heq]; exact hnx
      have ha2 : p.1 ≤ A := by
        refine Nat.le_floor ?_
        have hsq : ((p.1 : ℝ) ^ 2) ≤ x := by
          have : (p.1 ^ 2 : ℝ) + (p.2 ^ 4 : ℝ) ≤ x := by exact_mod_cast hle
          have h4nn : (0 : ℝ) ≤ (p.2 : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg p.2) 4
          linarith
        calc
          (p.1 : ℝ) = Real.sqrt ((p.1 : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg p.1)).symm
          _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hsq
      have hb2 : p.2 ≤ B := by
        refine Nat.le_floor ?_
        have h4 : ((p.2 : ℝ) ^ 4) ≤ x := by
          have : (p.1 ^ 2 : ℝ) + (p.2 ^ 4 : ℝ) ≤ x := by exact_mod_cast hle
          nlinarith [sq_nonneg (p.1 : ℝ)]
        have h2 : (p.2 : ℝ) ^ 2 ≤ Real.sqrt x := by
          have hsq : ((p.2 : ℝ) ^ 2) ^ 2 ≤ x := by linarith [show ((p.2 : ℝ) ^ 2) ^ 2 = (p.2 : ℝ) ^ 4 by ring]
          calc
            (p.2 : ℝ) ^ 2 = Real.sqrt (((p.2 : ℝ) ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg _)).symm
            _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hsq
        calc
          (p.2 : ℝ) = Real.sqrt ((p.2 : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg p.2)).symm
          _ ≤ Real.sqrt (Real.sqrt x) := Real.sqrt_le_sqrt h2
      exact ⟨⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hodd, hle⟩, hcop⟩, heq⟩
    · rintro ⟨⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hodd, _⟩, hcop⟩, heq⟩
      exact ⟨⟨ha1, hb1, heq⟩, hcop, hodd⟩
  rw [hcount_eq]
  -- Expand indicator of Coprime via Mobius sum over divisors of gcd(p.1, p.2)
  have hmob : ∀ p ∈ P_all,
      (if Nat.Coprime p.1 p.2 then (1 : ℝ) else 0) =
        ∑ k ∈ (Finset.Icc 1 B).filter Odd,
          if k ∣ p.1 ∧ k ∣ p.2 then (ArithmeticFunction.moebius k : ℝ) else 0 := by
    intro p hp
    simp only [P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    set g := Nat.gcd p.1 p.2
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 hp.1.1.1
    have hg_odd : Odd g := by
      rw [Nat.odd_iff]
      by_contra h
      have h2g : 2 ∣ g := Nat.dvd_of_mod_eq_zero (by omega)
      have h2a : 2 ∣ p.1 := dvd_trans h2g (Nat.gcd_dvd_left p.1 p.2)
      have h2b : 2 ∣ p.2 := dvd_trans h2g (Nat.gcd_dvd_right p.1 p.2)
      have h2sum : 2 ∣ p.1 ^ 2 + p.2 ^ 4 :=
        dvd_add (dvd_pow h2a (by decide)) (dvd_pow h2b (by decide))
      rcases hp.2.1 with ⟨m, hm⟩
      rcases h2sum with ⟨t, ht⟩
      omega
    have hdiv_eq :
        ((Finset.Icc 1 B).filter Odd).filter (fun k => k ∣ p.1 ∧ k ∣ p.2) = g.divisors := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨hk1, _⟩, _⟩, hk1d, hk2d⟩
        exact ⟨Nat.dvd_gcd hk1d hk2d, Nat.ne_of_gt hg_pos⟩
      · rintro ⟨hkg, _⟩
        have hk1d : k ∣ p.1 := dvd_trans hkg (Nat.gcd_dvd_left p.1 p.2)
        have hk2d : k ∣ p.2 := dvd_trans hkg (Nat.gcd_dvd_right p.1 p.2)
        have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkg hg_pos
        have hkB : k ≤ B := le_trans (Nat.le_of_dvd hp.1.2.1 hk2d) hp.1.2.2
        have hkodd : Odd k := by
          rcases hkg with ⟨m, hm⟩
          exact (Nat.odd_mul.mp (by rwa [← hm])).1
        exact ⟨⟨⟨hk1, hkB⟩, hkodd⟩, hk1d, hk2d⟩
    rw [← Finset.sum_filter, hdiv_eq, sum_moebius_divisors_real g]
  rw [Finset.sum_congr rfl hmob, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  -- Biject P_all.filter (k | p.1 ∧ k | p.2) with the scaled count fiScaledOddCount x k
  have hk_pos : 0 < k := hk.1.1
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  unfold fiScaledOddCount
  rw [← Finset.card_sigma]
  congr 1
  refine Finset.card_bij (fun (p : ℕ × ℕ) _ => (⟨p.2 / k, p.1 / k⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
  · intro p hp
    simp only [P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp.2.1 with ⟨a', ha'⟩
    rcases hp.2.2 with ⟨b', hb'⟩
    have ha'_eq : p.1 / k = a' := by rw [ha', Nat.mul_div_cancel_left _ hk_pos]
    have hb'_eq : p.2 / k = b' := by rw [hb', Nat.mul_div_cancel_left _ hk_pos]
    rw [Finset.mem_sigma, ha'_eq, hb'_eq]
    have ha'1 : 1 ≤ a' := by
      by_contra h; have : a' = 0 := by omega
      rw [this, mul_zero] at ha'; omega
    have hb'1 : 1 ≤ b' := by
      by_contra h; have : b' = 0 := by omega
      rw [this, mul_zero] at hb'; omega
    have hle_x : (((k * a') ^ 2 + (k * b') ^ 4 : ℕ) : ℝ) ≤ x := by
      rw [← ha', ← hb']; exact hp.1.2.2
    have hb'_le : b' ≤ ⌊Real.sqrt (Real.sqrt x) / (k : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hk_rpos]
      have hkb_le : ((k * b' : ℕ) : ℝ) ≤ Real.sqrt (Real.sqrt x) := by
        have h4 : ((k * b' : ℕ) : ℝ) ^ 4 ≤ x := by
          have : (((k * a') ^ 2 : ℕ) : ℝ) + (((k * b') ^ 4 : ℕ) : ℝ) ≤ x := by exact_mod_cast hle_x
          have h0 : (0 : ℝ) ≤ (((k * a') ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hpow : (((k * b') ^ 4 : ℕ) : ℝ) = ((k * b' : ℕ) : ℝ) ^ 4 := by push_cast; rfl
          linarith
        have h2 : ((k * b' : ℕ) : ℝ) ^ 2 ≤ Real.sqrt x := by
          have hsq : (((k * b' : ℕ) : ℝ) ^ 2) ^ 2 ≤ x := by linarith [show (((k * b' : ℕ) : ℝ) ^ 2) ^ 2 = ((k * b' : ℕ) : ℝ) ^ 4 by ring]
          calc
            ((k * b' : ℕ) : ℝ) ^ 2 = Real.sqrt ((((k * b' : ℕ) : ℝ) ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg _)).symm
            _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hsq
        calc
          ((k * b' : ℕ) : ℝ) = Real.sqrt (((k * b' : ℕ) : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
          _ ≤ Real.sqrt (Real.sqrt x) := Real.sqrt_le_sqrt h2
      push_cast at hkb_le
      linarith
    have ha'_le : a' ≤ ⌊Real.sqrt (x - ((k * b' : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hk_rpos]
      have hka_sq : ((k * a' : ℕ) : ℝ) ^ 2 ≤ x - ((k * b' : ℕ) : ℝ) ^ 4 := by
        have : (((k * a') ^ 2 : ℕ) : ℝ) + (((k * b') ^ 4 : ℕ) : ℝ) ≤ x := by exact_mod_cast hle_x
        push_cast at this ⊢
        linarith
      have hka_le : ((k * a' : ℕ) : ℝ) ≤ Real.sqrt (x - ((k * b' : ℕ) : ℝ) ^ 4) := by
        calc
          ((k * a' : ℕ) : ℝ) = Real.sqrt (((k * a' : ℕ) : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
          _ ≤ Real.sqrt (x - ((k * b' : ℕ) : ℝ) ^ 4) := Real.sqrt_le_sqrt hka_sq
      push_cast at hka_le ⊢
      nlinarith
    have hpar : a' % 2 = 1 - b' % 2 := by
      have hodd_sum : Odd ((k * a') ^ 2 + (k * b') ^ 4) := by rw [← ha', ← hb']; exact hp.1.2.1
      have hkmod : k % 2 = 1 := Nat.odd_iff.mp hk.2
      have hsum_mod : ((k * a') ^ 2 + (k * b') ^ 4) % 2 = 1 := Nat.odd_iff.mp hodd_sum
      have hka : (k * a') % 2 = a' % 2 := by rw [Nat.mul_mod, hkmod, one_mul, Nat.mod_mod]
      have hkb : (k * b') % 2 = b' % 2 := by rw [Nat.mul_mod, hkmod, one_mul, Nat.mod_mod]
      have hsq : ((k * a') ^ 2) % 2 = a' % 2 := by
        rw [Nat.pow_mod, hka]
        have : a' % 2 = 0 ∨ a' % 2 = 1 := by omega
        rcases this with h | h <;> simp [h]
      have h4 : ((k * b') ^ 4) % 2 = b' % 2 := by
        rw [Nat.pow_mod, hkb]
        have : b' % 2 = 0 ∨ b' % 2 = 1 := by omega
        rcases this with h | h <;> simp [h]
      rw [Nat.add_mod, hsq, h4] at hsum_mod
      omega
    exact ⟨Finset.mem_Icc.mpr ⟨hb'1, hb'_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha'1, ha'_le⟩, hpar⟩⟩
  · intro p₁ h1 p₂ h2 heq
    simp only [P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
    have h1eq : p₁.2 / k = p₂.2 / k := congrArg Sigma.fst heq
    have h2eq : p₁.1 / k = p₂.1 / k := by
      have := congrArg Sigma.snd heq
      simpa using this
    have hp1 : p₁.1 = p₂.1 := by
      rw [← Nat.mul_div_cancel' h1.2.1, ← Nat.mul_div_cancel' h2.2.1, h2eq]
    have hp2 : p₁.2 = p₂.2 := by
      rw [← Nat.mul_div_cancel' h1.2.2, ← Nat.mul_div_cancel' h2.2.2, h1eq]
    exact Prod.ext hp1 hp2
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hb1, hb2⟩, ⟨⟨ha1, ha2⟩, hpar⟩⟩
    refine ⟨(k * q.2, k * q.1), ?_, ?_⟩
    · simp only [P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hkb_le : ((k * q.1 : ℕ) : ℝ) ≤ Real.sqrt (Real.sqrt x) := by
        have h1 : (q.1 : ℝ) ≤ Real.sqrt (Real.sqrt x) / (k : ℝ) :=
          le_trans (Nat.cast_le.mpr hb2) (Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hk_rpos)))
        have h2 := (le_div_iff₀ hk_rpos).mp h1
        push_cast
        nlinarith
      have hkb4_le : ((k * q.1 : ℕ) : ℝ) ^ 4 ≤ x := by
        calc
          ((k * q.1 : ℕ) : ℝ) ^ 4 ≤ (Real.sqrt (Real.sqrt x)) ^ 4 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hkb_le 4
          _ = x := sqrt_sqrt_pow_four hx0
      have hka_le : ((k * q.2 : ℕ) : ℝ) ≤ Real.sqrt (x - ((k * q.1 : ℕ) : ℝ) ^ 4) := by
        have h1 : (q.2 : ℝ) ≤ Real.sqrt (x - ((k * q.1 : ℕ) : ℝ) ^ 4) / (k : ℝ) :=
          le_trans (Nat.cast_le.mpr ha2) (Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hk_rpos)))
        have h2 := (le_div_iff₀ hk_rpos).mp h1
        push_cast at h2 ⊢
        nlinarith
      have hle_x : (((k * q.2) ^ 2 + (k * q.1) ^ 4 : ℕ) : ℝ) ≤ x := by
        have hsq : ((k * q.2 : ℕ) : ℝ) ^ 2 ≤ x - ((k * q.1 : ℕ) : ℝ) ^ 4 := by
          calc
            ((k * q.2 : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt (x - ((k * q.1 : ℕ) : ℝ) ^ 4)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hka_le 2
            _ = x - ((k * q.1 : ℕ) : ℝ) ^ 4 := Real.sq_sqrt (by linarith)
        push_cast at hsq ⊢
        linarith
      have hka_A : k * q.2 ≤ A := by
        refine Nat.le_floor ?_
        have hsq : ((k * q.2 : ℕ) : ℝ) ^ 2 ≤ x := by
          have : (((k * q.2) ^ 2 : ℕ) : ℝ) + (((k * q.1) ^ 4 : ℕ) : ℝ) ≤ x := by exact_mod_cast hle_x
          push_cast at this ⊢
          have h4nn : (0 : ℝ) ≤ ((k : ℝ) * (q.1 : ℝ)) ^ 4 := pow_nonneg (by positivity) 4
          linarith
        calc
          ((k * q.2 : ℕ) : ℝ) = Real.sqrt (((k * q.2 : ℕ) : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
          _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hsq
      have hkb_B : k * q.1 ≤ B := Nat.le_floor hkb_le
      have hodd_sum : Odd ((k * q.2) ^ 2 + (k * q.1) ^ 4) := by
        rw [Nat.odd_iff]
        have hkmod : k % 2 = 1 := Nat.odd_iff.mp hk.2
        have hka : (k * q.2) % 2 = q.2 % 2 := by rw [Nat.mul_mod, hkmod, one_mul, Nat.mod_mod]
        have hkb : (k * q.1) % 2 = q.1 % 2 := by rw [Nat.mul_mod, hkmod, one_mul, Nat.mod_mod]
        have hsq : ((k * q.2) ^ 2) % 2 = q.2 % 2 := by
          rw [Nat.pow_mod, hka]
          have : q.2 % 2 = 0 ∨ q.2 % 2 = 1 := by omega
          rcases this with h | h <;> simp [h]
        have h4 : ((k * q.1) ^ 4) % 2 = q.1 % 2 := by
          rw [Nat.pow_mod, hkb]
          have : q.1 % 2 = 0 ∨ q.1 % 2 = 1 := by omega
          rcases this with h | h <;> simp [h]
        rw [Nat.add_mod, hsq, h4]
        omega
      exact ⟨⟨⟨⟨Nat.mul_pos hk_pos ha1, hka_A⟩, ⟨Nat.mul_pos hk_pos hb1, hkb_B⟩⟩, hodd_sum, hle_x⟩,
        dvd_mul_right k q.2, dvd_mul_right k q.1⟩
    · simp [Nat.mul_div_cancel_left _ hk_pos]

/-- Main lattice-point asymptotic: `|A(x) - (4 / pi^2) * fiIntegral * x^(3/4)| <= 5 * sqrt x * (log x + 1)`
for all `x >= 4`. -/
theorem abs_fiOddCount_sub_main_le {x : ℝ} (hx : 4 ≤ x) :
    |fiOddCount x - fiMainScale x| ≤ 5 * Real.sqrt x * (Real.log x + 1) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  set B : ℕ := ⌊Real.sqrt (Real.sqrt x)⌋₊
  have hR_ge1 : 1 ≤ Real.sqrt (Real.sqrt x) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hx0]; linarith
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg x)]
    linarith
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.lt_floor_add_one (Real.sqrt (Real.sqrt x))
    simp [B, h0] at this
    linarith)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  have hB_ge_half : Real.sqrt (Real.sqrt x) / 2 ≤ (B : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt (Real.sqrt x))
    have hB1r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    linarith
  have hfiInt_le1 : fiIntegral ≤ 1 := by
    unfold fiIntegral
    have h1 : ∫ t in (0 : ℝ)..1, fiKernel t ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num) (fiKernel_intervalIntegrable 0 1)
        intervalIntegrable_const ?_
      intro t ht
      unfold fiKernel
      have : 1 - t ^ 4 ≤ 1 := by nlinarith [pow_nonneg ht.1 4]
      calc
        Real.sqrt (1 - t ^ 4) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
        _ = 1 := Real.sqrt_one
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hfiInt_nonneg : 0 ≤ fiIntegral := le_of_lt fiIntegral_pos
  rw [fiOddCount_eq_sum_moebius hx1]
  set S_mu : ℝ := ∑ k ∈ (Finset.Icc 1 B).filter Odd,
    (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2
  have hdecomp :
      (∑ k ∈ (Finset.Icc 1 B).filter Odd,
        (ArithmeticFunction.moebius k : ℝ) * (fiScaledOddCount x k : ℝ)) - fiMainScale x =
      (∑ k ∈ (Finset.Icc 1 B).filter Odd,
        (ArithmeticFunction.moebius k : ℝ) *
          ((fiScaledOddCount x k : ℝ) - (1 / (2 * (k : ℝ) ^ 2)) * fiIntegral * x ^ ((3 : ℝ) / 4))) +
      ((1 / 2) * fiIntegral * x ^ ((3 : ℝ) / 4)) * (S_mu - 8 / Real.pi ^ 2) := by
    unfold fiMainScale
    dsimp only [S_mu]
    rw [mul_sub, Finset.mul_sum]
    have hsum_sub :
        (∑ k ∈ (Finset.Icc 1 B).filter Odd,
          (ArithmeticFunction.moebius k : ℝ) *
            ((fiScaledOddCount x k : ℝ) - (1 / (2 * (k : ℝ) ^ 2)) * fiIntegral * x ^ ((3 : ℝ) / 4))) =
        (∑ k ∈ (Finset.Icc 1 B).filter Odd,
          (ArithmeticFunction.moebius k : ℝ) * (fiScaledOddCount x k : ℝ)) -
        (∑ k ∈ (Finset.Icc 1 B).filter Odd,
          (1 / 2) * fiIntegral * x ^ ((3 : ℝ) / 4) *
            ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    rw [hsum_sub]
    ring
  rw [hdecomp]
  have htri := abs_add_le
    (∑ k ∈ (Finset.Icc 1 B).filter Odd,
      (ArithmeticFunction.moebius k : ℝ) *
        ((fiScaledOddCount x k : ℝ) - (1 / (2 * (k : ℝ) ^ 2)) * fiIntegral * x ^ ((3 : ℝ) / 4)))
    (((1 / 2) * fiIntegral * x ^ ((3 : ℝ) / 4)) * (S_mu - 8 / Real.pi ^ 2))
  -- Bound Part 1: sum over k <= B
  have hpart1 :
      |∑ k ∈ (Finset.Icc 1 B).filter Odd,
        (ArithmeticFunction.moebius k : ℝ) *
          ((fiScaledOddCount x k : ℝ) - (1 / (2 * (k : ℝ) ^ 2)) * fiIntegral * x ^ ((3 : ℝ) / 4))| ≤
      (5 / 2) * Real.sqrt x * (Real.log x + 1) := by
    calc
      |∑ k ∈ (Finset.Icc 1 B).filter Odd,
        (ArithmeticFunction.moebius k : ℝ) *
          ((fiScaledOddCount x k : ℝ) - (1 / (2 * (k : ℝ) ^ 2)) * fiIntegral * x ^ ((3 : ℝ) / 4))|
          ≤ ∑ k ∈ (Finset.Icc 1 B).filter Odd,
              |(ArithmeticFunction.moebius k : ℝ) *
                ((fiScaledOddCount x k : ℝ) - (1 / (2 * (k : ℝ) ^ 2)) * fiIntegral * x ^ ((3 : ℝ) / 4))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ (Finset.Icc 1 B).filter Odd, (5 / 2) * (Real.sqrt x / (k : ℝ)) := by
            refine Finset.sum_le_sum ?_
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk
            rw [abs_mul]
            have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := abs_moebius_le_one k
            have h1 := abs_fiScaledOddCount_sub_half_area_le hx1 hk.1.1
            have h2 := abs_fiScaledAreaSum_sub_le hx1 hk.1.1
            have hcomb :
                |(fiScaledOddCount x k : ℝ) - (1 / (2 * (k : ℝ) ^ 2)) * fiIntegral * x ^ ((3 : ℝ) / 4)| ≤
                  2 * (Real.sqrt (Real.sqrt x) / (k : ℝ)) + (1 / 2) * (Real.sqrt x / (k : ℝ)) := by
              have hsplit :
                  (fiScaledOddCount x k : ℝ) - (1 / (2 * (k : ℝ) ^ 2)) * fiIntegral * x ^ ((3 : ℝ) / 4) =
                    ((fiScaledOddCount x k : ℝ) - (1 / 2) * fiScaledAreaSum x k) +
                    (1 / 2) * (fiScaledAreaSum x k - (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)) := by
                ring
              rw [hsplit]
              calc
                |((fiScaledOddCount x k : ℝ) - (1 / 2) * fiScaledAreaSum x k) +
                    (1 / 2) * (fiScaledAreaSum x k - (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4))|
                    ≤ |(fiScaledOddCount x k : ℝ) - (1 / 2) * fiScaledAreaSum x k| +
                      |(1 / 2) * (fiScaledAreaSum x k - (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4))| :=
                      abs_add_le _ _
                _ = |(fiScaledOddCount x k : ℝ) - (1 / 2) * fiScaledAreaSum x k| +
                      (1 / 2) * |fiScaledAreaSum x k - (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)| := by
                      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
                _ ≤ 2 * (Real.sqrt (Real.sqrt x) / (k : ℝ)) + (1 / 2) * (Real.sqrt x / (k : ℝ)) := by
                      linarith
            have hss_le : Real.sqrt (Real.sqrt x) ≤ Real.sqrt x := by
              have h1x : 1 ≤ Real.sqrt x := by
                rw [Real.le_sqrt (by norm_num) hx0]; linarith
              have hsq : Real.sqrt x ≤ (Real.sqrt x) ^ 2 := by nlinarith
              calc
                Real.sqrt (Real.sqrt x) ≤ Real.sqrt ((Real.sqrt x) ^ 2) := Real.sqrt_le_sqrt hsq
                _ = Real.sqrt x := Real.sqrt_sq (Real.sqrt_nonneg x)
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1.1
            have hcomb2 :
                |(fiScaledOddCount x k : ℝ) - (1 / (2 * (k : ℝ) ^ 2)) * fiIntegral * x ^ ((3 : ℝ) / 4)| ≤
                  (5 / 2) * (Real.sqrt x / (k : ℝ)) := by
              have hdiv : Real.sqrt (Real.sqrt x) / (k : ℝ) ≤ Real.sqrt x / (k : ℝ) :=
                div_le_div_of_nonneg_right hss_le (le_of_lt hk_pos)
              linarith
            nlinarith [abs_nonneg ((fiScaledOddCount x k : ℝ) - (1 / (2 * (k : ℝ) ^ 2)) * fiIntegral * x ^ ((3 : ℝ) / 4))]
      _ ≤ ∑ k ∈ Finset.Icc 1 B, (5 / 2) * (Real.sqrt x / (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (5 / 2) * Real.sqrt x * (∑ k ∈ Finset.Icc 1 B, (1 : ℝ) / (k : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k _
            ring
      _ ≤ (5 / 2) * Real.sqrt x * (Real.log (B : ℝ) + 1) := by
            have hhar := sum_Icc_one_div_le_log_add_one B hB1
            nlinarith [Real.sqrt_nonneg x]
      _ ≤ (5 / 2) * Real.sqrt x * (Real.log x + 1) := by
            have hB_le_x : (B : ℝ) ≤ x := by
              have hB_le_R : (B : ℝ) ≤ Real.sqrt (Real.sqrt x) := Nat.floor_le (Real.sqrt_nonneg _)
              have hR_le_s : Real.sqrt (Real.sqrt x) ≤ Real.sqrt x := by
                have h1x : 1 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx0]; linarith
                have hsq : Real.sqrt x ≤ (Real.sqrt x) ^ 2 := by nlinarith
                calc
                  Real.sqrt (Real.sqrt x) ≤ Real.sqrt ((Real.sqrt x) ^ 2) := Real.sqrt_le_sqrt hsq
                  _ = Real.sqrt x := Real.sqrt_sq (Real.sqrt_nonneg x)
              have hs_le_x : Real.sqrt x ≤ x := by
                have hsq : x ≤ x ^ 2 := by nlinarith
                calc
                  Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt hsq
                  _ = x := Real.sqrt_sq hx0
              linarith
            have hlog : Real.log (B : ℝ) ≤ Real.log x := Real.log_le_log hB_pos hB_le_x
            nlinarith [Real.sqrt_nonneg x]
  -- Bound Part 2: Mobius tail
  have hpart2 :
      |((1 / 2) * fiIntegral * x ^ ((3 : ℝ) / 4)) * (S_mu - 8 / Real.pi ^ 2)| ≤
        2 * Real.sqrt x := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hmu_tail := abs_sum_odd_moebius_div_sq_sub_le B hB1
    have h1 : (1 / 2) * fiIntegral * x ^ ((3 : ℝ) / 4) * |S_mu - 8 / Real.pi ^ 2| ≤
        (1 / 2) * 1 * (Real.sqrt x * Real.sqrt (Real.sqrt x)) * (2 / (B : ℝ)) := by
      rw [sqrt_mul_sqrt_sqrt_eq_rpow hx0]
      have hcoef : (1 / 2) * fiIntegral * x ^ ((3 : ℝ) / 4) ≤ (1 / 2) * 1 * x ^ ((3 : ℝ) / 4) := by
        nlinarith [Real.rpow_nonneg hx0 ((3 : ℝ) / 4)]
      exact mul_le_mul hcoef hmu_tail (abs_nonneg _) (by positivity)
    have h2 : (1 / 2) * 1 * (Real.sqrt x * Real.sqrt (Real.sqrt x)) * (2 / (B : ℝ)) ≤
        2 * Real.sqrt x := by
      have hdiv : Real.sqrt (Real.sqrt x) / (B : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hB_pos]
        linarith
      have heq : (1 / 2) * 1 * (Real.sqrt x * Real.sqrt (Real.sqrt x)) * (2 / (B : ℝ)) =
          Real.sqrt x * (Real.sqrt (Real.sqrt x) / (B : ℝ)) := by ring
      rw [heq]
      nlinarith [Real.sqrt_nonneg x]
    linarith
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  nlinarith [Real.sqrt_nonneg x]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
