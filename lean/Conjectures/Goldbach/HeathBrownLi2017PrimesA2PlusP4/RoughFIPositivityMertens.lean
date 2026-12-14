import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.HarmanSieveCore
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeAPBounds

/-!
# Mertens Asymptotics for Odd-Prime Local Density Product

Using `thetaAP_grh_bound` for `q = 4, a = 1`, we prove power-saving Mertens
asymptotics for:
1. `sum_{y <= p < z, p prime} rho(p) / p = log(log z / log y) + O(y^(-7/32))`
2. `sieveProd z = prod_{p in oddPrimesLt z} (1 - rho(p) / p)`
3. Ratio bounds `sieveProd y / sieveProd z = (log z / log y) * exp(O(y^(-7/32)))`
4. Global lower and upper bounds `c / log z <= sieveProd z <= C / log z`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section SieveProdBasic

/-- Local density Euler product over odd primes strictly less than `z`. -/
noncomputable def sieveProd (z : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesLt z, (1 - (rho p : ℝ) / (p : ℝ))

lemma sieveProd_factor_pos {z p : ℕ} (hp : p ∈ oddPrimesLt z) :
    0 < 1 - (rho p : ℝ) / (p : ℝ) := by
  simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hrho : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two hp.2
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
  have hdiv : (rho p : ℝ) / (p : ℝ) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  linarith

lemma sieveProd_factor_le_one {p : ℕ} :
    1 - (rho p : ℝ) / (p : ℝ) ≤ 1 := by
  have hnn : 0 ≤ (rho p : ℝ) / (p : ℝ) := by positivity
  linarith

lemma sieveProd_pos (z : ℕ) : 0 < sieveProd z := by
  unfold sieveProd
  exact Finset.prod_pos (fun p hp => sieveProd_factor_pos hp)

private lemma finset_prod_le_one_of_bounds {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have ht1 : ∏ i ∈ t, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

lemma sieveProd_le_one (z : ℕ) : sieveProd z ≤ 1 := by
  unfold sieveProd
  exact finset_prod_le_one_of_bounds _ _
    (fun p hp => (sieveProd_factor_pos hp).le)
    (fun _ _ => sieveProd_factor_le_one)

lemma sieveProd_antitone {y z : ℕ} (hyz : y ≤ z) : sieveProd z ≤ sieveProd y := by
  unfold sieveProd
  have hsub : oddPrimesLt y ⊆ oddPrimesLt z := by
    intro p hp
    simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  rw [← Finset.prod_sdiff hsub]
  have hrest_le : ∏ p ∈ oddPrimesLt z \ oddPrimesLt y, (1 - (rho p : ℝ) / (p : ℝ)) ≤ 1 :=
    finset_prod_le_one_of_bounds _ _
      (fun p hp => (sieveProd_factor_pos (Finset.mem_sdiff.mp hp).1).le)
      (fun _ _ => sieveProd_factor_le_one)
  have hy_pos : 0 < ∏ p ∈ oddPrimesLt y, (1 - (rho p : ℝ) / (p : ℝ)) := sieveProd_pos y
  nlinarith

lemma oddPrimesLt_sdiff_eq {y z : ℕ} (hy : 3 ≤ y) (_hyz : y ≤ z) :
    oddPrimesLt z \ oddPrimesLt y = (Finset.Icc y (z - 1)).filter Nat.Prime := by
  ext p
  simp only [oddPrimesLt, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hp3, hpz⟩, hpr⟩, hnot⟩
    refine ⟨⟨?_, hpz⟩, hpr⟩
    by_contra hlt
    exact hnot ⟨⟨hp3, by omega⟩, hpr⟩
  · rintro ⟨⟨hpy, hpz⟩, hpr⟩
    refine ⟨⟨⟨by omega, hpz⟩, hpr⟩, ?_⟩
    rintro ⟨⟨_, hle⟩, _⟩
    omega

lemma sieveProd_div_eq_prod {y z : ℕ} (hy : 3 ≤ y) (hyz : y ≤ z) :
    sieveProd z / sieveProd y =
      ∏ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (1 - (rho p : ℝ) / (p : ℝ)) := by
  have hsub : oddPrimesLt y ⊆ oddPrimesLt z := by
    intro p hp
    simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have hy_ne : sieveProd y ≠ 0 := (sieveProd_pos y).ne'
  rw [div_eq_iff hy_ne]
  unfold sieveProd
  rw [← oddPrimesLt_sdiff_eq hy hyz, Finset.prod_sdiff hsub]

end SieveProdBasic

section ElementaryAnalysisHelpers

private lemma log_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    u ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
  have h1u_pos : 0 < 1 - u := by linarith
  constructor
  · have hle : Real.log (1 - u) ≤ -u := by
      have := Real.log_le_sub_one_of_pos h1u_pos
      linarith
    linarith
  · have hinv : 1 - u = (1 + u / (1 - u))⁻¹ := by
      field_simp
      ring
    have hlog_neg : -Real.log (1 - u) = Real.log (1 + u / (1 - u)) := by
      conv_lhs => rw [hinv]
      rw [Real.log_inv, neg_neg]
    rw [hlog_neg]
    have hpos : 0 < 1 + u / (1 - u) := by positivity
    have hle : Real.log (1 + u / (1 - u)) ≤ u / (1 - u) := by
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have hdiv_le : u / (1 - u) ≤ u + 2 * u ^ 2 := by
      rw [div_le_iff₀ h1u_pos]
      have hsq : u ^ 2 * (1 - 2 * u) ≥ 0 := mul_nonneg (sq_nonneg u) (by linarith)
      nlinarith
    exact hle.trans hdiv_le

private lemma log_log_step_bounds {n : ℕ} (hn : 4 ≤ n) :
    Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
      1 / ((n : ℝ) * Real.log (n : ℝ)) ∧
    1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  have hlog_step_ub : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
    have hdiv_pos : 0 < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := div_pos hn1_pos hn_pos
    have hle := Real.log_le_sub_one_of_pos hdiv_pos
    have heq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      push_cast; field_simp; ring
    linarith
  have hlog_step_lb : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
    have hdiv_pos : 0 < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := div_pos hn_pos hn1_pos
    have hle := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hle
    have heq : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    linarith
  constructor
  · rw [← Real.log_div hlogn1_pos.ne' hlogn_pos.ne']
    have hpos : 0 < Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) := div_pos hlogn1_pos hlogn_pos
    have hle := Real.log_le_sub_one_of_pos hpos
    have heq : Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      field_simp
    have h1 : (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) ≤
        (1 / (n : ℝ)) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right hlog_step_ub hlogn_pos.le
    have h2 : (1 / (n : ℝ)) / Real.log (n : ℝ) = 1 / ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [div_div]
    linarith
  · have hpos : 0 < Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := div_pos hlogn_pos hlogn1_pos
    have hle := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div hlogn_pos.ne' hlogn1_pos.ne'] at hle
    have heq : 1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) := by
      field_simp
    have h1 : (1 / ((n + 1 : ℕ) : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) ≤
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hlog_step_lb hlogn1_pos.le
    have h2 : (1 / ((n + 1 : ℕ) : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) =
        1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
      rw [div_div]
    linarith

lemma sum_inv_n_log_n_bounds {y z : ℕ} (hy : 5 ≤ y) (hyz : y ≤ z) :
    Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) ≤
      ∑ n ∈ Finset.Icc y (z - 1), 1 / ((n : ℝ) * Real.log (n : ℝ)) ∧
    ∑ n ∈ Finset.Icc y (z - 1), 1 / ((n : ℝ) * Real.log (n : ℝ)) ≤
      Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) + 1 / ((y : ℝ) * Real.log (y : ℝ)) := by
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  rw [Real.log_div hlogz_pos.ne' hlogy_pos.ne']
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hyz
  induction k with
  | zero =>
    have hempty : Finset.Icc y (y + 0 - 1) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
    have hnn : 0 ≤ 1 / ((y : ℝ) * Real.log (y : ℝ)) := by positivity
    simp only [Nat.add_zero, sub_self, zero_add]
    exact ⟨le_rfl, hnn⟩
  | succ m ih =>
    have hlogm_pos : 0 < Real.log ((y + m : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < y + m))
    have hih := ih (by omega) hlogm_pos
    have hIcc : Finset.Icc y (y + (m + 1) - 1) = insert (y + m) (Finset.Icc y (y + m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : y + m ∉ Finset.Icc y (y + m - 1) := by simp only [Finset.mem_Icc]; omega
    have hstep := log_log_step_bounds (n := y + m) (by omega)
    have hcast : ((y + (m + 1) : ℕ) : ℝ) = (((y + m) + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    constructor
    · rw [hIcc, Finset.sum_insert hnot]
      linarith [hih.1, hstep.1]
    · by_cases hm0 : m = 0
      · subst hm0
        rw [hIcc, Finset.sum_insert hnot]
        have hempty : Finset.Icc y (y + 0 - 1) = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.sum_empty, add_zero, Nat.add_zero]
        have hstep_pos : 0 ≤ Real.log (Real.log ((y + 1 : ℕ) : ℝ)) - Real.log (Real.log (y : ℝ)) := by
          have := hstep.2
          have hnn : 0 ≤ 1 / (((y + 1 : ℕ) : ℝ) * Real.log ((y + 1 : ℕ) : ℝ)) := by positivity
          simpa using hnn.trans this
        linarith
      · have htail : ∀ k : ℕ, 1 ≤ k →
            ∑ n ∈ Finset.Icc (y + 1) (y + k), 1 / ((n : ℝ) * Real.log (n : ℝ)) ≤
              Real.log (Real.log ((y + k : ℕ) : ℝ)) - Real.log (Real.log (y : ℝ)) := by
          intro k
          induction k with
          | zero => intro h; omega
          | succ r ihr =>
            intro _
            by_cases hr0 : r = 0
            · subst hr0
              simp only [Finset.Icc_self, Finset.sum_singleton]
              exact (log_log_step_bounds (n := y) (by omega)).2
            · have hIcc2 : Finset.Icc (y + 1) (y + (r + 1)) =
                  insert (y + r + 1) (Finset.Icc (y + 1) (y + r)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot2 : y + r + 1 ∉ Finset.Icc (y + 1) (y + r) := by
                simp only [Finset.mem_Icc]; omega
              rw [hIcc2, Finset.sum_insert hnot2]
              have hs := (log_log_step_bounds (n := y + r) (by omega)).2
              have hc : ((y + (r + 1) : ℕ) : ℝ) = (((y + r) + 1 : ℕ) : ℝ) := by push_cast; ring
              rw [hc]
              linarith [ihr (by omega), hs]
        have hsplit : Finset.Icc y (y + (m + 1) - 1) =
            insert y (Finset.Icc (y + 1) (y + m)) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hy_not : y ∉ Finset.Icc (y + 1) (y + m) := by simp only [Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert hy_not]
        have hmono : Real.log (Real.log ((y + m : ℕ) : ℝ)) ≤
            Real.log (Real.log (((y + m) + 1 : ℕ) : ℝ)) := by
          apply Real.log_le_log hlogm_pos
          exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : y + m ≤ y + m + 1))
        linarith [htail m (by omega)]

private lemma sum_rpow_neg_tail {y z : ℕ} (hy : 2 ≤ y) (hyz : y ≤ z) :
    ∑ n ∈ Finset.Icc y z, (n : ℝ) ^ (-(39 : ℝ) / 32) ≤ 6 * (y : ℝ) ^ (-(7 : ℝ) / 32) := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-(39 : ℝ) / 32) ≤
        5 * (((n - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) - (n : ℝ) ^ (-(7 : ℝ) / 32)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hratio : ((n - 1 : ℕ) : ℝ) = (n : ℝ) * (1 - 1 / (n : ℝ)) := by
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [this]; field_simp
    have h1sub_pos : 0 < 1 - 1 / (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have hrpow_eq : ((n - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) =
        (n : ℝ) ^ (-(7 : ℝ) / 32) * (1 - 1 / (n : ℝ)) ^ (-(7 : ℝ) / 32) := by
      rw [hratio, Real.mul_rpow hn_pos.le h1sub_pos.le]
    -- Use (1 - u)^(-7/32) >= 1 + (7/32) * u for 0 <= u < 1
    have hbern : 1 + (7 : ℝ) / 32 * (1 / (n : ℝ)) ≤ (1 - 1 / (n : ℝ)) ^ (-(7 : ℝ) / 32) := by
      have hlog : Real.log (1 - 1 / (n : ℝ)) ≤ -(1 / (n : ℝ)) := by
        have := Real.log_le_sub_one_of_pos h1sub_pos
        linarith
      have hexp_ge : 1 + (7 : ℝ) / 32 * (1 / (n : ℝ)) ≤ Real.exp ((7 : ℝ) / 32 * (1 / (n : ℝ))) := by
        linarith [Real.add_one_le_exp ((7 : ℝ) / 32 * (1 / (n : ℝ)))]
      have harg_le : (7 : ℝ) / 32 * (1 / (n : ℝ)) ≤ (-(7 : ℝ) / 32) * Real.log (1 - 1 / (n : ℝ)) := by
        nlinarith
      calc 1 + (7 : ℝ) / 32 * (1 / (n : ℝ))
          ≤ Real.exp ((7 : ℝ) / 32 * (1 / (n : ℝ))) := hexp_ge
        _ ≤ Real.exp ((-(7 : ℝ) / 32) * Real.log (1 - 1 / (n : ℝ))) := Real.exp_le_exp.mpr harg_le
        _ = (1 - 1 / (n : ℝ)) ^ (-(7 : ℝ) / 32) := by
              rw [Real.rpow_def_of_pos h1sub_pos, mul_comm]
    have hdiff_ge : (7 : ℝ) / 32 * (n : ℝ) ^ (-(39 : ℝ) / 32) ≤
        ((n - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) - (n : ℝ) ^ (-(7 : ℝ) / 32) := by
      rw [hrpow_eq]
      have hpow_comb : (n : ℝ) ^ (-(7 : ℝ) / 32) * (1 / (n : ℝ)) = (n : ℝ) ^ (-(39 : ℝ) / 32) := by
        rw [one_div, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
        congr 1; norm_num
      have hmul := mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg hn_pos.le (-(7 : ℝ) / 32))
      have h1 : (n : ℝ) ^ (-(7 : ℝ) / 32) * (1 + (7 : ℝ) / 32 * (1 / (n : ℝ))) =
          (n : ℝ) ^ (-(7 : ℝ) / 32) + (7 : ℝ) / 32 * (n : ℝ) ^ (-(39 : ℝ) / 32) := by
        rw [mul_add, mul_one, ← mul_assoc, mul_comm ((n : ℝ) ^ (-(7 : ℝ) / 32)), mul_assoc, hpow_comb]
      linarith
    have hnn_n : 0 ≤ (n : ℝ) ^ (-(39 : ℝ) / 32) := by positivity
    linarith
  have htel : ∑ n ∈ Finset.Icc y z,
      (((n - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) - (n : ℝ) ^ (-(7 : ℝ) / 32)) =
      ((y - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) - (z : ℝ) ^ (-(7 : ℝ) / 32) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hyz
    induction k with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc y (y + (m + 1)) = insert (y + m + 1) (Finset.Icc y (y + m)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : y + m + 1 ∉ Finset.Icc y (y + m) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot, ih (by omega)]
      have hsub : y + m + 1 - 1 = y + m := by omega
      have hcast : ((y + (m + 1) : ℕ) : ℝ) = ((y + m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hsub, hcast]; ring
  have hsum_le : ∑ n ∈ Finset.Icc y z, (n : ℝ) ^ (-(39 : ℝ) / 32) ≤
      5 * ((y - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) := by
    calc ∑ n ∈ Finset.Icc y z, (n : ℝ) ^ (-(39 : ℝ) / 32)
        ≤ ∑ n ∈ Finset.Icc y z,
            5 * (((n - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) - (n : ℝ) ^ (-(7 : ℝ) / 32)) :=
          Finset.sum_le_sum (fun n hn => hstep n (by
            have := (Finset.mem_Icc.mp hn).1; omega))
      _ = 5 * (((y - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) - (z : ℝ) ^ (-(7 : ℝ) / 32)) := by
          rw [← Finset.mul_sum, htel]
      _ ≤ 5 * ((y - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) := by
          have hnn : 0 ≤ (z : ℝ) ^ (-(7 : ℝ) / 32) := by positivity
          linarith
  have hy1_ratio : ((y - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) ≤ (6 / 5 : ℝ) * (y : ℝ) ^ (-(7 : ℝ) / 32) := by
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    have hy1_ge : (y : ℝ) / 2 ≤ ((y - 1 : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
      rw [Nat.cast_sub (by omega : 1 ≤ y), Nat.cast_one]
      linarith
    have h1 : ((y - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) ≤ ((y : ℝ) / 2) ^ (-(7 : ℝ) / 32) := by
      have hpos1 : 0 < (y : ℝ) / 2 := by positivity
      have hle : ((y : ℝ) / 2) ^ ((7 : ℝ) / 32) ≤ ((y - 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 32) :=
        Real.rpow_le_rpow hpos1.le hy1_ge (by norm_num)
      rw [show (-(7 : ℝ) / 32) = -((7 : ℝ) / 32) by ring,
        Real.rpow_neg (by positivity), Real.rpow_neg hpos1.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hpos1 _) hle
    have h2 : ((y : ℝ) / 2) ^ (-(7 : ℝ) / 32) = (2 : ℝ) ^ ((7 : ℝ) / 32) * (y : ℝ) ^ (-(7 : ℝ) / 32) := by
      rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by norm_num), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      ring_nf
    have h2pow : (2 : ℝ) ^ ((7 : ℝ) / 32) ≤ 6 / 5 := by
      have hpow32 : ((2 : ℝ) ^ ((7 : ℝ) / 32)) ^ (32 : ℕ) ≤ ((6 / 5 : ℝ)) ^ (32 : ℕ) := by
        rw [← Real.rpow_natCast _ 32, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 32 ≠ 0) (by norm_num) hpow32
    calc ((y - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32)
        ≤ (2 : ℝ) ^ ((7 : ℝ) / 32) * (y : ℝ) ^ (-(7 : ℝ) / 32) := by rwa [← h2]
      _ ≤ (6 / 5 : ℝ) * (y : ℝ) ^ (-(7 : ℝ) / 32) :=
        mul_le_mul_of_nonneg_right h2pow (by positivity)
  linarith

end ElementaryAnalysisHelpers

section MertensAsymptotics

private lemma thetaAP_4_1_step {n : ℕ} (hn : 3 ≤ n) :
    2 * (thetaAP 4 1 (n : ℝ) - thetaAP 4 1 ((n - 1 : ℕ) : ℝ)) / ((n : ℝ) * Real.log (n : ℝ)) =
      if Nat.Prime n then (rho n : ℝ) / (n : ℝ) else 0 := by
  unfold thetaAP
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hn_not : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.filter_insert]
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  by_cases hpr : Nat.Prime n
  · rw [if_pos hpr]
    have hodd : n % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
    by_cases hmod : n % 4 = 1
    · have hcond : Nat.Prime n ∧ n % 4 = 1 % 4 := ⟨hpr, by simpa using hmod⟩
      rw [if_pos hcond]
      have hn_not_f : n ∉ (Finset.Icc 1 (n - 1)).filter (fun p => Nat.Prime p ∧ p % 4 = 1 % 4) :=
        fun h => hn_not (Finset.mem_filter.mp h).1
      rw [Finset.sum_insert hn_not_f, rho_prime_eq_two hpr hmod]
      push_cast; field_simp; ring
    · have hmod3 : n % 4 = 3 := by omega
      have hcond : ¬ (Nat.Prime n ∧ n % 4 = 1 % 4) := by intro h; omega
      rw [if_neg hcond, rho_prime_eq_zero hpr hmod3]
      simp
  · rw [if_neg hpr]
    have hcond : ¬ (Nat.Prime n ∧ n % 4 = 1 % 4) := fun h => hpr h.1
    rw [if_neg hcond]; simp

/-- Power-saving Mertens sum asymptotic for `rho(p) / p` over primes `y <= p < z`. -/
theorem sum_rho_div_p_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ (y z : ℕ), 5 ≤ y → y ≤ z →
      |(∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) -
        Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))| ≤
        C * (y : ℝ) ^ (-(7 : ℝ) / 32) := by
  obtain ⟨C_th, hCth_pos, hth⟩ := thetaAP_grh_bound
  set K : ℝ := 2 * C_th * (Real.log (4 : ℝ) + 1)
  have hK_pos : 0 < K := by
    have : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    positivity
  refine ⟨22 * K + 2, by positivity, fun y z hy hyz => ?_⟩
  by_cases heq : y = z
  · subst heq
    have hempty : Finset.Icc y (y - 1) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.filter_empty, Finset.sum_empty]
    have hlogy_ne : Real.log (y : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < y))).ne'
    rw [div_self hlogy_ne, Real.log_one, sub_self, abs_zero]
    positivity
  have hylt : y < z := by omega
  let E : ℕ → ℝ := fun n => 2 * thetaAP 4 1 (n : ℝ) - (n : ℝ)
  have hE_bound : ∀ n : ℕ, 1 ≤ n → |E n| ≤ K * (n : ℝ) ^ ((25 : ℝ) / 32) := by
    intro n hn
    have h1 := hth 4 1 (by norm_num) (by norm_num) (n : ℝ) (by exact_mod_cast hn)
    have hphi : (Nat.totient 4 : ℝ) = 2 := by exact_mod_cast (by decide : Nat.totient 4 = 2)
    rw [hphi] at h1
    have hE_eq : E n = 2 * (thetaAP 4 1 (n : ℝ) - (n : ℝ) / 2) := by dsimp only [E]; ring
    rw [hE_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : 2 * |thetaAP 4 1 (n : ℝ) - (n : ℝ) / 2| ≤
        2 * (C_th * (Real.log (4 : ℝ) + 1) * (n : ℝ) ^ ((25 : ℝ) / 32)) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    dsimp only [K]; linarith
  have hsum_rewrite :
      (∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) -
      (∑ n ∈ Finset.Icc y (z - 1), 1 / ((n : ℝ) * Real.log (n : ℝ))) =
      ∑ n ∈ Finset.Icc y (z - 1), (E n - E (n - 1)) / ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn5 : 5 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [← thetaAP_4_1_step (by omega)]
    dsimp only [E]
    have hsub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hsub_cast]; ring
  let w : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
  have habel : ∀ (a b : ℕ), 2 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Icc a b, (E n - E (n - 1)) * w n =
        E b * w b - E (a - 1) * w a +
          ∑ n ∈ Finset.Icc a (b - 1), E n * (w n - w (n + 1)) := by
    intro a b ha hab
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction m with
    | zero =>
      have hempty : Finset.Icc a (a + 0 - 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty, Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
      ring
    | succ k ih =>
      have hIcc1 : Finset.Icc a (a + (k + 1)) = insert (a + k + 1) (Finset.Icc a (a + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : a + k + 1 ∉ Finset.Icc a (a + k) := by simp only [Finset.mem_Icc]; omega
      have hIcc2 : Finset.Icc a (a + (k + 1) - 1) = insert (a + k) (Finset.Icc a (a + k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : a + k ∉ Finset.Icc a (a + k - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc1, Finset.sum_insert hnot1, hIcc2, Finset.sum_insert hnot2, ih (by omega)]
      have hsub : a + k + 1 - 1 = a + k := by omega
      have hadd : a + (k + 1) = a + k + 1 := by omega
      rw [hsub, hadd]; ring
  have habel_eq : ∑ n ∈ Finset.Icc y (z - 1), (E n - E (n - 1)) / ((n : ℝ) * Real.log (n : ℝ)) =
      E (z - 1) * w (z - 1) - E (y - 1) * w y +
        ∑ n ∈ Finset.Icc y (z - 1 - 1), E n * (w n - w (n + 1)) := by
    have h1 : ∑ n ∈ Finset.Icc y (z - 1), (E n - E (n - 1)) / ((n : ℝ) * Real.log (n : ℝ)) =
        ∑ n ∈ Finset.Icc y (z - 1), (E n - E (n - 1)) * w n := by
      apply Finset.sum_congr rfl; intro n _; dsimp only [w]; ring
    rw [h1]
    exact habel y (z - 1) (by omega) (by omega)
  -- Bound each piece of the Abel sum
  have hw_pos : ∀ n : ℕ, 4 ≤ n → 0 < w n := by
    intro n hn; dsimp only [w]
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  have hlog_ge1 : ∀ n : ℕ, 4 ≤ n → (1 : ℝ) ≤ Real.log (n : ℝ) := by
    intro n hn
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have he : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) (he.trans h4)
  have hw_le : ∀ n : ℕ, 4 ≤ n → w n ≤ 1 / (n : ℝ) := by
    intro n hn; dsimp only [w]
    have h1 := hlog_ge1 n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_div_iff₀ (mul_pos hn_pos (by linarith)) hn_pos]
    nlinarith
  have hw_step : ∀ n : ℕ, 4 ≤ n → 0 ≤ w n - w (n + 1) ∧ w n - w (n + 1) ≤ 2 / ((n : ℝ) ^ 2) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog1 : 1 ≤ Real.log (n : ℝ) := hlog_ge1 n hn
    have hlog2 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))
    constructor
    · dsimp only [w]
      rw [sub_nonneg]
      apply one_div_le_one_div_of_le (mul_pos hn_pos (by linarith))
      exact mul_le_mul (by exact_mod_cast (by omega : n ≤ n + 1)) hlog2 (by linarith) hn1_pos.le
    · dsimp only [w]
      have hlog_step : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
        rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
        have heq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hnum : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ) ≤
          Real.log ((n + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        have h1 : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 1 := by
          have : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ (n : ℝ) * (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_step hn_pos.le
          rw [mul_one_div_cancel hn_pos.ne'] at this
          push_cast at this; exact this
        linarith
      have hden_pos : 0 < ((n : ℝ) * Real.log (n : ℝ)) * (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) :=
        mul_pos (mul_pos hn_pos (by linarith)) (mul_pos hn1_pos (by linarith))
      rw [div_sub_div _ _ (mul_pos hn_pos (by linarith)).ne' (mul_pos hn1_pos (by linarith)).ne']
      simp only [one_mul, mul_one]
      rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hn_pos)]
      have hlog1_le_2 : Real.log ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * Real.log ((n + 1 : ℕ) : ℝ) := by linarith
      have hden_ge : (n : ℝ) ^ 2 * Real.log ((n + 1 : ℕ) : ℝ) ≤
          ((n : ℝ) * Real.log (n : ℝ)) * (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
        have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
        have hlogn_mul : (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
        have hmul1 : (n : ℝ) * (n : ℝ) ≤ ((n : ℝ) * Real.log (n : ℝ)) * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul hlogn_mul hn_le hn_pos.le (by linarith)
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 (show 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) by linarith)
        nlinarith
      have hmul_num : (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ)) *
          (n : ℝ) ^ 2 ≤ (2 * Real.log ((n + 1 : ℕ) : ℝ)) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
  -- Bound |E(z-1) * w(z-1)| <= K * y^(-7/32)
  have hb1 : |E (z - 1) * w (z - 1)| ≤ K * (y : ℝ) ^ (-(7 : ℝ) / 32) := by
    rw [abs_mul, abs_of_pos (hw_pos (z - 1) (by omega))]
    have hz1_pos : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < z - 1)
    have hpow_eq : ((z - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) * (1 / ((z - 1 : ℕ) : ℝ)) =
        ((z - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hz1_pos]; congr 1; norm_num
    have hanti : ((z - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) ≤ (y : ℝ) ^ (-(7 : ℝ) / 32) := by
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
      rw [show (-(7 : ℝ) / 32) = -((7 : ℝ) / 32) by ring,
        Real.rpow_neg hz1_pos.le, Real.rpow_neg hy_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos _)
        (Real.rpow_le_rpow hy_pos.le (by exact_mod_cast (by omega : y ≤ z - 1)) (by norm_num))
    calc |E (z - 1)| * w (z - 1)
        ≤ (K * ((z - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32)) * (1 / ((z - 1 : ℕ) : ℝ)) :=
          mul_le_mul (hE_bound (z - 1) (by omega)) (hw_le (z - 1) (by omega)) (hw_pos _ (by omega)).le (by positivity)
      _ = K * (((z - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) * (1 / ((z - 1 : ℕ) : ℝ))) := by ring
      _ = K * ((z - 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) := by rw [hpow_eq]
      _ ≤ K * (y : ℝ) ^ (-(7 : ℝ) / 32) := mul_le_mul_of_nonneg_left hanti hK_pos.le
  -- Bound |E(y-1) * w(y)| <= K * y^(-7/32)
  have hb2 : |E (y - 1) * w y| ≤ K * (y : ℝ) ^ (-(7 : ℝ) / 32) := by
    rw [abs_mul, abs_of_pos (hw_pos y (by omega))]
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    have hpow_le : ((y - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) ≤ (y : ℝ) ^ ((25 : ℝ) / 32) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : y - 1 ≤ y)) (by norm_num)
    have hpow_eq : (y : ℝ) ^ ((25 : ℝ) / 32) * (1 / (y : ℝ)) = (y : ℝ) ^ (-(7 : ℝ) / 32) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hy_pos]; congr 1; norm_num
    calc |E (y - 1)| * w y
        ≤ (K * (y : ℝ) ^ ((25 : ℝ) / 32)) * (1 / (y : ℝ)) :=
          mul_le_mul ((hE_bound (y - 1) (by omega)).trans (mul_le_mul_of_nonneg_left hpow_le hK_pos.le))
            (hw_le y (by omega)) (hw_pos y (by omega)).le (by positivity)
      _ = K * ((y : ℝ) ^ ((25 : ℝ) / 32) * (1 / (y : ℝ))) := by ring
      _ = K * (y : ℝ) ^ (-(7 : ℝ) / 32) := by rw [hpow_eq]
  -- Bound the Abel sum
  have hb3 : |∑ n ∈ Finset.Icc y (z - 1 - 1), E n * (w n - w (n + 1))| ≤
      12 * K * (y : ℝ) ^ (-(7 : ℝ) / 32) := by
    by_cases hle : y ≤ z - 1 - 1
    · calc |∑ n ∈ Finset.Icc y (z - 1 - 1), E n * (w n - w (n + 1))|
          ≤ ∑ n ∈ Finset.Icc y (z - 1 - 1), |E n * (w n - w (n + 1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc y (z - 1 - 1), (2 * K) * (n : ℝ) ^ (-(39 : ℝ) / 32) := by
            apply Finset.sum_le_sum; intro n hn
            have hn5 : 5 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hs := hw_step n (by omega)
            rw [abs_mul, abs_of_nonneg hs.1]
            have hpow_eq : (n : ℝ) ^ ((25 : ℝ) / 32) * (2 / ((n : ℝ) ^ 2)) =
                2 * (n : ℝ) ^ (-(39 : ℝ) / 32) := by
              have hinv2 : ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ (-(2 : ℝ)) := by
                rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le]; norm_num
              rw [div_eq_mul_inv (2 : ℝ), hinv2]
              calc (n : ℝ) ^ ((25 : ℝ) / 32) * (2 * (n : ℝ) ^ (-(2 : ℝ)))
                  = 2 * ((n : ℝ) ^ ((25 : ℝ) / 32) * (n : ℝ) ^ (-(2 : ℝ))) := by ring
                _ = 2 * (n : ℝ) ^ ((25 : ℝ) / 32 + -(2 : ℝ)) := by rw [← Real.rpow_add hn_pos]
                _ = 2 * (n : ℝ) ^ (-(39 : ℝ) / 32) := by norm_num
            calc |E n| * (w n - w (n + 1))
                ≤ (K * (n : ℝ) ^ ((25 : ℝ) / 32)) * (2 / ((n : ℝ) ^ 2)) :=
                  mul_le_mul (hE_bound n (by omega)) hs.2 hs.1 (by positivity)
              _ = K * ((n : ℝ) ^ ((25 : ℝ) / 32) * (2 / ((n : ℝ) ^ 2))) := by ring
              _ = (2 * K) * (n : ℝ) ^ (-(39 : ℝ) / 32) := by rw [hpow_eq]; ring
        _ = (2 * K) * ∑ n ∈ Finset.Icc y (z - 1 - 1), (n : ℝ) ^ (-(39 : ℝ) / 32) := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * K) * (6 * (y : ℝ) ^ (-(7 : ℝ) / 32)) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_tail (by omega) hle) (by positivity)
        _ = 12 * K * (y : ℝ) ^ (-(7 : ℝ) / 32) := by ring
    · have hempty : Finset.Icc y (z - 1 - 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty, abs_zero]; positivity
  -- Bound the integral approximation error 1/(y log y) <= y^(-7/32)
  have hint := sum_inv_n_log_n_bounds hy hyz
  have hy_err : 1 / ((y : ℝ) * Real.log (y : ℝ)) ≤ (y : ℝ) ^ (-(7 : ℝ) / 32) := by
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    have hlog1 : 1 ≤ Real.log (y : ℝ) := hlog_ge1 y (by omega)
    have h1 : 1 / ((y : ℝ) * Real.log (y : ℝ)) ≤ 1 / (y : ℝ) := hw_le y (by omega)
    have h2 : 1 / (y : ℝ) ≤ (y : ℝ) ^ (-(7 : ℝ) / 32) := by
      rw [one_div, ← Real.rpow_neg_one (y : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ y)) (by norm_num)
    exact h1.trans h2
  have hdiff_tri :
      |(∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) -
        Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))| ≤
      |(∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) -
        (∑ n ∈ Finset.Icc y (z - 1), 1 / ((n : ℝ) * Real.log (n : ℝ)))| +
      |(∑ n ∈ Finset.Icc y (z - 1), 1 / ((n : ℝ) * Real.log (n : ℝ))) -
        Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))| := by
    have heq : (∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) -
          Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) =
        ((∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) -
          (∑ n ∈ Finset.Icc y (z - 1), 1 / ((n : ℝ) * Real.log (n : ℝ)))) +
        ((∑ n ∈ Finset.Icc y (z - 1), 1 / ((n : ℝ) * Real.log (n : ℝ))) -
          Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))) := by ring
    rw [heq]; exact abs_add_le _ _
  have habs_int : |(∑ n ∈ Finset.Icc y (z - 1), 1 / ((n : ℝ) * Real.log (n : ℝ))) -
      Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))| ≤ (y : ℝ) ^ (-(7 : ℝ) / 32) := by
    rw [abs_le]
    exact ⟨by linarith [hint.1, show (0 : ℝ) ≤ (y : ℝ) ^ (-(7 : ℝ) / 32) by positivity],
           by linarith [hint.2, hy_err]⟩
  have habs_abel : |E (z - 1) * w (z - 1) - E (y - 1) * w y +
      ∑ n ∈ Finset.Icc y (z - 1 - 1), E n * (w n - w (n + 1))| ≤
      14 * K * (y : ℝ) ^ (-(7 : ℝ) / 32) := by
    have h1 := abs_add_le (E (z - 1) * w (z - 1) - E (y - 1) * w y)
      (∑ n ∈ Finset.Icc y (z - 1 - 1), E n * (w n - w (n + 1)))
    have h2 := abs_sub (E (z - 1) * w (z - 1)) (E (y - 1) * w y)
    linarith
  rw [hsum_rewrite, habel_eq] at hdiff_tri
  have hy_nn : 0 ≤ (y : ℝ) ^ (-(7 : ℝ) / 32) := by positivity
  nlinarith

/-- Logarithmic Mertens ratio asymptotic for `sieveProd y / sieveProd z`. -/
theorem sieveProd_ratio_log_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ (y z : ℕ), 5 ≤ y → y ≤ z →
      |Real.log (sieveProd y / sieveProd z) - Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))| ≤
        C * (y : ℝ) ^ (-(7 : ℝ) / 32) := by
  obtain ⟨C₁, hC1_pos, hsum⟩ := sum_rho_div_p_asymptotic
  refine ⟨C₁ + 16, by positivity, fun y z hy hyz => ?_⟩
  have hlog_eq : Real.log (sieveProd y / sieveProd z) =
      ∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime,
        -Real.log (1 - (rho p : ℝ) / (p : ℝ)) := by
    have hinv : sieveProd y / sieveProd z = (sieveProd z / sieveProd y)⁻¹ := by
      rw [inv_div]
    rw [hinv, Real.log_inv, sieveProd_div_eq_prod (by omega) hyz]
    rw [Real.log_prod]
    · rw [← Finset.sum_neg_distrib]
    · intro p hp
      have hp_mem : p ∈ oddPrimesLt z := by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp
        simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
      exact (sieveProd_factor_pos hp_mem).ne'
  have htail_le :
      0 ≤ (∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime,
            (-Real.log (1 - (rho p : ℝ) / (p : ℝ)) - (rho p : ℝ) / (p : ℝ))) ∧
      (∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime,
            (-Real.log (1 - (rho p : ℝ) / (p : ℝ)) - (rho p : ℝ) / (p : ℝ))) ≤
        16 * (y : ℝ) ^ (-(7 : ℝ) / 32) := by
    have hpt : ∀ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime,
        0 ≤ -Real.log (1 - (rho p : ℝ) / (p : ℝ)) - (rho p : ℝ) / (p : ℝ) ∧
        -Real.log (1 - (rho p : ℝ) / (p : ℝ)) - (rho p : ℝ) / (p : ℝ) ≤
          8 / ((p : ℝ) ^ 2) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 5 ≤ p)
      have hrho : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two hp.2
      have hu_nn : 0 ≤ (rho p : ℝ) / (p : ℝ) := by positivity
      have hu_le : (rho p : ℝ) / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hlb := log_one_sub_bounds hu_nn hu_le
      have hsq : 2 * ((rho p : ℝ) / (p : ℝ)) ^ 2 ≤ 8 / ((p : ℝ) ^ 2) := by
        rw [div_pow, mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [show (0 : ℝ) ≤ (rho p : ℝ) by positivity]
      exact ⟨by linarith [hlb.1], by linarith [hlb.2, hsq]⟩
    constructor
    · exact Finset.sum_nonneg (fun p hp => (hpt p hp).1)
    · have hsum_sq : ∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (8 : ℝ) / ((p : ℝ) ^ 2) ≤
          16 / (y : ℝ) := by
        have hsub : (Finset.Icc y (z - 1)).filter Nat.Prime ⊆ Finset.Icc y (z - 1) :=
          Finset.filter_subset _ _
        have h1 : ∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (8 : ℝ) / ((p : ℝ) ^ 2) ≤
            ∑ n ∈ Finset.Icc y (z - 1), (8 : ℝ) / ((n : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        have h2 : ∑ n ∈ Finset.Icc y (z - 1), (8 : ℝ) / ((n : ℝ) ^ 2) ≤ 16 / (y : ℝ) := by
          by_cases hylt : y ≤ z - 1
          · have hstep : ∀ n : ℕ, 2 ≤ n →
                (8 : ℝ) / ((n : ℝ) ^ 2) ≤ 8 * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
              intro n hn
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
              have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
              have hsub_c : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
              rw [div_sub_div _ _ hn1_pos.ne' hn_pos.ne', one_mul, mul_one, hsub_c]
              rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hn_pos) (mul_pos (by linarith) hn_pos)]
              nlinarith
            have htel : ∑ n ∈ Finset.Icc y (z - 1),
                (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
                1 / ((y - 1 : ℕ) : ℝ) - 1 / ((z - 1 : ℕ) : ℝ) := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hylt
              rw [hk]
              clear hk hylt
              induction k with
              | zero => simp
              | succ m ih =>
                have hIcc : Finset.Icc y (y + (m + 1)) = insert (y + m + 1) (Finset.Icc y (y + m)) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : y + m + 1 ∉ Finset.Icc y (y + m) := by simp only [Finset.mem_Icc]; omega
                rw [hIcc, Finset.sum_insert hnot, ih]
                have hsub : y + m + 1 - 1 = y + m := by omega
                have hcast : ((y + (m + 1) : ℕ) : ℝ) = ((y + m + 1 : ℕ) : ℝ) := by push_cast; ring
                rw [hsub, hcast]; ring
            calc ∑ n ∈ Finset.Icc y (z - 1), (8 : ℝ) / ((n : ℝ) ^ 2)
                ≤ ∑ n ∈ Finset.Icc y (z - 1), 8 * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
                  Finset.sum_le_sum (fun n hn => hstep n (by have := (Finset.mem_Icc.mp hn).1; omega))
              _ = 8 * (1 / ((y - 1 : ℕ) : ℝ) - 1 / ((z - 1 : ℕ) : ℝ)) := by
                  rw [← Finset.mul_sum, htel]
              _ ≤ 8 * (1 / ((y - 1 : ℕ) : ℝ)) := by
                  have : (0 : ℝ) ≤ 1 / ((z - 1 : ℕ) : ℝ) := by positivity
                  linarith
              _ ≤ 16 / (y : ℝ) := by
                  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
                  have hy1_pos : (0 : ℝ) < ((y - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < y - 1)
                  rw [mul_one_div, div_le_div_iff₀ hy1_pos hy_pos]
                  rw [Nat.cast_sub (by omega : 1 ≤ y), Nat.cast_one]
                  have : (5 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
                  linarith
          · have hempty : Finset.Icc y (z - 1) = ∅ := by
              ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hempty, Finset.sum_empty]; positivity
        exact h1.trans h2
      have h16_le : 16 / (y : ℝ) ≤ 16 * (y : ℝ) ^ (-(7 : ℝ) / 32) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (y : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ y)) (by norm_num))
          (by norm_num)
      calc ∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime,
              (-Real.log (1 - (rho p : ℝ) / (p : ℝ)) - (rho p : ℝ) / (p : ℝ))
          ≤ ∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (8 : ℝ) / ((p : ℝ) ^ 2) :=
            Finset.sum_le_sum (fun p hp => (hpt p hp).2)
        _ ≤ 16 / (y : ℝ) := hsum_sq
        _ ≤ 16 * (y : ℝ) ^ (-(7 : ℝ) / 32) := h16_le
  rw [hlog_eq]
  have hdecomp :
      (∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, -Real.log (1 - (rho p : ℝ) / (p : ℝ))) -
        Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) =
      (∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime,
          (-Real.log (1 - (rho p : ℝ) / (p : ℝ)) - (rho p : ℝ) / (p : ℝ))) +
      ((∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) -
        Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hdecomp]
  have htri := abs_add_le
    (∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime,
      (-Real.log (1 - (rho p : ℝ) / (p : ℝ)) - (rho p : ℝ) / (p : ℝ)))
    ((∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) -
      Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)))
  rw [abs_of_nonneg htail_le.1] at htri
  have hs := hsum y z hy hyz
  linarith

/-- Multiplicative Mertens ratio bounds for `sieveProd y / sieveProd z`. -/
theorem sieveProd_ratio_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (y z : ℕ), 5 ≤ y → y ≤ z →
      Real.exp (-C * (y : ℝ) ^ (-(7 : ℝ) / 32)) * (Real.log (z : ℝ) / Real.log (y : ℝ)) ≤
        sieveProd y / sieveProd z ∧
      sieveProd y / sieveProd z ≤
        Real.exp (C * (y : ℝ) ^ (-(7 : ℝ) / 32)) * (Real.log (z : ℝ) / Real.log (y : ℝ)) := by
  obtain ⟨C, hC_pos, hlog⟩ := sieveProd_ratio_log_asymptotic
  refine ⟨C, hC_pos, fun y z hy hyz => ?_⟩
  have h1 := abs_le.mp (hlog y z hy hyz)
  have hpos_ratio : 0 < sieveProd y / sieveProd z := div_pos (sieveProd_pos y) (sieveProd_pos z)
  have hpos_log : 0 < Real.log (z : ℝ) / Real.log (y : ℝ) :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < z)))
      (Real.log_pos (by exact_mod_cast (by omega : 1 < y)))
  constructor
  · have hexp := Real.exp_le_exp.mpr (show -C * (y : ℝ) ^ (-(7 : ℝ) / 32) +
        Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) ≤
        Real.log (sieveProd y / sieveProd z) by linarith [h1.1])
    rwa [Real.exp_add, Real.exp_log hpos_log, Real.exp_log hpos_ratio] at hexp
  · have hexp := Real.exp_le_exp.mpr (show Real.log (sieveProd y / sieveProd z) ≤
        C * (y : ℝ) ^ (-(7 : ℝ) / 32) + Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) by
        linarith [h1.2])
    rwa [Real.exp_add, Real.exp_log hpos_log, Real.exp_log hpos_ratio] at hexp

/-- Global lower and upper bounds `c / log z <= sieveProd z <= C / log z` for `z >= 5`. -/
theorem sieveProd_global_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℕ, 5 ≤ z →
      c₁ / Real.log (z : ℝ) ≤ sieveProd z ∧ sieveProd z ≤ c₂ / Real.log (z : ℝ) := by
  obtain ⟨C, hC_pos, hrat⟩ := sieveProd_ratio_bounds
  have h5_pos : 0 < sieveProd 5 := sieveProd_pos 5
  have hlog5_pos : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  set E5 : ℝ := Real.exp (C * (5 : ℝ) ^ (-(7 : ℝ) / 32))
  have hE5_pos : 0 < E5 := Real.exp_pos _
  refine ⟨sieveProd 5 * Real.log (5 : ℝ) / E5, sieveProd 5 * Real.log (5 : ℝ) * E5,
    by positivity, by positivity, fun z hz => ?_⟩
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hr := hrat 5 z le_rfl hz
  push_cast at hr
  have hE5_inv : Real.exp (-C * (5 : ℝ) ^ (-(7 : ℝ) / 32)) = E5⁻¹ := by
    dsimp only [E5]; rw [← Real.exp_neg]; congr 1; ring
  constructor
  · have hup := hr.2
    rw [div_le_iff₀ (sieveProd_pos z)] at hup
    have hmul : sieveProd 5 * Real.log (5 : ℝ) / E5 / Real.log (z : ℝ) ≤ sieveProd z := by
      rw [div_le_iff₀ hlogz_pos, div_le_iff₀ hE5_pos]
      have h2 := mul_le_mul_of_nonneg_right hup hlog5_pos.le
      have h3 : E5 * (Real.log (z : ℝ) / Real.log (5 : ℝ)) * sieveProd z * Real.log (5 : ℝ) =
          sieveProd z * (E5 * Real.log (z : ℝ)) := by
        field_simp
      dsimp only [E5] at h3 ⊢
      linarith
    exact hmul
  · have hlo := hr.1
    rw [hE5_inv, le_div_iff₀ (sieveProd_pos z)] at hlo
    rw [le_div_iff₀ hlogz_pos]
    have h1 := mul_le_mul_of_nonneg_right hlo (mul_pos hE5_pos hlog5_pos).le
    have h2 : E5⁻¹ * (Real.log (z : ℝ) / Real.log (5 : ℝ)) * sieveProd z * (E5 * Real.log (5 : ℝ)) =
        sieveProd z * Real.log (z : ℝ) := by
      field_simp
    linarith

end MertensAsymptotics

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
