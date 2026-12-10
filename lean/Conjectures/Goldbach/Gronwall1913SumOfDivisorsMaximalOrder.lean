import Mathlib
import Conjectures.Goldbach.Gronwall1913SumOfDivisorsMaximalOrder.Landau

open Finset Filter

namespace GronwallDivisorTools
noncomputable section

private def divSum (n : ℕ) : ℝ := ∑ d ∈ n.divisors, (d : ℝ)
private def loss (n p : ℕ) : ℝ := ((p : ℝ)^(n.factorization p + 1))⁻¹

private lemma localFactor {p : ℝ} (hp : 0 < p) (v : ℕ) :
    (∑ i ∈ range (v+1), p^i) * (1-p⁻¹) = p^v * (1-(p^(v+1))⁻¹) := by
  have h := geom_sum_mul p (v+1)
  apply mul_right_cancel₀ hp.ne'
  rw [mul_assoc, mul_assoc, sub_mul, one_mul, inv_mul_cancel₀ hp.ne', h]
  calc
    _ = p^v * p - p^(v+1) * (p^(v+1))⁻¹ := by
      rw [mul_inv_cancel₀ (by positivity : p^(v+1) ≠ 0), pow_succ]
    _ = _ := by rw [pow_succ]; ring

-- Compare the divisor sum at any fixed power with the totient at its base.
private lemma factorIdentity {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    divSum (n^k) * (n.totient : ℝ) =
      (n : ℝ)^k * n * ∏ p ∈ n.primeFactors, (1 - loss (n^k) p) := by
  have hv : (n^k) ≠ 0 := by positivity
  have hφ : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1-(p : ℝ)⁻¹) := by
    have he := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at he
    exact he
  have hs : divSum (n^k) =
      ∏ p ∈ n.primeFactors, ∑ j ∈ range ((n^k).factorization p + 1), (p : ℝ)^j := by
    unfold divSum
    rw [← Nat.cast_sum, Nat.sum_divisors hv, Nat.primeFactors_pow n hk.ne']
    push_cast
    rfl
  have hnprod : (n : ℝ)^k = ∏ p ∈ n.primeFactors, (p : ℝ)^((n^k).factorization p) := by
    have he := congrArg (fun t : ℕ => (t : ℝ)) (Nat.prod_primeFactors_pow_factorization hv)
    rw [Nat.primeFactors_pow n hk.ne'] at he
    push_cast at he
    exact he
  rw [hφ, hs, mul_left_comm, ← prod_mul_distrib, mul_comm ((n : ℝ)^k), mul_assoc,
    hnprod, ← prod_mul_distrib]
  refine congrArg ((n : ℝ) * ·) (prod_congr rfl fun p hp => ?_)
  exact localFactor (Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors hp)) _

private lemma productBounds (S : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1) :
    1 - (∑ p ∈ S, f p) ≤ ∏ p ∈ S, (1-f p) ∧ (∏ p ∈ S, (1-f p)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hS (q) (hq : q ∈ S) := hf q (mem_insert_of_mem hq)
    obtain ⟨hl,hu⟩ := ih hS
    obtain ⟨h0,h1⟩ := hf p (mem_insert_self _ _)
    have hP := prod_nonneg (s := S) (f := fun q => 1 - f q)
      (fun q hq => sub_nonneg.mpr (hS q hq).2)
    rw [sum_insert hp, prod_insert hp]
    constructor
    · linarith only [hl, mul_le_mul_of_nonneg_left hu h0]
    · exact (mul_le_of_le_one_left hP (sub_le_self _ h0)).trans hu

private lemma eulerBounds (n k : ℕ) :
    1 - (∑ p ∈ n.primeFactors, loss (n^k) p) ≤
      ∏ p ∈ n.primeFactors, (1 - loss (n^k) p) ∧
    (∏ p ∈ n.primeFactors, (1 - loss (n^k) p)) ≤ 1 := by
  apply productBounds
  intro p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
  unfold loss
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hp1)⟩

private lemma baseUpper {n : ℕ} (hn : 0 < n) :
    divSum n * (n.totient : ℝ) ≤ (n : ℝ)*n := by
  have h := factorIdentity hn (show 0 < 1 by decide)
  have t := mul_le_mul_of_nonneg_left (eulerBounds n 1).2
    (show (0 : ℝ) ≤ (n : ℝ)^1 * n by positivity)
  simpa only [pow_one, mul_one] using h.le.trans t

-- Raising n to the (j+1)-st power makes the total Euler factor loss at most
-- 2^(-j). This bound does not depend on the number of distinct prime factors.
private lemma lossBound (n j : ℕ) :
    (∑ p ∈ n.primeFactors, loss (n^(j+1)) p) ≤ (1/2 : ℝ)^j := by
  have hsum : (∑ p ∈ n.primeFactors, ((p : ℝ)^2)⁻¹) ≤ 1 := by
    have hsub : n.primeFactors ⊆ Ioo 1 (n+1) := by
      intro p hp
      obtain ⟨hprime, hd, hn⟩ := Nat.mem_primeFactors.mp hp
      exact mem_Ioo.mpr ⟨hprime.one_lt, Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    exact (sum_Ioo_inv_sq_le (α := ℝ) 1 (n+1)).trans (by norm_num)
  calc
    _ ≤ ∑ p ∈ n.primeFactors, (1/2 : ℝ)^j * ((p : ℝ)^2)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hv : 0 < n.factorization p := by
        have h : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
      have he : j+2 ≤ (n^(j+1)).factorization p + 1 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        exact Nat.succ_le_succ (Nat.le_mul_of_pos_right _ hv)
      have hpow : (2 : ℝ)^j * (p : ℝ)^2 ≤ (p : ℝ)^((n^(j+1)).factorization p + 1) := by
        calc
          _ ≤ (p : ℝ)^j * (p : ℝ)^2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hp2 j) (by positivity)
          _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) he
      unfold loss
      rw [one_div, inv_pow, ← mul_inv]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hpow
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) hsum

private lemma powerLower {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (n : ℝ)^(j+1) * n * (1 - (1/2 : ℝ)^j) ≤ divSum (n^(j+1)) * (n.totient : ℝ) := by
  rw [factorIdentity hn (Nat.succ_pos j)]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_sub_left (lossBound n j) 1).trans (eulerBounds n (j+1)).1) (by positivity)

private lemma logsGrow : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma upperTransfer {E ε : ℝ} (hE : 0 < E) (hε : 0 < ε)
    (hlandau : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 16 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (E⁻¹ - δ) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ (n.totient : ℝ)) :
    ∃ N : ℕ, 16 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      divSum n ≤ (E + ε) * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  have hp : 0 < E + ε := by positivity
  have hδ : 0 < E⁻¹ - (E + ε)⁻¹ := sub_pos.mpr
    ((inv_lt_inv₀ hp hE).mpr (by linarith))
  obtain ⟨N, hN, ht⟩ := hlandau _ hδ
  obtain ⟨N', hN'⟩ := eventually_atTop.mp (logsGrow.eventually_ge_atTop 1)
  refine ⟨max N N', hN.trans (le_max_left _ _), ?_⟩
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have hn0 : 0 < n := by omega
  have hφ : 0 < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn0)
  have hlog : 0 < Real.log (Real.log (n : ℝ)) := zero_lt_one.trans_le (hN' n hn₂)
  have h := ht n hn₁
  rw [sub_sub_cancel, ← mul_div_assoc, div_le_iff₀ hlog, inv_mul_le_iff₀ hp] at h
  apply le_of_mul_le_mul_right _ hφ
  refine (baseUpper hn0).trans ?_
  calc
    _ ≤ (n : ℝ) * ((E+ε) * ((n.totient : ℝ) * Real.log (Real.log (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private lemma lowerTransfer {E ε : ℝ} (hE : 0 < E) (hε : 0 < ε)
    (hlandau : ∀ δ : ℝ, 0 < δ → ∀ Y : ℕ, ∃ n : ℕ, Y ≤ n ∧ 16 ≤ n ∧
      (n.totient : ℝ) ≤ (E⁻¹ + δ) * ((n : ℝ) / Real.log (Real.log (n : ℝ)))) :
    ∀ Y : ℕ, ∃ N : ℕ, Y ≤ N ∧ 16 ≤ N ∧
      (E - ε) * (N : ℝ) * Real.log (Real.log (N : ℝ)) ≤ divSum N := by
  -- First fix a coefficient strictly between the desired tolerance and E.
  obtain ⟨c, hc, hcE⟩ := exists_between (show max (E-ε) 0 < E by
    exact max_lt (by linarith) hE)
  obtain ⟨hgap,hc0⟩ := max_lt_iff.mp hc
  have hgap' : 0 < c - (E-ε) := by linarith
  have hsmall : E⁻¹ < c⁻¹ := (inv_lt_inv₀ hE hc0).mpr hcE
  obtain ⟨r, hr, hr'⟩ := exists_between hsmall
  have hcr : c*r < 1 := by
    rw [← one_div, lt_div_iff₀ hc0, mul_comm] at hr'
    exact hr'
  -- A single exponent works uniformly in the later choice of n.
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hcr) (show (1/2 : ℝ) < 1 by norm_num)
  have hprod : c*r ≤ 1 - (1/2 : ℝ)^j := by linarith
  let k := j+1
  have hk : 0 < k := Nat.succ_pos _
  let T := (E-ε) * Real.log (k : ℝ) / (c-(E-ε))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (logsGrow.eventually_ge_atTop (max 1 T))
  intro Y
  obtain ⟨n, hn, hn16, hφ⟩ := hlandau _ (sub_pos.mpr hr) (max Y N₀)
  obtain ⟨hnY, hn₀⟩ := max_le_iff.mp hn
  have hn0 : 0 < n := by omega
  have hnp : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have htp : 0 < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn0)
  let L := Real.log (Real.log (n : ℝ))
  obtain ⟨hL1, hT⟩ := max_le_iff.mp (hN₀ n hn₀)
  have hL : 0 < L := zero_lt_one.trans_le hL1
  rw [add_sub_cancel, ← mul_div_assoc, le_div_iff₀ hL] at hφ
  have hshift : (E-ε) * (Real.log (k : ℝ) + L) ≤ c*L := by
    have hB : (E-ε) * Real.log (k : ℝ) ≤ L * (c-(E-ε)) := (div_le_iff₀ hgap').mp hT
    linarith
  have hnK := Nat.le_self_pow hk.ne' n
  refine ⟨n^k, hnY.trans hnK, hn16.trans hnK, ?_⟩
  rw [Nat.cast_pow, Real.log_pow, Real.log_mul (by positivity) (Real.log_pos hnp).ne']
  apply le_of_mul_le_mul_right _ htp
  calc
    _ = (n : ℝ)^k * ((E-ε) * (Real.log (k : ℝ) + L)) * (n.totient : ℝ) := by
      unfold L
      ring
    _ ≤ (n : ℝ)^k * (c*L) * (n.totient : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift (by positivity)) htp.le
    _ = (n : ℝ)^k * c * ((n.totient : ℝ)*L) := by ring
    _ ≤ (n : ℝ)^k * c * (r*n) := mul_le_mul_of_nonneg_left hφ (by positivity)
    _ = (n : ℝ)^k * n * (c*r) := by ring
    _ ≤ (n : ℝ)^k * n * (1 - (1/2 : ℝ)^j) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ _ := powerLower hn0 j

end
end GronwallDivisorTools
open GronwallDivisorTools

theorem Conjectures.Goldbach.Gronwall1913SumOfDivisorsMaximalOrder : (letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ ε : ℝ, 0 < ε →
    (∃ N0 : ℕ, 16 ≤ N0 ∧
      ∀ n : ℕ, N0 ≤ n →
        Finset.sum (Nat.divisors n) (fun d : ℕ => (d : ℝ)) ≤
          (Real.exp γ + ε) * (n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
    (∀ X0 : ℕ, ∃ n : ℕ, X0 ≤ n ∧ 16 ≤ n ∧
      (Real.exp γ - ε) * (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        Finset.sum (Nat.divisors n) (fun d : ℕ => (d : ℝ)))) := by
  classical
  obtain ⟨γ, hγ, hφ⟩ := totientOrder
  refine ⟨γ, hγ, ?_⟩
  intro ε hε
  simp only [Real.exp_neg] at hφ
  exact ⟨upperTransfer (Real.exp_pos γ) hε (fun δ hδ => (hφ δ hδ).1),
    lowerTransfer (Real.exp_pos γ) hε (fun δ hδ => (hφ δ hδ).2)⟩
