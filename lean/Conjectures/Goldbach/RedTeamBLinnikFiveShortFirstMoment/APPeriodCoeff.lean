import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RLocalSieve

/-!
The finite coefficients after restricting GBLin.ShiftSel.F to units of M.
Uses GBLin.ShiftSel.localCoeff_bound and localCoeff_tendsto from
BlueLinnikSubpowerTripleVariance.LocalSieve (ShiftLocalMain), with divisor
reindexing adapted from its ShiftAverage (ShiftRam, model_eq_ram).
-/

noncomputable section
namespace Five.AP
open GBLin.ShiftDisp GBLin.ShiftSel GBLin.Fiber Finset Filter
open scoped ContDiff

def folded (u : ℝ → ℝ) (M R q : ℕ) : ℝ :=
  normW M * ∑ e ∈ M.divisors,
    if e*q ≤ R^2 then (ArithmeticFunction.moebius e : ℝ) * localCoeff u R (e*q) else 0

def active (M R : ℕ) : Finset ℕ :=
  (Icc 2 (R^2)).filter fun q => Squarefree q ∧ q.Coprime M

theorem folded_one {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (h0 : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (h1 : ∀ x : ℝ, 0 ≤ x → x ≤ (0.28568 : ℝ) / 0.2857 → u x = 1)
    {M : ℕ} (hM : Squarefree M) :
    Tendsto (fun R => folded u M R 1) atTop (nhds 1) := by
  let f (e R : ℕ) := if e*1 ≤ R^2 then
    (ArithmeticFunction.moebius e : ℝ) * localCoeff u R (e*1) else 0
  let g (e : ℕ) := (ArithmeticFunction.moebius e : ℝ) / e.totient * (ramSum e 1 : ℝ)
  have hlim : Tendsto (fun R => ∑ e ∈ M.divisors, f e R) atTop
      (nhds (∑ e ∈ M.divisors, g e)) := by
    refine tendsto_finsetSum M.divisors fun e he => ?_
    have hse := hM.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)
    have lim := (localCoeff_tendsto hu hc h01 h0 h1 hse).const_mul
      (ArithmeticFunction.moebius e : ℝ)
    have heq : g e = (ArithmeticFunction.moebius e : ℝ) *
        ((ArithmeticFunction.moebius e : ℝ) / e.totient) := by
      unfold g
      rw [show ramSum e 1 = ArithmeticFunction.moebius e by simp [ramSum], mul_comm]
    rw [heq]
    apply lim.congr'
    filter_upwards [eventually_ge_atTop e] with R hR
    have h : e ≤ R^2 := hR.trans (Nat.le_self_pow (by decide : 2 ≠ 0) R)
    simp [f,h]
  have hφ : (0 : ℝ) < M.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM.ne_zero)
  have heq : normW M * (∑ e ∈ M.divisors, g e) = 1 := by
    unfold g normW
    rw [← model_eq_ram hM, LinnikK3Outside.SteppedVariance.model,
      ite_eq_left (Nat.coprime_one_left _)]
    have hM' : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne_zero
    field_simp
  have lim := hlim.const_mul (normW M)
  rw [heq] at lim
  exact lim

private theorem majorant_sum {M : ℕ} (hM : Squarefree M) :
    (∑ e ∈ M.divisors, (3:ℝ) ^ e.primeFactors.card / e.totient) ≤
    ((M:ℝ) / M.totient) ^ 3 := by
  have eq :
      (∑ e ∈ M.divisors, (3:ℝ) ^ e.primeFactors.card / e.totient) =
        ∏ p ∈ M.primeFactors, (1 + 3 / ((p:ℝ) - 1)) := by
    rw [prod_one_add]
    refine sum_nbij' (fun q => q.primeFactors) (fun S => ∏ p ∈ S, p) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hq) hM.ne_zero)
    · intro S hS
      exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hS)).trans
        (Nat.prod_primeFactors_dvd M), hM.ne_zero⟩
    · intro q hq
      exact Nat.prod_primeFactors_of_squarefree (hM.squarefree_of_dvd (Nat.dvd_of_mem_divisors hq))
    · intro S hS
      exact Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hS hp)
    · intro q hq
      rw [shiftDispRam_totient_of_squarefree
        (hM.squarefree_of_dvd (Nat.dvd_of_mem_divisors hq)), prod_div_distrib, prod_const]
  rw [eq, shiftDispRam_totient_of_squarefree hM,
    show (M:ℝ) = ∏ p ∈ M.primeFactors, (p:ℝ) by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hM],
    ← prod_div_distrib, ← prod_pow]
  have pos (p : ℕ) (hp : p ∈ M.primeFactors) : 0 < (p:ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
  refine prod_le_prod₀ (fun p hp => by have := pos p hp; positivity) ?_
  intro p hp
  have h := pos p hp
  have e : (p:ℝ) / (p-1) = 1 + 1 / (p-1:ℝ) := by field_simp; ring
  rw [e, show (3:ℝ)/(p-1:ℝ) = 3*(1/(p-1:ℝ)) by ring]
  have hpos := one_div_pos.mpr h
  nlinarith only [sq_nonneg (1/(p-1:ℝ)), pow_pos hpos 3]

theorem folded_bound {u : ℝ → ℝ}
    (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (h1 : ∀ x : ℝ, 0 ≤ x → x ≤ (0.28568 : ℝ) / 0.2857 → u x = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ M : ℕ, Squarefree M → ∀ q ∈ active M R,
      |folded u M R q| ≤ C * ((M:ℝ)/M.totient)^2 * (3 ^ q.primeFactors.card / (q.totient:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := localCoeff_bound h01 h1
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with R hR M hM q hq
  obtain ⟨-,hs,hc⟩ := mem_filter.mp hq
  let f (r : ℕ) := (3:ℝ)^r.primeFactors.card / r.totient
  have hf (r : ℕ) : 0 ≤ f r := by unfold f; positivity
  have hφ : (0 : ℝ) < M.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM.ne_zero)
  have hM' : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne_zero
  have hw : 0 ≤ normW M := by unfold normW; positivity
  rw [folded, abs_mul, abs_of_nonneg hw]
  calc
    _ ≤ normW M * (∑ e ∈ M.divisors, C * f q * f e) := by
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun e he => ?_)) hw
      have he' := Nat.dvd_of_mem_divisors he
      have se := hM.squarefree_of_dvd he'
      have cp : e.Coprime q := Nat.Coprime.coprime_dvd_left he' hc.symm
      have hsq := Nat.squarefree_mul_iff.mpr ⟨cp, se, hs⟩
      split
      · rw [abs_mul, show |(ArithmeticFunction.moebius e : ℝ)| = 1 by
          exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree se, one_mul]
        refine (hR _ (Nat.pos_of_ne_zero hsq.ne_zero) hsq).trans_eq ?_
        unfold f
        rw [Nat.primeFactors_mul se.ne_zero hs.ne_zero, card_union_of_disjoint cp.disjoint_primeFactors,
          Nat.totient_mul cp, Nat.cast_mul, pow_add]
        ring
      · rw [abs_zero]
        exact mul_nonneg (mul_nonneg hC.le (hf q)) (hf e)
    _ ≤ normW M * (C * f q * ((M:ℝ)/M.totient)^3) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (majorant_sum hM) (mul_nonneg hC.le (hf q))) hw
    _ = _ := by
      unfold f normW
      field_simp

end Five.AP
